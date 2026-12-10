#!/usr/bin/env python3
"""Produce an AXLE single-file representation without changing the project.

Only imports, file-local section wrappers and trailing whitespace change.
All mathematical declarations and proof bodies are retained verbatim modulo
right-trimming lines. The manifest records the original bytes and line map.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re


def sha(data):
    return hashlib.sha256(data).hexdigest()


def strip_comments_and_strings(text):
    out, i, depth, quoted = [], 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith('/-', i): depth += 1; i += 2
            elif text.startswith('-/', i): depth -= 1; i += 2
            else:
                out.append('\n' if text[i] == '\n' else ' ')
                i += 1
        elif quoted:
            if text[i] == '\\': i += 2
            elif text[i] == '"': quoted = False; i += 1
            else: i += 1
        elif text.startswith('/-', i): depth = 1; i += 2
        elif text.startswith('--', i):
            j = text.find('\n', i)
            i = len(text) if j < 0 else j
        elif text[i] == '"': quoted = True; i += 1
        else: out.append(text[i]); i += 1
    assert depth == 0 and not quoted
    return ''.join(out)


def generate(source, destination):
    source, destination = Path(source), Path(destination)
    destination.mkdir(parents=True, exist_ok=True)
    files = {"FreshGaussian": source / "FreshGaussian.lean"}
    files.update({"FreshGaussian." + p.stem: p for p in (source / "FreshGaussian").glob("*.lean")})
    assert len(files) == 48
    imports = {}
    bodies = {}
    for name, path in files.items():
        text = path.read_text()
        imports[name] = re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$", text, re.M)
        lines = [line.rstrip() for line in text.splitlines()
                 if not re.fullmatch(r"import\s+[A-Za-z0-9_.]+\s*", line)]
        bodies[name] = "\n".join(lines) + "\n"
    order, visiting, visited = [], set(), set()

    def visit(name):
        if name in visited:
            return
        assert name not in visiting, name
        visiting.add(name)
        for dep in imports[name]:
            if dep in files:
                visit(dep)
            else:
                assert dep.startswith("Mathlib."), dep
        visiting.remove(name)
        visited.add(name)
        order.append(name)

    visit("FreshGaussian")
    assert set(order) == set(files)
    chunks = ["import Mathlib\n\n",
              "set_option maxRecDepth 2000\n",
              "set_option warningAsError true\n",
              "set_option linter.unusedVariables.analyzeTactics true\n\n",
              "/-! Generated AXLE representation of the polished independent proof.\n",
              "See merge_manifest.json for all source hashes and the exact line map. -/\n\n"]
    line = sum(chunk.count("\n") for chunk in chunks) + 1
    records = []
    for index, name in enumerate(order):
        path = files[name]
        prefix = f"-- BEGIN ORIGINAL MODULE {name}\nsection AxleModule{index:02d}\n"
        suffix = f"end AxleModule{index:02d}\n-- END ORIGINAL MODULE {name}\n\n"
        first = line + prefix.count("\n")
        last = first + bodies[name].count("\n") - 1
        records.append({"module": name, "file": str(path.relative_to(source)),
                        "original_sha256": sha(path.read_bytes()),
                        "body_sha256": sha(bodies[name].encode()),
                        "original_imports": imports[name],
                        "candidate_body_lines": [first, last],
                        "section_wrapper": f"AxleModule{index:02d}"})
        chunks.extend([prefix, bodies[name], suffix])
        line += prefix.count("\n") + bodies[name].count("\n") + suffix.count("\n")
    candidate = "".join(chunks)
    code = strip_comments_and_strings(candidate)
    assert not re.search(r"\b(sorry|admit)\b", code), "Unexpected proof-hole token"
    assert not re.search(r"^\s*axiom\b", code, re.M), "Unexpected axiom declaration"
    (destination / "candidate.lean").write_text(candidate)
    statement = '''import Mathlib

namespace FreshGaussian

def IsSquarefreeSite (z : GaussianInt) : Prop := z ≠ 0 ∧ Squarefree z

@[simp] theorem isSquarefreeSite_one : IsSquarefreeSite 1 :=
  ⟨one_ne_zero, squarefree_one⟩

abbrev Site := {z : GaussianInt // IsSquarefreeSite z}

def root : Site := ⟨1, isSquarefreeSite_one⟩

def distanceGraph (D : ℕ) : SimpleGraph Site where
  Adj z w := z ≠ w ∧ ‖((z : GaussianInt) : ℂ) - ((w : GaussianInt) : ℂ)‖ ≤ (D : ℝ)
  symm := ⟨fun z w h => ⟨h.1.symm, by simpa only [norm_sub_rev] using h.2⟩⟩
  loopless := ⟨fun z h => h.1 rfl⟩

def rootComponent (D : ℕ) : Set Site := {z | (distanceGraph D).Reachable root z}

theorem exists_infinite_component :
    ∃ D : ℕ, 1 ≤ D ∧ (rootComponent D).Infinite := sorry

theorem exists_infinite_connected_component :
    ∃ D : ℕ, 1 ≤ D ∧
      (((distanceGraph D).connectedComponentMk root).supp).Infinite := sorry

theorem exists_unbounded_reachable :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ R : ℕ, ∃ z : Site,
      (distanceGraph D).Reachable root z ∧
        (R : ℝ) < ‖((z : GaussianInt) : ℂ)‖ := sorry

end FreshGaussian
'''
    (destination / "statement.lean").write_text(statement)
    manifest = {"source_root": str(source.resolve()), "source_module_count": 47,
                "source_file_count_including_root": 48,
                "candidate_sha256": sha(candidate.encode()),
                "statement_sha256": sha(statement.encode()),
                "candidate_lines": candidate.count("\n"),
                "transformation": ["Topologically concatenate all 47 proof modules and root",
                    "Replace all module imports by cached import Mathlib",
                    "Wrap each original file body in a named section to restore file-local scope",
                    "Trim trailing whitespace on each source line; otherwise retain bodies verbatim"],
                "expected_lean_toolchain": (source / "lean-toolchain").read_text().strip(),
                "expected_mathlib_revision": "31ce06eaadf4a200c0e1407c5f10953cf606b8f8",
                "remote_mathlib_revision": "Not exposed by AXLE environment list; record server response",
                "source_files": records}
    (destination / "merge_manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    # Independently check every recorded body span against its transformed source.
    candidate_lines = candidate.splitlines(keepends=True)
    for entry in records:
        lo, hi = entry["candidate_body_lines"]
        assert "".join(candidate_lines[lo - 1:hi]) == bodies[entry["module"]]
        assert sha(files[entry["module"]].read_bytes()) == entry["original_sha256"]
    print(json.dumps({"candidate": str(destination / "candidate.lean"),
                      "candidate_bytes": len(candidate.encode()),
                      "candidate_sha256": manifest["candidate_sha256"],
                      "candidate_lines": manifest["candidate_lines"],
                      "statement": str(destination / "statement.lean"),
                      "proof_modules": 47, "source_bodies_verified": 48}, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--source", default="../GaussianSquarefree_Polished")
    parser.add_argument("--destination", default=".")
    args = parser.parse_args()
    generate(args.source, args.destination)
