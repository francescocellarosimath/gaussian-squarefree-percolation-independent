#!/usr/bin/env python3
"""Check correspondence with the retained AXLE record; no network requests."""

import hashlib
import json
from pathlib import Path
import zipfile


ROOT = Path(__file__).resolve().parents[1]
AXLE = ROOT / "verification" / "axle"


def require(condition, message):
    if not condition:
        raise SystemExit("Verification record mismatch: " + message)


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    merge = read_json(AXLE / "merge_manifest.json")
    summary = read_json(AXLE / "verification_summary.json")
    request = read_json(AXLE / "request.json")
    response = read_json(AXLE / "response.json")
    recorded_files = read_json(AXLE / "SHA256SUMS.json")["files"]
    for name, expected in recorded_files.items():
        require(digest(AXLE / name) == expected, "AXLE bundle file " + name)

    entries = merge["source_files"]
    actual_sources = {"FreshGaussian.lean"} | {
        str(path.relative_to(ROOT)) for path in (ROOT / "FreshGaussian").rglob("*.lean")
    }
    require(len(entries) == 48, "expected 47 proof modules plus the root")
    require(actual_sources == {entry["file"] for entry in entries}, "Lean source file set")
    for entry in entries:
        require(digest(ROOT / entry["file"]) == entry["original_sha256"], entry["file"])

    original = AXLE / "GaussianSquarefree_Polished.zip"
    require(digest(original) == summary["original_archive_sha256"], "original source archive")
    with zipfile.ZipFile(original) as archive:
        for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            require((ROOT / name).read_bytes() == archive.read("GaussianSquarefree_Polished/" + name),
                    "pinned build configuration " + name)

    for name, key in (("candidate.lean", "candidate_sha256"),
                      ("statement.lean", "statement_sha256"),
                      ("processed_candidate.lean", "processed_candidate_sha256"),
                      ("response.json", "response_sha256")):
        require(digest(AXLE / name) == summary[key], name + " digest")

    candidate = (AXLE / "candidate.lean").read_text(encoding="utf-8")
    statement = (AXLE / "statement.lean").read_text(encoding="utf-8")
    require(request["content"] == candidate, "submitted candidate")
    require(request["formal_statement"] == statement, "submitted formal statement")
    require(response["content"].strip() == candidate.strip(), "processed candidate")
    require(response["content"] == (AXLE / "processed_candidate.lean").read_text(encoding="utf-8"),
            "retained processed candidate")
    require(response["okay"] is True and not response["failed_declarations"], "AXLE result")
    require(request["permitted_sorries"] == [], "permitted unfinished lemmas")
    require(request["allow_statement_axioms"] is False, "additional statement axioms")
    require(request["allow_bv_decide"] is False, "bit-vector axioms")
    for group in ("lean_messages", "tool_messages"):
        require(not response[group]["errors"] and not response[group]["warnings"], group)
    require(request["environment"] == response["info"]["environment"] == summary["environment"],
            "AXLE environment")
    require(response["info"]["request_id"] == summary["request_id"], "AXLE request ID")
    print("PASS: all 48 modular sources and pinned build files match the recorded proof.")
    print("PASS: the exact AXLE request, successful response, and candidate correspond.")
    print("AXLE request: " + summary["request_id"])
    print("This checks the stored record; it does not request a new AXLE verification.")


if __name__ == "__main__":
    main()
