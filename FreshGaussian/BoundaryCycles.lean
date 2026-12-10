import FreshGaussian.BoundaryCharge
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# Finite balanced directed edges and closed trails

The edges are indexed by a finite type, allowing parallel directed edges.
Balance pairs every incoming edge with an outgoing edge at its target.  The
resulting permutation orbits partition all edges into closed trails with no
repeated edge.  An additive charge with nonzero total is nonzero on one trail.
-/

namespace FreshGaussian

section FiniteEdges

variable {E V : Type*} [Fintype E]

/-- Equality of the incoming and outgoing edge counts at every vertex. -/
def EdgeBalanced (src dst : E → V) : Prop := by
  classical
  exact ∀ v : V, Fintype.card {e // dst e = v} = Fintype.card {e // src e = v}

/-- Pair incoming edges bijectively with outgoing edges at the same vertex. -/
noncomputable def balancedSuccessor (src dst : E → V) (h : EdgeBalanced src dst) :
    Equiv.Perm E := by
  classical
  exact Equiv.ofFiberEquiv (fun v => Fintype.equivOfCardEq (h v))

theorem balancedSuccessor_compatible (src dst : E → V) (h : EdgeBalanced src dst)
    (e : E) : src (balancedSuccessor src dst h e) = dst e := by
  classical
  exact Equiv.ofFiberEquiv_map (fun v => Fintype.equivOfCardEq (h v)) e

/-- The complete finite orbit of an edge under a successor permutation. -/
noncomputable def edgeOrbit (p : Equiv.Perm E) (e : E) : Finset E := by
  classical
  exact Finset.univ.filter (p.SameCycle e)

@[simp] theorem mem_edgeOrbit (p : Equiv.Perm E) (a e : E) :
    e ∈ edgeOrbit p a ↔ p.SameCycle a e := by
  classical
  simp [edgeOrbit]

theorem edgeOrbit_nonempty (p : Equiv.Perm E) (e : E) : (edgeOrbit p e).Nonempty :=
  ⟨e, (mem_edgeOrbit p e e).mpr (Equiv.Perm.SameCycle.refl p e)⟩

theorem edgeOrbit_eq_of_sameCycle {p : Equiv.Perm E} {a b : E}
    (h : p.SameCycle a b) : edgeOrbit p a = edgeOrbit p b := by
  classical
  ext e
  simp only [mem_edgeOrbit]
  exact ⟨fun he => h.symm.trans he, fun he => h.trans he⟩

/-- Each orbit is a single cycle, including a singleton orbit for a loop. -/
theorem edgeOrbit_isCycleOn (p : Equiv.Perm E) (a : E) :
    p.IsCycleOn (edgeOrbit p a : Set E) := by
  classical
  refine ⟨⟨?_, p.injective.injOn, ?_⟩, ?_⟩
  · intro e he
    exact (mem_edgeOrbit p a (p e)).mpr
      (Equiv.Perm.sameCycle_apply_right.mpr ((mem_edgeOrbit p a e).mp he))
  · intro e he
    refine ⟨p.symm e, ?_, p.apply_symm_apply e⟩
    exact (mem_edgeOrbit p a (p.symm e)).mpr
      (Equiv.Perm.sameCycle_symm_apply_right.mpr ((mem_edgeOrbit p a e).mp he))
  · intro e he f hf
    exact ((mem_edgeOrbit p a e).mp he).symm.trans ((mem_edgeOrbit p a f).mp hf)

/-- The finite collection of distinct successor orbits. -/
noncomputable def edgeCyclePartition (p : Equiv.Perm E) : Finset (Finset E) := by
  classical
  exact Finset.univ.image (edgeOrbit p)

theorem edgeCyclePartition_spec {p : Equiv.Perm E} {s : Finset E}
    (hs : s ∈ edgeCyclePartition p) : s.Nonempty ∧ p.IsCycleOn (s : Set E) := by
  classical
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hs
  exact ⟨edgeOrbit_nonempty p e, edgeOrbit_isCycleOn p e⟩

/-- Different successor orbits have disjoint edge sets. -/
theorem edgeCyclePartition_disjoint (p : Equiv.Perm E) :
    Set.PairwiseDisjoint (edgeCyclePartition p : Set (Finset E)) id := by
  classical
  intro s hs t ht hne
  apply Finset.disjoint_left.mpr
  intro e hes het
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ht
  have hab : p.SameCycle a b :=
    ((mem_edgeOrbit p a e).mp hes).trans ((mem_edgeOrbit p b e).mp het).symm
  exact hne (edgeOrbit_eq_of_sameCycle hab)

/-- The orbit cycles cover every edge exactly once. -/
theorem edgeCyclePartition_union (p : Equiv.Perm E) :
    letI : DecidableEq E := Classical.decEq E
    (edgeCyclePartition p).biUnion id = Finset.univ := by
  classical
  apply Finset.eq_univ_iff_forall.mpr
  intro e
  exact Finset.mem_biUnion.mpr ⟨edgeOrbit p e,
    Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩,
    (mem_edgeOrbit p e e).mpr (Equiv.Perm.SameCycle.refl p e)⟩

/-- Additive quantities split as a sum over the edge-disjoint orbit cycles. -/
theorem edgeCyclePartition_sum (p : Equiv.Perm E) (charge : E → ℤ) :
    (∑ s ∈ edgeCyclePartition p, ∑ e ∈ s, charge e) = ∑ e, charge e := by
  classical
  have h := Finset.sum_biUnion (f := charge) (edgeCyclePartition_disjoint p)
  simpa only [id_eq, edgeCyclePartition_union] using h.symm

/-- A nonzero total charge selects an orbit with nonzero charge. -/
theorem exists_nonzero_charge_orbit (p : Equiv.Perm E) (charge : E → ℤ)
    (hcharge : (∑ e, charge e) ≠ 0) :
    ∃ s : Finset E, s.Nonempty ∧ p.IsCycleOn (s : Set E) ∧
      (∑ e ∈ s, charge e) ≠ 0 := by
  classical
  have hs : (∑ s ∈ edgeCyclePartition p, ∑ e ∈ s, charge e) ≠ 0 := by
    rwa [edgeCyclePartition_sum]
  obtain ⟨s, hs, hn⟩ := exists_nonzero_term _ _ hs
  obtain ⟨hne, hcycle⟩ := edgeCyclePartition_spec hs
  exact ⟨s, hne, hcycle, hn⟩

omit [Fintype E] in
/-- Enumerating one permutation cycle counts each of its edges exactly once. -/
theorem cycle_sum_eq (p : Equiv.Perm E) {s : Finset E}
    (hs : p.IsCycleOn (s : Set E)) {a : E} (ha : a ∈ s) (charge : E → ℤ) :
    (∑ k ∈ Finset.range s.card, charge ((p ^ k) a)) = ∑ e ∈ s, charge e := by
  classical
  apply Finset.sum_bij (fun k _ => (p ^ k) a)
  · intro k _
    have hmem : ∀ j : ℕ, (p ^ j) a ∈ s := by
      intro j
      induction j with
      | zero => simpa using ha
      | succ j ih =>
        simpa [pow_succ', Equiv.Perm.mul_apply] using hs.1.mapsTo ih
    exact hmem k
  · intro i hi j hj hij
    exact hs.injOn_pow_apply ha (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  · intro e he
    obtain ⟨k, hk, hke⟩ := hs.exists_pow_eq ha he
    exact ⟨k, Finset.mem_range.mpr hk, hke⟩
  · intro k _
    rfl

/-- A positive finite directed closed trail with distinct indexed edges. -/
structure DirectedClosedTrail (src dst : E → V) where
  length : ℕ
  length_pos : 0 < length
  edge : ℕ → E
  closed : edge length = edge 0
  consecutive : ∀ k < length, src (edge (k + 1)) = dst (edge k)
  distinct : Set.InjOn edge (Set.Iio length)

/-- Sum of an edge charge around a finite directed closed trail. -/
def DirectedClosedTrail.charge {src dst : E → V} (t : DirectedClosedTrail src dst)
    (c : E → ℤ) : ℤ := ∑ k ∈ Finset.range t.length, c (t.edge k)

/-- The vertex sequence determined by the sources of a closed trail's edges. -/
def DirectedClosedTrail.vertex {src dst : E → V} (t : DirectedClosedTrail src dst)
    (k : ℕ) : V := src (t.edge k)

omit [Fintype E] in
/-- The associated vertex sequence is closed. -/
theorem DirectedClosedTrail.vertex_closed {src dst : E → V}
    (t : DirectedClosedTrail src dst) : t.vertex t.length = t.vertex 0 := by
  exact congrArg src t.closed

omit [Fintype E] in
/-- Summing edge endpoint charges agrees with summing along the vertex sequence. -/
theorem DirectedClosedTrail.charge_eq_vertex_sum {src dst : E → V}
    (t : DirectedClosedTrail src dst) (q : V → V → ℤ) :
    t.charge (fun e => q (src e) (dst e)) =
      ∑ k ∈ Finset.range t.length, q (t.vertex k) (t.vertex (k + 1)) := by
  unfold DirectedClosedTrail.charge DirectedClosedTrail.vertex
  apply Finset.sum_congr rfl
  intro k hk
  rw [t.consecutive k (Finset.mem_range.mp hk)]

/--
Balance and nonzero total charge produce an actual closed trail, rather than
assuming the existence of a cycle or of a cycle partition.
-/
theorem exists_nonzero_charge_closedTrail (src dst : E → V) (hb : EdgeBalanced src dst)
    (charge : E → ℤ) (hcharge : (∑ e, charge e) ≠ 0) :
    ∃ t : DirectedClosedTrail src dst, t.charge charge ≠ 0 := by
  classical
  let p := balancedSuccessor src dst hb
  obtain ⟨s, hne, hs, hsum⟩ := exists_nonzero_charge_orbit p charge hcharge
  obtain ⟨a, ha⟩ := hne
  let t : DirectedClosedTrail src dst := {
    length := s.card
    length_pos := Finset.card_pos.mpr ⟨a, ha⟩
    edge := fun k => (p ^ k) a
    closed := by simpa using hs.pow_card_apply ha
    consecutive := by
      intro k _
      simpa [pow_succ', Equiv.Perm.mul_apply] using
        balancedSuccessor_compatible src dst hb ((p ^ k) a)
    distinct := hs.injOn_pow_apply ha }
  refine ⟨t, ?_⟩
  change (∑ k ∈ Finset.range s.card, charge ((p ^ k) a)) ≠ 0
  rwa [cycle_sum_eq p hs ha]


/-- Application to the paper's positive-axis crossing count. -/
theorem balanced_lattice_crossing_trail (src dst : E → LatticeVertex)
    (hb : EdgeBalanced src dst)
    (hcharge : (∑ e, positiveAxisCharge (src e) (dst e)) ≠ 0) :
    ∃ t : DirectedClosedTrail src dst,
      (∃ k ∈ Finset.range t.length, 0 < (t.vertex k).1 ∧
        axisCharge (t.vertex k) (t.vertex (k + 1)) ≠ 0) ∧
      (∃ k ∈ Finset.range t.length, (t.vertex k).1 ≤ 0 ∧
        axisCharge (t.vertex k) (t.vertex (k + 1)) ≠ 0) := by
  obtain ⟨t, ht⟩ := exists_nonzero_charge_closedTrail src dst hb
    (fun e => positiveAxisCharge (src e) (dst e)) hcharge
  have hsum : (∑ k ∈ Finset.range t.length,
      positiveAxisCharge (t.vertex k) (t.vertex (k + 1))) ≠ 0 := by
    rwa [← t.charge_eq_vertex_sum positiveAxisCharge]
  exact ⟨t, closed_walk_has_charges_on_both_sides t.vertex t.length t.vertex_closed hsum⟩

end FiniteEdges

end FreshGaussian
