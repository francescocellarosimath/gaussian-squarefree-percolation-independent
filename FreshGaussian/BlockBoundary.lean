import FreshGaussian.BlockGeometry

/-!
# Cancellation of the boundary of finitely many centered squares

Edges carry their left block and side, so cancellation and the right-hand
block are explicit. Coordinates are doubled block coordinates; physical
coordinates are obtained by multiplying by `H/2`.
-/

namespace FreshGaussian

abbrev BlockSide := Fin 4
abbrev BlockEdge := LatticeVertex × BlockSide

def blockSideSrc (a : LatticeVertex) (s : BlockSide) : LatticeVertex :=
  match s.val with
  | 0 => (2*a.1-1, 2*a.2-1)
  | 1 => (2*a.1+1, 2*a.2-1)
  | 2 => (2*a.1+1, 2*a.2+1)
  | _ => (2*a.1-1, 2*a.2+1)

def blockSideDst (a : LatticeVertex) (s : BlockSide) : LatticeVertex :=
  match s.val with
  | 0 => (2*a.1+1, 2*a.2-1)
  | 1 => (2*a.1+1, 2*a.2+1)
  | 2 => (2*a.1-1, 2*a.2+1)
  | _ => (2*a.1-1, 2*a.2-1)

def blockSideRight (a : LatticeVertex) (s : BlockSide) : LatticeVertex :=
  match s.val with
  | 0 => (a.1, a.2-1)
  | 1 => (a.1+1, a.2)
  | 2 => (a.1, a.2+1)
  | _ => (a.1-1, a.2)

def blockSideOpposite (s : BlockSide) : BlockSide := s + 2

def blockEdgeReverse (e : BlockEdge) : BlockEdge :=
  (blockSideRight e.1 e.2, blockSideOpposite e.2)

theorem blockEdgeReverse_reverse (e : BlockEdge) :
    blockEdgeReverse (blockEdgeReverse e) = e := by
  obtain ⟨a,s⟩ := e
  fin_cases s <;> ext <;> norm_num [blockEdgeReverse, blockSideRight, blockSideOpposite]

theorem blockEdgeReverse_ne (e : BlockEdge) : blockEdgeReverse e ≠ e := by
  obtain ⟨a,s⟩ := e
  intro heq
  have hs := congrArg Prod.snd heq
  fin_cases s <;> norm_num [blockEdgeReverse, blockSideOpposite] at hs

theorem blockEdgeReverse_src (e : BlockEdge) :
    blockSideSrc (blockEdgeReverse e).1 (blockEdgeReverse e).2 =
      blockSideDst e.1 e.2 := by
  obtain ⟨a,s⟩ := e
  fin_cases s <;> ext <;> norm_num [blockEdgeReverse, blockSideSrc, blockSideDst,
    blockSideRight, blockSideOpposite] <;> omega

theorem blockEdgeReverse_dst (e : BlockEdge) :
    blockSideDst (blockEdgeReverse e).1 (blockEdgeReverse e).2 =
      blockSideSrc e.1 e.2 := by
  have h := blockEdgeReverse_src (blockEdgeReverse e)
  simpa only [blockEdgeReverse_reverse] using h.symm

theorem blockSideRight_adjacent (a : LatticeVertex) (s : BlockSide) :
    BlockAdjacent a (blockSideRight a s) := by
  fin_cases s <;> simp [BlockAdjacent, blockSideRight]

/-- All four oriented sides of each square. -/
def rawBlockEdges (A : Finset LatticeVertex) : Finset BlockEdge := A.product Finset.univ

/-- The actual edges remaining after opposite sides are canceled. -/
def boundaryBlockEdges (A : Finset LatticeVertex) : Finset BlockEdge :=
  (rawBlockEdges A).filter fun e => blockSideRight e.1 e.2 ∉ A

/-- Precisely the sides which are canceled in pairs. -/
def internalBlockEdges (A : Finset LatticeVertex) : Finset BlockEdge :=
  (rawBlockEdges A).filter fun e => blockSideRight e.1 e.2 ∈ A

@[simp] theorem mem_boundaryBlockEdges (A : Finset LatticeVertex) (e : BlockEdge) :
    e ∈ boundaryBlockEdges A ↔ e.1 ∈ A ∧ blockSideRight e.1 e.2 ∉ A := by
  simp [boundaryBlockEdges, rawBlockEdges]

@[simp] theorem mem_internalBlockEdges (A : Finset LatticeVertex) (e : BlockEdge) :
    e ∈ internalBlockEdges A ↔ e.1 ∈ A ∧ blockSideRight e.1 e.2 ∈ A := by
  simp [internalBlockEdges, rawBlockEdges]

theorem blockEdgeReverse_mem_internal (A : Finset LatticeVertex) {e : BlockEdge}
    (he : e ∈ internalBlockEdges A) : blockEdgeReverse e ∈ internalBlockEdges A := by
  rw [mem_internalBlockEdges] at he ⊢
  refine ⟨he.2, ?_⟩
  have h := congrArg Prod.fst (blockEdgeReverse_reverse e)
  change blockSideRight (blockEdgeReverse e).1 (blockEdgeReverse e).2 = e.1 at h
  rw [h]
  exact he.1

/-- Opposite internal sides cancel for every antisymmetric edge quantity. -/
theorem internalBlockEdges_sum_zero (A : Finset LatticeVertex) (f : BlockEdge → ℤ)
    (hf : ∀ e, f (blockEdgeReverse e) = -f e) :
    (∑ e ∈ internalBlockEdges A, f e) = 0 := by
  apply Finset.sum_involution (fun e _ => blockEdgeReverse e)
  · intro e _; rw [hf]; omega
  · intro e _ _; exact blockEdgeReverse_ne e
  · intro e he; exact blockEdgeReverse_mem_internal A he
  · intro e _; exact blockEdgeReverse_reverse e

/-- Cancellation preserves the total of every antisymmetric quantity. -/
theorem boundaryBlockEdges_sum_eq (A : Finset LatticeVertex) (f : BlockEdge → ℤ)
    (hf : ∀ e, f (blockEdgeReverse e) = -f e) :
    (∑ e ∈ boundaryBlockEdges A, f e) = ∑ e ∈ rawBlockEdges A, f e := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (rawBlockEdges A)
    (fun e => blockSideRight e.1 e.2 ∈ A) f
  have hz := internalBlockEdges_sum_zero A f hf
  change (∑ e ∈ internalBlockEdges A, f e) +
    (∑ e ∈ boundaryBlockEdges A, f e) = _ at hsplit
  rw [hz, zero_add] at hsplit
  exact hsplit

/-- The vertex divergence of an indexed edge. -/
def blockEdgeDivergence (v : LatticeVertex) (e : BlockEdge) : ℤ :=
  (if blockSideDst e.1 e.2 = v then 1 else 0) -
    (if blockSideSrc e.1 e.2 = v then 1 else 0)

theorem blockEdgeDivergence_reverse (v : LatticeVertex) (e : BlockEdge) :
    blockEdgeDivergence v (blockEdgeReverse e) = -blockEdgeDivergence v e := by
  simp only [blockEdgeDivergence, blockEdgeReverse_src, blockEdgeReverse_dst]
  omega

theorem square_divergence_zero (v a : LatticeVertex) :
    (∑ s : BlockSide, blockEdgeDivergence v (a,s)) = 0 := by
  simp only [Fin.sum_univ_succ,
    blockEdgeDivergence, blockSideSrc, blockSideDst, Fin.val_zero, Fin.val_succ]
  ring

theorem boundary_divergence_zero (A : Finset LatticeVertex) (v : LatticeVertex) :
    (∑ e ∈ boundaryBlockEdges A, blockEdgeDivergence v e) = 0 := by
  rw [boundaryBlockEdges_sum_eq A _ (blockEdgeDivergence_reverse v)]
  rw [rawBlockEdges, Finset.product_eq_sprod]
  have hprod := Finset.sum_product A (Finset.univ : Finset BlockSide) (blockEdgeDivergence v)
  rw [hprod]
  simp only [square_divergence_zero, Finset.sum_const_zero]

/-- The finite type of the boundary edges, with their actual endpoint maps. -/
abbrev BoundaryBlockEdge (A : Finset LatticeVertex) := {e // e ∈ boundaryBlockEdges A}

def boundaryBlockSrc (A : Finset LatticeVertex) (e : BoundaryBlockEdge A) : LatticeVertex :=
  blockSideSrc e.1.1 e.1.2

def boundaryBlockDst (A : Finset LatticeVertex) (e : BoundaryBlockEdge A) : LatticeVertex :=
  blockSideDst e.1.1 e.1.2

/-- Actual cancellation leaves equal incoming and outgoing edge counts at every vertex. -/
theorem boundaryBlockEdges_balanced (A : Finset LatticeVertex) :
    EdgeBalanced (boundaryBlockSrc A) (boundaryBlockDst A) := by
  classical
  intro v
  have hs : (∑ e : BoundaryBlockEdge A, blockEdgeDivergence v e.val) = 0 :=
    (Finset.sum_subtype (boundaryBlockEdges A) (by intro e; rfl)
      (blockEdgeDivergence v)).symm.trans (boundary_divergence_zero A v)
  simp only [blockEdgeDivergence] at hs
  rw [Finset.sum_sub_distrib] at hs
  have hc₁ : (Fintype.card {e : BoundaryBlockEdge A // boundaryBlockDst A e = v} : ℤ) =
      ∑ e : BoundaryBlockEdge A, if boundaryBlockDst A e = v then (1:ℤ) else 0 := by
    simp only [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  have hc₂ : (Fintype.card {e : BoundaryBlockEdge A // boundaryBlockSrc A e = v} : ℤ) =
      ∑ e : BoundaryBlockEdge A, if boundaryBlockSrc A e = v then (1:ℤ) else 0 := by
    simp only [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  have hs' : (∑ e : BoundaryBlockEdge A, if boundaryBlockDst A e = v then (1:ℤ) else 0) -
      (∑ e : BoundaryBlockEdge A, if boundaryBlockSrc A e = v then (1:ℤ) else 0) = 0 := by
    convert hs using 1; congr 3
  have hcard : Fintype.card {e : BoundaryBlockEdge A // boundaryBlockDst A e = v} =
      Fintype.card {e : BoundaryBlockEdge A // boundaryBlockSrc A e = v} := by
    exact_mod_cast (show (Fintype.card {e : BoundaryBlockEdge A // boundaryBlockDst A e = v} : ℤ) =
      (Fintype.card {e : BoundaryBlockEdge A // boundaryBlockSrc A e = v} : ℤ) by omega)
  let eqv := Fintype.equivOfCardEq hcard
  exact @Fintype.card_congr _ _
    (@Subtype.fintype (BoundaryBlockEdge A) (fun e => boundaryBlockDst A e = v)
      (fun _ => Classical.propDecidable _) (Finset.Subtype.fintype (boundaryBlockEdges A)))
    (@Subtype.fintype (BoundaryBlockEdge A) (fun e => boundaryBlockSrc A e = v)
      (fun _ => Classical.propDecidable _) (Finset.Subtype.fintype (boundaryBlockEdges A))) eqv

private theorem positiveAxisCharge_reverse_axisParallel (u v : LatticeVertex)
    (h : u.1 = v.1 ∨ u.2 = v.2) :
    positiveAxisCharge v u = -positiveAxisCharge u v := by
  rcases h with h | h
  · unfold positiveAxisCharge
    rw [h]
    split
    · exact axisCharge_reverse u v
    · simp
  · simp [positiveAxisCharge, axisCharge, h]

theorem blockSide_axisParallel (a : LatticeVertex) (s : BlockSide) :
    (blockSideSrc a s).1 = (blockSideDst a s).1 ∨
      (blockSideSrc a s).2 = (blockSideDst a s).2 := by
  fin_cases s <;> simp [blockSideSrc, blockSideDst]

theorem blockEdgePositiveCharge_reverse (e : BlockEdge) :
    positiveAxisCharge (blockSideSrc (blockEdgeReverse e).1 (blockEdgeReverse e).2)
      (blockSideDst (blockEdgeReverse e).1 (blockEdgeReverse e).2) =
    -positiveAxisCharge (blockSideSrc e.1 e.2) (blockSideDst e.1 e.2) := by
  rw [blockEdgeReverse_src, blockEdgeReverse_dst]
  exact positiveAxisCharge_reverse_axisParallel _ _ (blockSide_axisParallel e.1 e.2)

theorem square_positiveCharge (a : LatticeVertex) :
    (∑ s : BlockSide, positiveAxisCharge (blockSideSrc a s) (blockSideDst a s)) =
      if a = (0,0) then 1 else 0 := by
  rw [← centered_block_charge a]
  simp only [Fin.sum_univ_succ, blockSideSrc, blockSideDst,
    Fin.val_zero, Fin.val_succ, rectanglePositiveCharge]
  ring

/-- The finite boundary has charge one exactly when the root block belongs to the finite set. -/
theorem boundaryBlockEdges_positiveCharge (A : Finset LatticeVertex) :
    (∑ e : BoundaryBlockEdge A, positiveAxisCharge (boundaryBlockSrc A e)
      (boundaryBlockDst A e)) = if (0,0) ∈ A then 1 else 0 := by
  classical
  change (∑ e : BoundaryBlockEdge A, positiveAxisCharge
    (blockSideSrc e.val.1 e.val.2) (blockSideDst e.val.1 e.val.2)) = _
  rw [← Finset.sum_subtype (boundaryBlockEdges A) (by intro e; rfl)
    (fun e : BlockEdge => positiveAxisCharge (blockSideSrc e.1 e.2) (blockSideDst e.1 e.2))]
  rw [boundaryBlockEdges_sum_eq A _ blockEdgePositiveCharge_reverse]
  rw [rawBlockEdges, Finset.product_eq_sprod]
  rw [Finset.sum_product A (Finset.univ : Finset BlockSide)
    (fun e : BlockEdge => positiveAxisCharge (blockSideSrc e.1 e.2) (blockSideDst e.1 e.2))]
  simp only [square_positiveCharge]
  simp

/-- Every exterior block next to a finite good component is bad. -/
theorem boundaryBlock_right_bad (H : ℕ) (hH : 4 ≤ H) (A : Finset LatticeVertex)
    (hA : ∀ a, a ∈ A ↔ a ∈ goodBlockComponent H) (e : BoundaryBlockEdge A) :
    ¬ GoodBlock H (blockSideRight e.1.1 e.1.2) := by
  intro hgood
  obtain ⟨ha,hout⟩ := (mem_boundaryBlockEdges A e.1).mp e.2
  have hreach : (goodBlockGraph H).Reachable (0,0) e.1.1 := (hA _).mp ha
  have hstep : (goodBlockGraph H).Adj e.1.1 (blockSideRight e.1.1 e.1.2) :=
    ⟨good_of_mem_goodBlockComponent H hH hreach, hgood, blockSideRight_adjacent _ _⟩
  exact hout ((hA _).mpr (hreach.trans hstep.reachable))

/-- A finite root component yields an actual distinct-edge closed crossing trail. -/
theorem finite_goodBlockComponent_crossing_trail (H : ℕ)
    (hfinite : (goodBlockComponent H).Finite) :
    ∃ A : Finset LatticeVertex, (∀ a, a ∈ A ↔ a ∈ goodBlockComponent H) ∧
      ∃ t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A),
      (∃ k ∈ Finset.range t.length, 0 < (t.vertex k).1 ∧
        axisCharge (t.vertex k) (t.vertex (k+1)) ≠ 0) ∧
      (∃ k ∈ Finset.range t.length, (t.vertex k).1 ≤ 0 ∧
        axisCharge (t.vertex k) (t.vertex (k+1)) ≠ 0) := by
  classical
  let A := hfinite.toFinset
  have hA : ∀ a, a ∈ A ↔ a ∈ goodBlockComponent H := by simp [A]
  refine ⟨A,hA,?_⟩
  apply balanced_lattice_crossing_trail
  · exact boundaryBlockEdges_balanced A
  · rw [boundaryBlockEdges_positiveCharge]
    have hroot : (0,0) ∈ A := (hA _).mpr (root_mem_goodBlockComponent H)
    simp [hroot]

/-- The distinct indexed edges used by a closed boundary trail. -/
def boundaryTrailEdges {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) :
    Finset (BoundaryBlockEdge A) := (Finset.range t.length).image t.edge

/-- The distinct blocks on the right of the selected trail. -/
def boundaryTrailRightBlocks {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) :
    Finset LatticeVertex :=
  (boundaryTrailEdges t).image (fun e => blockSideRight e.val.1 e.val.2)

theorem boundaryTrailEdges_card {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) :
    (boundaryTrailEdges t).card = t.length := by
  rw [boundaryTrailEdges, Finset.card_image_iff.mpr]
  · exact Finset.card_range _
  · intro i hi j hj hij
    exact t.distinct (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij

theorem boundaryTrailRightBlocks_nonempty {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) :
    (boundaryTrailRightBlocks t).Nonempty := by
  apply Finset.Nonempty.image
  exact ⟨t.edge 0, Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr t.length_pos,rfl⟩⟩

/-- A right-hand block has only four sides, and no indexed trail edge repeats. -/
theorem boundaryTrail_length_le_four_card_right {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) :
    t.length ≤ 4 * (boundaryTrailRightBlocks t).card := by
  have hinj : Function.Injective (fun e : BoundaryBlockEdge A => blockEdgeReverse e.val) := by
    intro e f hef
    apply Subtype.ext
    have h := congrArg blockEdgeReverse hef
    simpa only [blockEdgeReverse_reverse] using h
  have hsub : (boundaryTrailEdges t).image (fun e => blockEdgeReverse e.val) ⊆
      (boundaryTrailRightBlocks t).product (Finset.univ : Finset BlockSide) := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_image.mpr ⟨f,hf,rfl⟩,Finset.mem_univ _⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, boundaryTrailEdges_card] at hc
  simpa [Finset.product_eq_sprod, Finset.card_product, Nat.mul_comm] using hc

theorem boundaryTrailRightBlocks_bad (H : ℕ) (hH : 4 ≤ H) (A : Finset LatticeVertex)
    (hA : ∀ a, a ∈ A ↔ a ∈ goodBlockComponent H)
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) :
    ∀ a ∈ boundaryTrailRightBlocks t, ¬ GoodBlock H a := by
  intro a ha
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp ha
  exact boundaryBlock_right_bad H hH A hA e

/-- All sites belonging to the right-hand bad blocks. -/
def boundaryTrailSites (H : ℕ) {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) : Finset GaussianInt :=
  (boundaryTrailRightBlocks t).biUnion (blockSites H)

theorem boundaryTrailSites_card (H : ℕ) (hH : 0 < H) {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) :
    (boundaryTrailSites H t).card = (boundaryTrailRightBlocks t).card * H ^ 2 :=
  blockSites_biUnion_card H hH _

theorem boundaryTrailSites_not_squarefree (H : ℕ) (hH : 4 ≤ H) (A : Finset LatticeVertex)
    (hA : ∀ a, a ∈ A ↔ a ∈ goodBlockComponent H)
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) :
    ∀ z ∈ boundaryTrailSites H t, z ≠ 0 ∧ ¬ Squarefree z := by
  intro z hz
  obtain ⟨a,ha,hza⟩ := Finset.mem_biUnion.mp hz
  have hbad := boundaryTrailRightBlocks_bad H hH A hA t a ha
  have hz0 : z ≠ 0 := by
    intro heq
    rw [heq] at hza
    have haroot := (blockIndex_eq_of_mem H (by omega) hza).symm.trans
      (blockIndex_eq_of_mem H (by omega) (zero_mem_root_block H (by omega)))
    exact hbad (haroot ▸ root_block_good H hH)
  exact ⟨hz0,fun hs => hbad ⟨z,hza,hz0,hs⟩⟩

end FreshGaussian
