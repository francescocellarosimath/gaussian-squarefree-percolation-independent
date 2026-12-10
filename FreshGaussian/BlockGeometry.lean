import FreshGaussian.Graph
import FreshGaussian.BoundaryCycles
import Mathlib.Data.Int.Interval

/-!
# Centered Gaussian blocks

The actual half-open blocks of the paper, their partition and cardinality,
and the passage from block connectivity to the squarefree distance graph.
-/

namespace FreshGaussian

/-- The lower coordinate of the centered half-open block. -/
def blockLower (H : ℕ) (a : ℤ) : ℤ := (H : ℤ) * a - (H / 2 : ℕ)

/-- Integer coordinates in one side of a centered block. -/
def blockInterval (H : ℕ) (a : ℤ) : Finset ℤ :=
  Finset.Ico (blockLower H a) (blockLower H a + H)

/-- The standard identification of the integer plane with Gaussian integers. -/
def latticeGaussian : LatticeVertex ↪ GaussianInt where
  toFun a := ⟨a.1, a.2⟩
  inj' := by intro a b h; exact Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h)

/-- The centered half-open square of side `H`, intersected with the Gaussian lattice. -/
def blockSites (H : ℕ) (a : LatticeVertex) : Finset GaussianInt :=
  ((blockInterval H a.1).product (blockInterval H a.2)).map latticeGaussian

@[simp] theorem mem_blockSites (H : ℕ) (a : LatticeVertex) (z : GaussianInt) :
    z ∈ blockSites H a ↔
      blockLower H a.1 ≤ z.re ∧ z.re < blockLower H a.1 + H ∧
      blockLower H a.2 ≤ z.im ∧ z.im < blockLower H a.2 + H := by
  constructor
  · intro hz
    obtain ⟨⟨x,y⟩, hxy, h⟩ := Finset.mem_map.mp hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    have hx' := Finset.mem_Ico.mp hx
    have hy' := Finset.mem_Ico.mp hy
    cases h
    exact ⟨hx'.1, hx'.2, hy'.1, hy'.2⟩
  · intro h
    apply Finset.mem_map.mpr
    exact ⟨(z.re,z.im), Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨h.1,h.2.1⟩, Finset.mem_Ico.mpr ⟨h.2.2.1,h.2.2.2⟩⟩, rfl⟩

@[simp] theorem blockInterval_card (H : ℕ) (a : ℤ) : (blockInterval H a).card = H := by
  simp [blockInterval, Int.card_Ico]

@[simp] theorem blockSites_card (H : ℕ) (a : LatticeVertex) :
    (blockSites H a).card = H ^ 2 := by
  simp [blockSites, Finset.card_product, pow_two]

/-- The unique block coordinate containing the integer `x`. -/
def blockIndexCoord (H : ℕ) (x : ℤ) : ℤ := (x + (H / 2 : ℕ)) / (H : ℤ)

/-- The block containing a Gaussian integer. -/
def blockIndex (H : ℕ) (z : GaussianInt) : LatticeVertex :=
  (blockIndexCoord H z.re, blockIndexCoord H z.im)

theorem blockIndexCoord_spec (H : ℕ) (hH : 0 < H) (x : ℤ) :
    blockLower H (blockIndexCoord H x) ≤ x ∧
      x < blockLower H (blockIndexCoord H x) + H := by
  have hp : (0 : ℤ) < H := by exact_mod_cast hH
  have hlo := Int.emod_nonneg (x + (H / 2 : ℕ)) hp.ne'
  have hhi := Int.emod_lt_of_pos (x + (H / 2 : ℕ)) hp
  have heq := Int.emod_add_ediv_mul (x + (H / 2 : ℕ)) (H : ℤ)
  dsimp [blockLower, blockIndexCoord]
  norm_num only [Int.natCast_ediv] at hlo hhi heq
  constructor <;> nlinarith

theorem mem_blockSites_blockIndex (H : ℕ) (hH : 0 < H) (z : GaussianInt) :
    z ∈ blockSites H (blockIndex H z) := by
  obtain ⟨hx₁,hx₂⟩ := blockIndexCoord_spec H hH z.re
  obtain ⟨hy₁,hy₂⟩ := blockIndexCoord_spec H hH z.im
  exact (mem_blockSites H _ z).mpr ⟨hx₁,hx₂,hy₁,hy₂⟩

theorem blockIndexCoord_eq_of_mem (H : ℕ) (hH : 0 < H) (a x : ℤ)
    (hx : blockLower H a ≤ x ∧ x < blockLower H a + H) :
    blockIndexCoord H x = a := by
  have hp : (0 : ℤ) < H := by exact_mod_cast hH
  obtain ⟨hl,hu⟩ := blockIndexCoord_spec H hH x
  dsimp [blockLower] at hx hl hu
  have hmul : (H : ℤ) * blockIndexCoord H x = (H : ℤ) * a := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hstep : blockIndexCoord H x + 1 ≤ a := by nlinarith
      nlinarith
    · have hstep : a + 1 ≤ blockIndexCoord H x := by nlinarith
      nlinarith
  exact (mul_left_cancel₀ hp.ne' hmul)

theorem blockIndex_eq_of_mem (H : ℕ) (hH : 0 < H) {a : LatticeVertex}
    {z : GaussianInt} (hz : z ∈ blockSites H a) : blockIndex H z = a := by
  obtain ⟨hx₁,hx₂,hy₁,hy₂⟩ := (mem_blockSites H a z).mp hz
  exact Prod.ext (blockIndexCoord_eq_of_mem H hH a.1 z.re ⟨hx₁,hx₂⟩)
    (blockIndexCoord_eq_of_mem H hH a.2 z.im ⟨hy₁,hy₂⟩)

theorem blockSites_disjoint (H : ℕ) (hH : 0 < H) {a b : LatticeVertex} (hab : a ≠ b) :
    Disjoint (blockSites H a) (blockSites H b) := by
  apply Finset.disjoint_left.mpr
  intro z hza hzb
  exact hab ((blockIndex_eq_of_mem H hH hza).symm.trans (blockIndex_eq_of_mem H hH hzb))

/-- The half-open blocks partition every Gaussian lattice site exactly once. -/
theorem existsUnique_block (H : ℕ) (hH : 0 < H) (z : GaussianInt) :
    ∃! a : LatticeVertex, z ∈ blockSites H a := by
  refine ⟨blockIndex H z, mem_blockSites_blockIndex H hH z, ?_⟩
  intro a ha
  exact (blockIndex_eq_of_mem H hH ha).symm

theorem zero_mem_root_block (H : ℕ) (hH : 0 < H) :
    (0 : GaussianInt) ∈ blockSites H (0,0) := by
  rw [mem_blockSites]
  simp only [blockLower, mul_zero, Zsqrtd.re_zero, Zsqrtd.im_zero, zero_sub]
  change -(H / 2 : ℕ) ≤ (0 : ℤ) ∧ (0 : ℤ) < -(H / 2 : ℕ) + H ∧
    -(H / 2 : ℕ) ≤ (0 : ℤ) ∧ (0 : ℤ) < -(H / 2 : ℕ) + H
  have hhalf : H / 2 < H := Nat.div_lt_self hH (by omega)
  omega

theorem one_mem_root_block (H : ℕ) (hH : 4 ≤ H) :
    (1 : GaussianInt) ∈ blockSites H (0,0) := by
  rw [mem_blockSites]
  simp only [blockLower, mul_zero, Zsqrtd.re_one, Zsqrtd.im_one, zero_sub]
  change -(H / 2 : ℕ) ≤ (1 : ℤ) ∧ (1 : ℤ) < -(H / 2 : ℕ) + H ∧
    -(H / 2 : ℕ) ≤ (0 : ℤ) ∧ (0 : ℤ) < -(H / 2 : ℕ) + H
  have hh : H / 2 + 2 ≤ H := by omega
  omega

/-- A block is good precisely when it contains one of the squarefree sites. -/
def GoodBlock (H : ℕ) (a : LatticeVertex) : Prop :=
  ∃ z : GaussianInt, z ∈ blockSites H a ∧ IsSquarefreeSite z

theorem root_block_good (H : ℕ) (hH : 4 ≤ H) : GoodBlock H (0,0) :=
  ⟨1, one_mem_root_block H hH, isSquarefreeSite_one⟩

/-- Edge adjacency of indices in the integer square grid. -/
def BlockAdjacent (a b : LatticeVertex) : Prop :=
  (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨
  (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))

theorem BlockAdjacent.symm {a b : LatticeVertex} (h : BlockAdjacent a b) :
    BlockAdjacent b a := by rcases h with ⟨hx,hy⟩ | ⟨hy,hx⟩ <;> simp_all [BlockAdjacent, or_comm]

theorem BlockAdjacent.ne {a b : LatticeVertex} (h : BlockAdjacent a b) : a ≠ b := by
  intro heq
  subst b
  rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega

/-- The graph of good blocks used in the finite-boundary argument. -/
def goodBlockGraph (H : ℕ) : SimpleGraph LatticeVertex where
  Adj a b := GoodBlock H a ∧ GoodBlock H b ∧ BlockAdjacent a b
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

def goodBlockComponent (H : ℕ) : Set LatticeVertex :=
  {a | (goodBlockGraph H).Reachable (0,0) a}

@[simp] theorem root_mem_goodBlockComponent (H : ℕ) : (0,0) ∈ goodBlockComponent H :=
  SimpleGraph.Reachable.refl _

theorem good_of_mem_goodBlockComponent (H : ℕ) (hH : 4 ≤ H) {a : LatticeVertex}
    (ha : a ∈ goodBlockComponent H) : GoodBlock H a := by
  have hr := (SimpleGraph.reachable_iff_reflTransGen (G := goodBlockGraph H) (0,0) a).mp ha
  induction hr with
  | refl => exact root_block_good H hH
  | tail _ hstep _ => exact hstep.2.1

/-- The union of finitely many distinct blocks has its exact expected size. -/
theorem blockSites_biUnion_card (H : ℕ) (hH : 0 < H) (F : Finset LatticeVertex) :
    (F.biUnion (blockSites H)).card = F.card * H ^ 2 := by
  rw [Finset.card_biUnion]
  · simp
  · intro a _ b _ hab
    exact blockSites_disjoint H hH hab

/-- For even side length this is exactly the symmetric half-open interval in the paper. -/
theorem blockLower_add_length (H : ℕ) (hH : Even H) (a : ℤ) :
    blockLower H a + H = (H : ℤ) * a + (H / 2 : ℕ) := by
  obtain ⟨k,hk⟩ := hH
  have hh : H / 2 + H / 2 = H := by omega
  dsimp [blockLower]
  omega

private theorem coordinate_dist_same (H : ℕ) {a x y : ℤ}
    (hx : blockLower H a ≤ x ∧ x < blockLower H a + H)
    (hy : blockLower H a ≤ y ∧ y < blockLower H a + H) :
    |x-y| ≤ (H : ℤ) := by rw [abs_le]; omega

private theorem coordinate_dist_adjacent (H : ℕ) {a b x y : ℤ}
    (hab : a + 1 = b ∨ b + 1 = a)
    (hx : blockLower H a ≤ x ∧ x < blockLower H a + H)
    (hy : blockLower H b ≤ y ∧ y < blockLower H b + H) :
    |x-y| ≤ 2 * (H : ℤ) := by
  dsimp [blockLower] at hx hy
  rcases hab with hab | hab
  · subst b; rw [abs_le]; constructor <;> nlinarith
  · subst a; rw [abs_le]; constructor <;> nlinarith

private theorem gaussian_norm_le_coordinate_sum (z w : GaussianInt) :
    ‖(z : ℂ) - (w : ℂ)‖ ≤ (|z.re-w.re| : ℤ) + (|z.im-w.im| : ℤ) := by
  simpa only [Complex.sub_re, Complex.sub_im, ← GaussianInt.intCast_re,
    ← GaussianInt.intCast_im, ← Int.cast_sub, Int.cast_abs] using
    Complex.norm_le_abs_re_add_abs_im ((z : ℂ) - (w : ℂ))

/-- Any two sites in one block are within the eventual distance bound. -/
theorem norm_sub_le_three_mul_of_same_block (H : ℕ) {a : LatticeVertex}
    {z w : GaussianInt} (hz : z ∈ blockSites H a) (hw : w ∈ blockSites H a) :
    ‖(z : ℂ) - (w : ℂ)‖ ≤ (3 * H : ℕ) := by
  obtain ⟨hx₁,hx₂,hy₁,hy₂⟩ := (mem_blockSites H a z).mp hz
  obtain ⟨hx₃,hx₄,hy₃,hy₄⟩ := (mem_blockSites H a w).mp hw
  have hx := coordinate_dist_same H ⟨hx₁,hx₂⟩ ⟨hx₃,hx₄⟩
  have hy := coordinate_dist_same H ⟨hy₁,hy₂⟩ ⟨hy₃,hy₄⟩
  have hs : |z.re-w.re| + |z.im-w.im| ≤ (3 * H : ℕ) := by omega
  exact (gaussian_norm_le_coordinate_sum z w).trans (by exact_mod_cast hs)

/-- Sites in edge-adjacent blocks are at Euclidean distance at most `3H`. -/
theorem norm_sub_le_three_mul_of_adjacent_blocks (H : ℕ) {a b : LatticeVertex}
    (hab : BlockAdjacent a b) {z w : GaussianInt}
    (hz : z ∈ blockSites H a) (hw : w ∈ blockSites H b) :
    ‖(z : ℂ) - (w : ℂ)‖ ≤ (3 * H : ℕ) := by
  obtain ⟨hx₁,hx₂,hy₁,hy₂⟩ := (mem_blockSites H a z).mp hz
  obtain ⟨hx₃,hx₄,hy₃,hy₄⟩ := (mem_blockSites H b w).mp hw
  have hs : |z.re-w.re| + |z.im-w.im| ≤ (3 * H : ℕ) := by
    rcases hab with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · rw [← hx] at hx₃ hx₄
      have hb₁ := coordinate_dist_same H ⟨hx₁,hx₂⟩ ⟨hx₃,hx₄⟩
      have hb₂ := coordinate_dist_adjacent H hy ⟨hy₁,hy₂⟩ ⟨hy₃,hy₄⟩
      omega
    · rw [← hy] at hy₃ hy₄
      have hb₁ := coordinate_dist_adjacent H hx ⟨hx₁,hx₂⟩ ⟨hx₃,hx₄⟩
      have hb₂ := coordinate_dist_same H ⟨hy₁,hy₂⟩ ⟨hy₃,hy₄⟩
      omega
  exact (gaussian_norm_le_coordinate_sum z w).trans (by exact_mod_cast hs)

/-- A chosen squarefree site in each good block. -/
noncomputable def goodBlockRepresentative (H : ℕ) (a : LatticeVertex) : Site := by
  classical
  exact if h : GoodBlock H a then
    ⟨Classical.choose h, (Classical.choose_spec h).2⟩ else root

theorem goodBlockRepresentative_mem (H : ℕ) (a : LatticeVertex) (ha : GoodBlock H a) :
    (goodBlockRepresentative H a : GaussianInt) ∈ blockSites H a := by
  classical
  simp only [goodBlockRepresentative, dite_eq_left ha]
  exact (Classical.choose_spec ha).1

/-- The representative map carries every good-block edge to a squarefree graph edge. -/
noncomputable def goodBlockGraphHom (H : ℕ) (hH : 0 < H) :
    goodBlockGraph H →g distanceGraph (3*H) where
  toFun := goodBlockRepresentative H
  map_rel' := by
    intro a b h
    have hma := goodBlockRepresentative_mem H a h.1
    have hmb := goodBlockRepresentative_mem H b h.2.1
    refine ⟨?_, norm_sub_le_three_mul_of_adjacent_blocks H h.2.2 hma hmb⟩
    intro heq
    have hv := congrArg (fun z : Site => (z : GaussianInt)) heq
    rw [hv] at hma
    exact h.2.2.ne ((blockIndex_eq_of_mem H hH hma).symm.trans
      (blockIndex_eq_of_mem H hH hmb))

theorem root_reachable_goodBlockRepresentative (H : ℕ) (hH : 4 ≤ H)
    {a : LatticeVertex} (ha : a ∈ goodBlockComponent H) :
    (distanceGraph (3*H)).Reachable root (goodBlockRepresentative H a) := by
  have hpos : 0 < H := by omega
  have hroot : (distanceGraph (3*H)).Reachable root (goodBlockRepresentative H (0,0)) := by
    by_cases heq : root = goodBlockRepresentative H (0,0)
    · rw [← heq]
    · apply SimpleGraph.Adj.reachable
      exact ⟨heq, norm_sub_le_three_mul_of_same_block H (one_mem_root_block H hH)
        (goodBlockRepresentative_mem H (0,0) (root_block_good H hH))⟩
  exact hroot.trans (ha.map (goodBlockGraphHom H hpos))

/-- The paper's block lifting lemma, for the actual Gaussian squarefree graph. -/
theorem percolates_of_infinite_goodBlockComponent (H : ℕ) (hH : 4 ≤ H)
    (hinf : (goodBlockComponent H).Infinite) : Percolates (3*H) := by
  intro hfinite
  apply hinf
  apply (hfinite.image (fun z : Site => blockIndex H (z : GaussianInt))).subset
  intro a ha
  refine ⟨goodBlockRepresentative H a, root_reachable_goodBlockRepresentative H hH ha, ?_⟩
  exact blockIndex_eq_of_mem H (by omega)
    (goodBlockRepresentative_mem H a (good_of_mem_goodBlockComponent H hH ha))

/-- The exact lower endpoint in real coordinates when `H` is even. -/
theorem blockLower_cast_eq (H : ℕ) (hH : Even H) (a : ℤ) :
    (blockLower H a : ℝ) = (H : ℝ) * a - (H : ℝ)/2 := by
  have hhalf : H / 2 + H / 2 = H := by obtain ⟨k,hk⟩ := hH; omega
  have hhalf' : ((H/2 : ℕ) : ℝ) + ((H/2 : ℕ) : ℝ) = (H : ℝ) := by exact_mod_cast hhalf
  simp only [blockLower, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  linarith

/-- Coordinate bounds in the paper's centered real square. -/
theorem mem_blockSites_centered_bounds (H : ℕ) (hH : Even H) (a : LatticeVertex)
    {z : GaussianInt} (hz : z ∈ blockSites H a) :
    (H : ℝ)*a.1 - H/2 ≤ (z.re : ℝ) ∧ (z.re : ℝ) < (H : ℝ)*a.1 + H/2 ∧
    (H : ℝ)*a.2 - H/2 ≤ (z.im : ℝ) ∧ (z.im : ℝ) < (H : ℝ)*a.2 + H/2 := by
  obtain ⟨hx₁,hx₂,hy₁,hy₂⟩ := (mem_blockSites H a z).mp hz
  have hl₁ := blockLower_cast_eq H hH a.1
  have hl₂ := blockLower_cast_eq H hH a.2
  have hx₁' : (blockLower H a.1 : ℝ) ≤ (z.re : ℝ) := by exact_mod_cast hx₁
  have hx₂' : (z.re : ℝ) < (blockLower H a.1 : ℝ) + H := by exact_mod_cast hx₂
  have hy₁' : (blockLower H a.2 : ℝ) ≤ (z.im : ℝ) := by exact_mod_cast hy₁
  have hy₂' : (z.im : ℝ) < (blockLower H a.2 : ℝ) + H := by exact_mod_cast hy₂
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end FreshGaussian
