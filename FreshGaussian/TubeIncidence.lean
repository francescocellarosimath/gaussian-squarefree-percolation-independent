import FreshGaussian.Curve
import FreshGaussian.Arithmetic
import FreshGaussian.IntegerGrids
import FreshGaussian.GlobalEnergy
import Mathlib.Data.Fintype.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite tube witnesses and gap geometry

The geometric assertions in this module concern the actual Gaussian square
lattices and the actual finite-time tube. The angular counting estimate is not
assumed in these results.
-/
namespace FreshGaussian

open scoped BigOperators
noncomputable section

/-- A labelled cell of one of the paper's two integer grids. -/
structure TubeCell where
  level : ℕ
  label : Fin 2
  index : ℤ
  deriving DecidableEq

def TubeCell.length (c : TubeCell) : ℝ := (2 : ℝ) ^ c.level

def TubeCell.left (c : TubeCell) : ℝ := gridEndpoint c.level c.label c.index

def TubeCell.right (c : TubeCell) : ℝ := gridEndpoint c.level c.label (c.index + 1)

def TubeCell.carrier (c : TubeCell) : Set ℝ := gridCell c.level c.label c.index

@[simp] theorem TubeCell.length_pos (c : TubeCell) : 0 < c.length := by
  exact pow_pos (by norm_num) _

@[simp] theorem TubeCell.right_sub_left (c : TubeCell) : c.right - c.left = c.length := by
  have h := gridEndpoint_step c.level c.label c.index
  dsimp [TubeCell.right, TubeCell.left, TubeCell.length]
  simpa only [Int.cast_sub, dyadicScale, Int.cast_pow, Int.cast_ofNat] using
    congrArg (fun x : ℤ => (x : ℝ)) h

/-- The metric estimate which turns two tube witnesses into a time gap. -/
theorem tube_witness_dist_le {N : ℕ} (f : UnitMeshCurve N) {W t u : ℝ}
    {z w : ℂ} (hz : ‖z - f t‖ ≤ W) (hw : ‖w - f u‖ ≤ W) :
    ‖z - w‖ ≤ |t - u| + 2 * W := by
  have hf := f.one_lipschitz.dist_le_mul t u
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs] at hf
  have htri : ‖z - w‖ ≤ ‖z - f t‖ + ‖f t - f u‖ + ‖f u - w‖ :=
    by simpa only [dist_eq_norm] using dist_triangle4 z (f t) (f u) w
  rw [norm_sub_rev (f u) w] at htri
  linarith

/-- Consecutive witnesses for distinct points in one square lattice are separated. -/
theorem tube_witness_gap {N : ℕ} (f : UnitMeshCurve N) {W t u : ℝ}
    {p z w : GaussianInt} (hz : p ^ 2 ∣ z) (hw : p ^ 2 ∣ w) (hne : z ≠ w)
    (hzt : ‖(z : ℂ) - f t‖ ≤ W) (hwu : ‖(w : ℂ) - f u‖ ≤ W) :
    (q p : ℝ) - 2 * W ≤ |t - u| := by
  have hsep := q_le_complex_dist_of_sq_dvd hz hw hne
  have hclose := tube_witness_dist_le f hzt hwu
  linarith

/-- A witness time is unique as an identifier of a lattice point when `2W<q`. -/
theorem tube_witness_time_inj {N : ℕ} (f : UnitMeshCurve N) {W : ℝ}
    {p : GaussianInt} (hW : 2 * W < (q p : ℝ)) (X : Finset GaussianInt)
    (τ : GaussianInt → ℝ) (hlattice : ∀ z ∈ X, p ^ 2 ∣ z)
    (htube : ∀ z ∈ X, ‖(z : ℂ) - f (τ z)‖ ≤ W) : Set.InjOn τ X := by
  intro z hz w hw heq
  by_contra hne
  have hg := tube_witness_gap f (hlattice z hz) (hlattice w hw) hne
    (htube z hz) (htube w hw)
  rw [heq, sub_self, abs_zero] at hg
  linarith

/-- Every finite set equipped with injective real labels has an increasing enumeration. -/
theorem exists_increasing_enumeration {α : Type*} (X : Finset α) (τ : α → ℝ)
    (hinj : Set.InjOn τ X) :
    ∃ e : Fin X.card ≃ {x // x ∈ X}, StrictMono (fun i => τ (e i)) := by
  classical
  let : LinearOrder {x // x ∈ X} := LinearOrder.lift'
    (fun x : {x // x ∈ X} => τ x) (fun x y h => Subtype.ext (hinj x.property y.property h))
  let e : Fin X.card ≃o {x // x ∈ X} := monoEquivOfFin _ (by simp)
  refine ⟨e.toEquiv, ?_⟩
  intro a b hab
  exact e.strictMono hab

/-- Chosen tube witnesses, ordered separately for one prime-square set. -/
structure OrderedTubeWitnesses {N : ℕ} (f : UnitMeshCurve N) (W : ℝ)
    (p : GaussianInt) (X : Finset GaussianInt) where
  point : Fin X.card ≃ {z // z ∈ X}
  time : Fin X.card → ℝ
  increasing : StrictMono time
  time_mem : ∀ i, time i ∈ Set.Icc (0 : ℝ) N
  lattice : ∀ i, p ^ 2 ∣ (point i).val
  close : ∀ i, ‖((point i).val : ℂ) - f (time i)‖ ≤ W

/-- Actual finite tube sets admit ordered witnesses, without a generic ordering hypothesis. -/
theorem exists_orderedTubeWitnesses {N : ℕ} (f : UnitMeshCurve N) {W : ℝ}
    {p : GaussianInt} (hW : 2 * W < (q p : ℝ)) (X : Finset GaussianInt)
    (hlattice : ∀ z ∈ X, p ^ 2 ∣ z)
    (htube : ∀ z ∈ X, (z : ℂ) ∈ curveTube f W) :
    Nonempty (OrderedTubeWitnesses f W p X) := by
  classical
  choose τ hτ using fun z : {z // z ∈ X} => htube z z.property
  let τ' : GaussianInt → ℝ := fun z => if hz : z ∈ X then τ ⟨z, hz⟩ else 0
  have ht : ∀ z ∈ X, ‖(z : ℂ) - f (τ' z)‖ ≤ W := by
    intro z hz
    simpa only [τ', dite_eq_left hz] using (hτ ⟨z, hz⟩).2
  obtain ⟨e, he⟩ := exists_increasing_enumeration X τ'
    (tube_witness_time_inj f hW X τ' hlattice ht)
  refine ⟨⟨e, fun i => τ' (e i), he, ?_, ?_, ?_⟩⟩
  · intro i
    simpa only [τ', dite_eq_left (e i).property] using (hτ (e i)).1
  · intro i
    exact hlattice _ (e i).property
  · intro i
    exact ht _ (e i).property

/-- Left endpoint index of a gap in an ordered list. -/
def gapLeft {m : ℕ} (i : Fin (m - 1)) : Fin m := ⟨i, by omega⟩

/-- Right endpoint index of a gap in an ordered list. -/
def gapRight {m : ℕ} (i : Fin (m - 1)) : Fin m := ⟨i + 1, by omega⟩

@[simp] theorem gapLeft_succ {m : ℕ} (i : Fin m) :
    gapLeft (m := m + 1) i = i.castSucc := by ext; rfl

@[simp] theorem gapRight_succ {m : ℕ} (i : Fin m) :
    gapRight (m := m + 1) i = i.succ := by ext; rfl

/-- There are exactly `(|X|-1)₊` consecutive gaps, including the empty case. -/
def OrderedTubeWitnesses.gapLength {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} (o : OrderedTubeWitnesses f W p X)
    (i : Fin (X.card - 1)) : ℝ := o.time (gapRight i) - o.time (gapLeft i)

theorem OrderedTubeWitnesses.gap_pos {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} (o : OrderedTubeWitnesses f W p X)
    (i : Fin (X.card - 1)) : 0 < o.gapLength i := by
  exact sub_pos.mpr (o.increasing (by simp [gapLeft, gapRight, Fin.lt_def]))

theorem OrderedTubeWitnesses.gap_lower {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} (o : OrderedTubeWitnesses f W p X)
    (i : Fin (X.card - 1)) : (q p : ℝ) - 2 * W ≤ o.gapLength i := by
  have hne : (o.point (gapLeft i)).val ≠ (o.point (gapRight i)).val := by
    intro heq
    have hi := o.point.injective (Subtype.ext heq)
    have hv := congrArg Fin.val hi
    simp [gapLeft, gapRight] at hv
  have hg := tube_witness_gap f (o.lattice (gapLeft i)) (o.lattice (gapRight i))
    hne (o.close (gapLeft i)) (o.close (gapRight i))
  have ht : o.time (gapLeft i) ≤ o.time (gapRight i) :=
    (o.increasing (by simp [gapLeft, gapRight, Fin.lt_def])).le
  simpa only [OrderedTubeWitnesses.gapLength, abs_of_nonpos (sub_nonpos.mpr ht), neg_sub]
    using hg

/-- Every individual gap lies inside the finite time support. -/
theorem OrderedTubeWitnesses.gap_le_duration {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} (o : OrderedTubeWitnesses f W p X)
    (i : Fin (X.card - 1)) : o.gapLength i ≤ N := by
  have hl := (o.time_mem (gapLeft i)).1
  have hr := (o.time_mem (gapRight i)).2
  dsimp [OrderedTubeWitnesses.gapLength]
  linarith

/-- Each sufficiently long consecutive gap has the paper's actual strict dyadic capture. -/
theorem OrderedTubeWitnesses.gap_capture {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} (o : OrderedTubeWitnesses f W p X)
    (i : Fin (X.card - 1)) (hd : 2 ≤ o.gapLength i) :
    ∃ n : ℕ, 8 * o.gapLength i ≤ (dyadicScale n : ℝ) ∧
      (dyadicScale n : ℝ) < 16 * o.gapLength i ∧
      ∃ j : ℤ, (j = 0 ∨ j = 1) ∧ ∃ m : ℤ,
        Set.Icc (o.time (gapLeft i)) (o.time (gapRight i)) ⊆
          Set.Ioo (gridEndpoint n j m : ℝ) (gridEndpoint n j (m + 1) : ℝ) :=
  exists_two_grid_capture hd rfl

/-- The assignment data for an actual consecutive gap. -/
structure CapturedTubeGap {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} (o : OrderedTubeWitnesses f W p X)
    (i : Fin (X.card - 1)) where
  cell : TubeCell
  scale_lower : 8 * o.gapLength i ≤ cell.length
  scale_upper : cell.length < 16 * o.gapLength i
  capture : Set.Icc (o.time (gapLeft i)) (o.time (gapRight i)) ⊆
    Set.Ioo cell.left cell.right

/-- Each sufficiently long gap has an actual labelled cell assignment. -/
theorem exists_capturedTubeGap {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} (o : OrderedTubeWitnesses f W p X)
    (i : Fin (X.card - 1)) (hd : 2 ≤ o.gapLength i) :
    Nonempty (CapturedTubeGap o i) := by
  obtain ⟨n, hlo, hhi, j, hj, m, hcap⟩ := o.gap_capture i hd
  have hscale : (dyadicScale n : ℝ) = (2 : ℝ) ^ n := by simp [dyadicScale]
  rcases hj with rfl | rfl
  · exact ⟨⟨⟨n, 0, m⟩, by simpa only [TubeCell.length, hscale] using hlo,
      by simpa only [TubeCell.length, hscale] using hhi, hcap⟩⟩
  · exact ⟨⟨⟨n, 1, m⟩, by simpa only [TubeCell.length, hscale] using hlo,
      by simpa only [TubeCell.length, hscale] using hhi, hcap⟩⟩

/-- The chosen assignment is a function, so every gap is charged exactly once. -/
def chooseCapturedTubeGap {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} (o : OrderedTubeWitnesses f W p X)
    (i : Fin (X.card - 1)) (hd : 2 ≤ o.gapLength i) : CapturedTubeGap o i :=
  Classical.choice (exists_capturedTubeGap o i hd)

/-- The scale of a captured gap is bounded by the actual finite curve duration. -/
theorem CapturedTubeGap.length_lt_duration {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} {o : OrderedTubeWitnesses f W p X}
    {i : Fin (X.card - 1)} (g : CapturedTubeGap o i) : g.cell.length < 16 * N :=
  g.scale_upper.trans_le (mul_le_mul_of_nonneg_left (o.gap_le_duration i) (by norm_num))

/-- Captured cells contain actual support times and therefore meet `[0,N]`. -/
theorem CapturedTubeGap.support_overlap {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} {o : OrderedTubeWitnesses f W p X}
    {i : Fin (X.card - 1)} (g : CapturedTubeGap o i) :
    g.cell.left < N ∧ 0 < g.cell.right := by
  have horder := (o.gap_pos i)
  have ht : o.time (gapLeft i) ≤ o.time (gapRight i) := by
    dsimp [OrderedTubeWitnesses.gapLength] at horder
    linarith
  have hl := g.capture ⟨le_rfl, ht⟩
  have hr := g.capture ⟨ht, le_rfl⟩
  exact ⟨hl.1.trans_le (o.time_mem (gapLeft i)).2,
    (o.time_mem (gapRight i)).1.trans_lt hr.2⟩

/-- Large prime norms and the width constraint make every gap long enough to assign. -/
theorem OrderedTubeWitnesses.gap_large {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} (o : OrderedTubeWitnesses f W p X)
    (hq : (4 : ℝ) ≤ q p) (hW : 4 * W ≤ q p) (i : Fin (X.card - 1)) :
    2 ≤ o.gapLength i := by
  have hg := o.gap_lower i
  linarith

/-- Every assigned cell has length at least four times its prime norm. -/
theorem CapturedTubeGap.four_q_le_length {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} {o : OrderedTubeWitnesses f W p X}
    {i : Fin (X.card - 1)} (g : CapturedTubeGap o i) (hW : 4 * W ≤ q p) :
    4 * (q p : ℝ) ≤ g.cell.length := by
  have hg := o.gap_lower i
  have hs := g.scale_lower
  linarith

/-- The finite set of all prime-labelled consecutive gaps. -/
abbrev TubeGapIndex (F : Finset GaussianInt) (X : GaussianInt → Finset GaussianInt) :=
  Σ p : {p // p ∈ F}, Fin ((X p).card - 1)

/-- Its cardinality is exactly the repeated-incidence quantity in Proposition 8. -/
theorem card_tubeGapIndex (F : Finset GaussianInt) (X : GaussianInt → Finset GaussianInt) :
    Fintype.card (TubeGapIndex F X) = ∑ p ∈ F, ((X p).card - 1) := by
  classical
  simp only [TubeGapIndex, Fintype.card_sigma, Fintype.card_fin]
  exact Finset.sum_attach F (fun p => (X p).card - 1)

/-- Exact finite telescoping for consecutive indices. -/
theorem sum_consecutive_differences {m : ℕ} (t : Fin (m + 1) → ℝ) :
    ∑ i : Fin m, (t i.succ - t i.castSucc) = t (Fin.last m) - t 0 := by
  rw [Finset.sum_sub_distrib]
  have hleft := Fin.sum_univ_succ t
  have hright := Fin.sum_univ_castSucc t
  linarith

/-- The entire ordered gap family has total duration at most `N`. -/
theorem sum_ordered_gaps_le_duration {m : ℕ} (t : Fin m → ℝ) {N : ℝ}
    (hbound : ∀ i, 0 ≤ t i ∧ t i ≤ N) (hN : 0 ≤ N) :
    ∑ i : Fin (m - 1), (t (gapRight i) - t (gapLeft i)) ≤ N := by
  cases m with
  | zero => simpa using hN
  | succ m =>
    have hsum : (∑ i : Fin m, (t (gapRight i) - t (gapLeft i))) =
        t (Fin.last m) - t 0 := by
      simpa only [gapLeft_succ, gapRight_succ] using sum_consecutive_differences t
    change (∑ i : Fin m, (t (gapRight i) - t (gapLeft i))) ≤ N
    rw [hsum]
    have h := sub_le_sub (hbound (Fin.last m)).2 (hbound 0).1
    simpa only [sub_zero] using h

theorem OrderedTubeWitnesses.sum_gap_le_duration {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} (o : OrderedTubeWitnesses f W p X) :
    ∑ i : Fin (X.card - 1), o.gapLength i ≤ N :=
  sum_ordered_gaps_le_duration o.time o.time_mem (Nat.cast_nonneg N)

/-- Clipping an ordered list proves the packing bound for any subfamily of gaps. -/
theorem sum_captured_gaps_le {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (S : Finset (Fin m)) {a b : ℝ} (hab : a ≤ b)
    (hcapture : ∀ i ∈ S, a ≤ t i.castSucc ∧ t i.succ ≤ b) :
    ∑ i ∈ S, (t i.succ - t i.castSucc) ≤ b - a := by
  let c : Fin (m + 1) → ℝ := fun i => max a (min b (t i))
  have hmono : Monotone c := by
    intro i j hij
    exact max_le_max_left a (min_le_min_left b (ht hij))
  have hc (i : Fin m) (hi : i ∈ S) :
      c i.succ - c i.castSucc = t i.succ - t i.castSucc := by
    obtain ⟨hl, hr⟩ := hcapture i hi
    have htime : t i.castSucc ≤ t i.succ := ht (by simp [Fin.le_def])
    simp only [c, min_eq_right hr, max_eq_right (hl.trans htime),
      min_eq_right (htime.trans hr), max_eq_right hl]
  calc
    ∑ i ∈ S, (t i.succ - t i.castSucc) = ∑ i ∈ S, (c i.succ - c i.castSucc) := by
      exact Finset.sum_congr rfl (fun i hi => (hc i hi).symm)
    _ ≤ ∑ i : Fin m, (c i.succ - c i.castSucc) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun i _ _ => sub_nonneg.mpr (hmono (by simp [Fin.le_def])))
    _ = c (Fin.last m) - c 0 := sum_consecutive_differences c
    _ ≤ b - a := by
      have hlast : c (Fin.last m) ≤ b := max_le hab (min_le_left _ _)
      have hfirst : a ≤ c 0 := le_max_left _ _
      linarith

/-- At most sixteen disjoint ordered gaps can have the assignment scale of one cell. -/
theorem card_captured_gaps_le_sixteen {m : ℕ} (t : Fin m → ℝ) (ht : Monotone t)
    (S : Finset (Fin (m - 1))) {a b : ℝ} (hab : a < b)
    (hcapture : ∀ i ∈ S, a ≤ t (gapLeft i) ∧ t (gapRight i) ≤ b)
    (hscale : ∀ i ∈ S, b - a < 16 * (t (gapRight i) - t (gapLeft i))) : S.card ≤ 16 := by
  cases m with
  | zero =>
    have hS : S = ∅ := Finset.eq_empty_of_forall_notMem (fun i => Fin.elim0 i)
    simp [hS]
  | succ m =>
    have hsum : (∑ i ∈ S, (t (gapRight i) - t (gapLeft i))) ≤ b - a := by
      convert sum_captured_gaps_le t ht S hab.le hcapture using 1
      apply Finset.sum_congr rfl
      intro i _
      rw [gapLeft_succ, gapRight_succ]
    have heach : (S.card : ℝ) * (b - a) ≤
        16 * ∑ i ∈ S, (t (gapRight i) - t (gapLeft i)) := by
      calc
        (S.card : ℝ) * (b - a) = ∑ _i ∈ S, (b - a) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ S, 16 * (t (gapRight i) - t (gapLeft i)) :=
          Finset.sum_le_sum (fun i hi => (hscale i hi).le)
        _ = 16 * ∑ i ∈ S, (t (gapRight i) - t (gapLeft i)) := by rw [Finset.mul_sum]
    have hreal : (S.card : ℝ) ≤ 16 := by nlinarith
    exact_mod_cast hreal

/-- Actual consecutive lattice witnesses satisfy the per-prime, per-cell packing rule. -/
theorem OrderedTubeWitnesses.card_captured_le_sixteen {N : ℕ} {f : UnitMeshCurve N}
    {W : ℝ} {p : GaussianInt} {X : Finset GaussianInt}
    (o : OrderedTubeWitnesses f W p X) (S : Finset (Fin (X.card - 1)))
    {a b : ℝ} (hab : a < b)
    (hcapture : ∀ i ∈ S, a ≤ o.time (gapLeft i) ∧ o.time (gapRight i) ≤ b)
    (hscale : ∀ i ∈ S, b - a < 16 * o.gapLength i) : S.card ≤ 16 :=
  card_captured_gaps_le_sixteen o.time o.increasing.monotone S hab hcapture hscale

/-- The Gaussian quotient of a difference is nonzero for distinct lattice points. -/
theorem exists_square_lattice_difference {p z z' : GaussianInt}
    (hz : p ^ 2 ∣ z) (hz' : p ^ 2 ∣ z') (hne : z ≠ z') :
    ∃ w : GaussianInt, w ≠ 0 ∧ z - z' = p ^ 2 * w := by
  obtain ⟨w, hw⟩ := dvd_sub hz hz'
  refine ⟨w, ?_, hw⟩
  intro hw0
  apply hne
  exact sub_eq_zero.mp (by simpa [hw0] using hw)

/-- Exact modulus identity underlying the local angular restriction. -/
theorem square_lattice_difference_norm {p z z' w : GaussianInt}
    (hw : z - z' = p ^ 2 * w) :
    ‖(z : ℂ) - (z' : ℂ)‖ = (q p : ℝ) * ‖(w : ℂ)‖ := by
  rw [← map_sub, hw, map_mul, norm_mul, complex_norm_sq]

/-- The finite quotient search radius for a gap assigned to a cell. -/
theorem square_lattice_quotient_norm_le {N : ℕ} (f : UnitMeshCurve N)
    {W t u ell T : ℝ} {p z z' w : GaussianInt}
    (hT : 0 < T) (hq : T ≤ (q p : ℝ)) (hw : z - z' = p ^ 2 * w)
    (hzt : ‖(z : ℂ) - f t‖ ≤ W) (hzu : ‖(z' : ℂ) - f u‖ ≤ W)
    (hgap : |t - u| ≤ ell / 8) (hwidth : 2 * W ≤ ell / 8) :
    ‖(w : ℂ)‖ ≤ ell / T := by
  have hnorm := tube_witness_dist_le f hzt hzu
  rw [square_lattice_difference_norm hw] at hnorm
  apply (le_div_iff₀ hT).mpr
  have hn := norm_nonneg (w : ℂ)
  nlinarith

/-- A cell assignment for every actual prime-labelled gap. -/
abbrev TubeGapAssignment {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    (F : Finset GaussianInt) (X : GaussianInt → Finset GaussianInt)
    (o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)) :=
  (g : TubeGapIndex F X) → CapturedTubeGap (o g.1) g.2

/-- Actual square-lattice witnesses produce a finite assignment family. -/
def makeTubeGapAssignment {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    (F : Finset GaussianInt) (X : GaussianInt → Finset GaussianInt)
    (o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p))
    (hq : ∀ p ∈ F, (4 : ℝ) ≤ q p) (hW : ∀ p ∈ F, 4 * W ≤ q p) :
    TubeGapAssignment F X o := fun g =>
  chooseCapturedTubeGap (o g.1) g.2
    ((o g.1).gap_large (hq _ g.1.property) (hW _ g.1.property) g.2)

/-- Only cells that actually receive a gap are retained. -/
def activeTubeCells {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) : Finset TubeCell :=
  Finset.univ.image (fun g => (A g).cell)

/-- The consecutive gaps of a fixed prime assigned to a fixed cell. -/
def primeCellGaps {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (p : {p // p ∈ F}) (c : TubeCell) :
    Finset (Fin ((X p).card - 1)) := Finset.univ.filter (fun i => (A ⟨p, i⟩).cell = c)

/-- Per-cell incidence is a finite sum over its prime fibres. -/
def cellGapCount {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (c : TubeCell) : ℕ :=
  ∑ p : {p // p ∈ F}, (primeCellGaps A p c).card

theorem primeCellGaps_card_le_sixteen {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (p : {p // p ∈ F}) (c : TubeCell) :
    (primeCellGaps A p c).card ≤ 16 := by
  classical
  apply (o p).card_captured_le_sixteen (primeCellGaps A p c)
    (a := c.left) (b := c.right)
  · have h := c.right_sub_left
    linarith [c.length_pos]
  · intro i hi
    have heq : (A ⟨p, i⟩).cell = c := (Finset.mem_filter.mp hi).2
    have hpos := (o p).gap_pos i
    have ht : (o p).time (gapLeft i) ≤ (o p).time (gapRight i) := by
      dsimp [OrderedTubeWitnesses.gapLength] at hpos
      linarith
    have hl := (A ⟨p, i⟩).capture ⟨le_rfl, ht⟩
    have hr := (A ⟨p, i⟩).capture ⟨ht, le_rfl⟩
    rw [heq] at hl hr
    exact ⟨hl.1.le, hr.2.le⟩
  · intro i hi
    have heq : (A ⟨p, i⟩).cell = c := (Finset.mem_filter.mp hi).2
    have hs := (A ⟨p, i⟩).scale_upper
    rw [heq] at hs
    simpa only [c.right_sub_left] using hs

/-- Summing over the active cells counts each original consecutive gap exactly once. -/
theorem sum_cellGapCount {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) :
    ∑ c ∈ activeTubeCells A, cellGapCount A c = ∑ p ∈ F, ((X p).card - 1) := by
  classical
  unfold cellGapCount
  rw [Finset.sum_comm]
  have hprime (p : {p // p ∈ F}) :
      ∑ c ∈ activeTubeCells A, (primeCellGaps A p c).card = (X p).card - 1 := by
    have hmap : ∀ i ∈ (Finset.univ : Finset (Fin ((X p).card - 1))),
        (A ⟨p, i⟩).cell ∈ activeTubeCells A := by
      intro i _
      exact Finset.mem_image.mpr ⟨⟨p, i⟩, Finset.mem_univ _, rfl⟩
    simpa only [primeCellGaps, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_eq_sum_card_fiberwise hmap).symm
  simp_rw [hprime]
  exact Finset.sum_attach F (fun p => (X p).card - 1)

/-- The finite prime support that can contribute to one active cell. -/
def cellPrimeSupport {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (c : TubeCell) : Finset {p // p ∈ F} :=
  Finset.univ.filter (fun p => (primeCellGaps A p c).Nonempty)

/-- The local prime count is converted into an actual gap count with factor sixteen. -/
theorem cellGapCount_le_sixteen_mul_primeSupport {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (c : TubeCell) :
    cellGapCount A c ≤ 16 * (cellPrimeSupport A c).card := by
  classical
  have heq : cellGapCount A c = ∑ p ∈ cellPrimeSupport A c, (primeCellGaps A p c).card := by
    unfold cellGapCount cellPrimeSupport
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : (primeCellGaps A p c).Nonempty
    · simp only [ite_eq_left hp]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hp]
  rw [heq]
  calc
    _ ≤ ∑ _p ∈ cellPrimeSupport A c, 16 :=
      Finset.sum_le_sum (fun p _ => primeCellGaps_card_le_sixteen A p c)
    _ = 16 * (cellPrimeSupport A c).card := by simp [mul_comm]

/-- A unit complex rotation gives a contractive transverse coordinate. -/
theorem transverse_abs_le_norm (eta v : ℂ) (heta : ‖eta‖ = 1) :
    |(eta * v).im| ≤ ‖v‖ := by
  calc
    |(eta * v).im| ≤ ‖eta * v‖ := Complex.abs_im_le_norm _
    _ = ‖v‖ := by rw [norm_mul, heta, one_mul]

/-- The projected imaginary coordinate is constant along the endpoint chord. -/
theorem chord_transverse_eq (eta a b : ℂ) (r : ℝ)
    (hline : (eta * (b - a)).im = 0) :
    (eta * (complexChord a b r - a)).im = 0 := by
  have he : eta * (complexChord a b r - a) = (r : ℂ) * (eta * (b - a)) := by
    unfold complexChord
    ring
  rw [he]
  simp [Complex.mul_im, hline]

/-- The two witness points inherit the transverse deviation of their common cell. -/
theorem transverse_difference_le {eta a b z z' : ℂ} {r r' R : ℝ}
    (heta : ‖eta‖ = 1) (hline : (eta * (b - a)).im = 0)
    (hz : ‖z - complexChord a b r‖ ≤ R)
    (hz' : ‖z' - complexChord a b r'‖ ≤ R) :
    |(eta * (z - z')).im| ≤ 2 * R := by
  have hz0 := transverse_abs_le_norm eta (z - complexChord a b r) heta
  have hz1 := transverse_abs_le_norm eta (z' - complexChord a b r') heta
  have hl0 := chord_transverse_eq eta a b r hline
  have hl1 := chord_transverse_eq eta a b r' hline
  have he : (eta * (z - z')).im =
      (eta * (z - complexChord a b r)).im -
      (eta * (z' - complexChord a b r')).im := by
    have hc : (eta * (z - z')).im =
        (eta * (z - complexChord a b r)).im -
        (eta * (z' - complexChord a b r')).im +
        (eta * (complexChord a b r - a)).im -
        (eta * (complexChord a b r' - a)).im := by
      simp only [mul_sub, Complex.sub_im]
      ring
    rw [hl0, hl1] at hc
    linarith
  rw [he]
  exact (abs_sub _ _).trans (by linarith)

/-- Every endpoint chord admits a unit rotation making its transverse coordinate zero. -/
theorem exists_chord_rotation (a b : ℂ) :
    ∃ eta : ℂ, ‖eta‖ = 1 ∧ (eta * (b - a)).im = 0 := by
  by_cases hd : b - a = 0
  · exact ⟨1, by simp, by simp [hd]⟩
  · let eta : ℂ := starRingEnd ℂ (b - a) / (‖b - a‖ : ℂ)
    have hn : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr hd
    refine ⟨eta, ?_, ?_⟩
    · change ‖starRingEnd ℂ (b - a) / (‖b - a‖ : ℂ)‖ = 1
      rw [norm_div, Complex.norm_conj]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hn]
    · have he : eta * (b - a) = (‖b - a‖ : ℂ) := by
        dsimp [eta]
        rw [div_mul_eq_mul_div, Complex.conj_mul']
        simp [hn, pow_two]
      rw [he]
      simp

/-- Actual tube witnesses in one grid cell satisfy the local line restriction. -/
theorem tube_transverse_difference_bound {N : ℕ} (f : UnitMeshCurve N)
    (n : ℕ) (j m : ℤ) {W t u : ℝ} {z z' eta : ℂ}
    (ht : t ∈ gridCell n j m) (hu : u ∈ gridCell n j m)
    (hz : ‖z - f t‖ ≤ W) (hz' : ‖z' - f u‖ ≤ W)
    (heta : ‖eta‖ = 1)
    (hline : (eta * (f (gridEndpoint n j (m + 1) : ℝ) -
      f (gridEndpoint n j m : ℝ))).im = 0) :
    |(eta * (z - z')).im| ≤ 2 * (gridMaxDeviation f.integerSamples n j m + W) := by
  have htdev := f.grid_deviation_le n j m t ht
  have hudev := f.grid_deviation_le n j m u hu
  let a := f (gridEndpoint n j m : ℝ)
  let b := f (gridEndpoint n j (m + 1) : ℝ)
  let rt := (t - (gridEndpoint n j m : ℝ)) / (2 : ℝ) ^ n
  let ru := (u - (gridEndpoint n j m : ℝ)) / (2 : ℝ) ^ n
  apply transverse_difference_le (r := rt) (r' := ru) heta hline
  · have htri : ‖z - complexChord a b rt‖ ≤ ‖z - f t‖ + ‖f t - complexChord a b rt‖ := by
      simpa only [dist_eq_norm] using dist_triangle z (f t) (complexChord a b rt)
    exact htri.trans (by linarith)
  · have htri : ‖z' - complexChord a b ru‖ ≤ ‖z' - f u‖ + ‖f u - complexChord a b ru‖ := by
      simpa only [dist_eq_norm] using dist_triangle z' (f u) (complexChord a b ru)
    exact htri.trans (by linarith)

end
end FreshGaussian
