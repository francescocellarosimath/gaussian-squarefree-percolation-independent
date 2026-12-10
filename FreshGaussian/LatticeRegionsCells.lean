import FreshGaussian.Arithmetic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Elementary planar regions for the angular sieve

The half-open unit cells below give exact finite area identities. They are
centered at Gaussian integers; their boundaries are assigned by floor, so no
null-set or boundary convention is hidden in the finite count.
-/

open Set MeasureTheory
open scoped BigOperators

namespace FreshGaussian

/-- A half-open axis-parallel rectangle in the complex plane. -/
def complexRectangle (a b : ℂ) : Set ℂ :=
  {z | a.re ≤ z.re ∧ z.re < b.re ∧ a.im ≤ z.im ∧ z.im < b.im}

theorem measurableSet_complexRectangle (a b : ℂ) :
    MeasurableSet (complexRectangle a b) := by
  have h₁ : MeasurableSet {z : ℂ | a.re ≤ z.re} :=
    measurableSet_le measurable_const Complex.continuous_re.measurable
  have h₂ : MeasurableSet {z : ℂ | z.re < b.re} :=
    measurableSet_lt Complex.continuous_re.measurable measurable_const
  have h₃ : MeasurableSet {z : ℂ | a.im ≤ z.im} :=
    measurableSet_le measurable_const Complex.continuous_im.measurable
  have h₄ : MeasurableSet {z : ℂ | z.im < b.im} :=
    measurableSet_lt Complex.continuous_im.measurable measurable_const
  simpa only [complexRectangle, ofPred_and, inter_assoc] using h₁.inter (h₂.inter (h₃.inter h₄))

theorem volume_complexRectangle (a b : ℂ) :
    volume (complexRectangle a b) =
      ENNReal.ofReal (b.re - a.re) * ENNReal.ofReal (b.im - a.im) := by
  have hset : complexRectangle a b = Complex.measurableEquivRealProd ⁻¹'
      (Ico a.re b.re ×ˢ Ico a.im b.im) := by
    ext z
    simp only [complexRectangle, mem_ofPred_eq, mem_preimage,
      mem_prod, mem_Ico, Complex.measurableEquivRealProd_apply]
    tauto
  rw [hset, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
    Real.volume_Ico]

/-- The centered half-open unit cell based at a Gaussian integer. -/
noncomputable def gaussianCell (z : GaussianInt) : Set ℂ :=
  complexRectangle ((z : ℂ) - (1 + Complex.I) / 2)
    ((z : ℂ) + (1 + Complex.I) / 2)

theorem mem_gaussianCell_iff (z : GaussianInt) (w : ℂ) :
    w ∈ gaussianCell z ↔
      (z.re : ℝ) - 1 / 2 ≤ w.re ∧ w.re < (z.re : ℝ) + 1 / 2 ∧
      (z.im : ℝ) - 1 / 2 ≤ w.im ∧ w.im < (z.im : ℝ) + 1 / 2 := by
  simp [gaussianCell, complexRectangle]

@[measurability] theorem measurableSet_gaussianCell (z : GaussianInt) :
    MeasurableSet (gaussianCell z) := measurableSet_complexRectangle _ _

@[simp] theorem volume_gaussianCell (z : GaussianInt) : volume (gaussianCell z) = 1 := by
  rw [gaussianCell, volume_complexRectangle]
  norm_num

/-- Rounding to the nearest Gaussian integer, ties going upward. -/
noncomputable def gaussianRound (w : ℂ) : GaussianInt :=
  ⟨⌊w.re + 1 / 2⌋, ⌊w.im + 1 / 2⌋⟩

theorem mem_gaussianCell_round (w : ℂ) : w ∈ gaussianCell (gaussianRound w) := by
  rw [mem_gaussianCell_iff]
  have hr₁ := Int.floor_le (w.re + 1 / 2)
  have hr₂ := Int.lt_floor_add_one (w.re + 1 / 2)
  have hi₁ := Int.floor_le (w.im + 1 / 2)
  have hi₂ := Int.lt_floor_add_one (w.im + 1 / 2)
  change (⌊w.re + 1 / 2⌋ : ℝ) - 1 / 2 ≤ w.re ∧
    w.re < (⌊w.re + 1 / 2⌋ : ℝ) + 1 / 2 ∧
    (⌊w.im + 1 / 2⌋ : ℝ) - 1 / 2 ≤ w.im ∧
    w.im < (⌊w.im + 1 / 2⌋ : ℝ) + 1 / 2
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem gaussianRound_eq_of_mem_cell {z : GaussianInt} {w : ℂ}
    (hw : w ∈ gaussianCell z) : gaussianRound w = z := by
  rw [mem_gaussianCell_iff] at hw
  apply Zsqrtd.ext
  · exact Int.floor_eq_iff.mpr ⟨by linarith [hw.1], by linarith [hw.2.1]⟩
  · exact Int.floor_eq_iff.mpr ⟨by linarith [hw.2.2.1], by linarith [hw.2.2.2]⟩

theorem gaussianCell_pairwiseDisjoint : Pairwise (fun z v => Disjoint (gaussianCell z) (gaussianCell v)) := by
  intro z v hne
  apply Set.disjoint_left.mpr
  intro w hwz hwv
  exact hne ((gaussianRound_eq_of_mem_cell hwz).symm.trans
    (gaussianRound_eq_of_mem_cell hwv))

/-- The exact area of any finite collection of Gaussian unit cells. -/
theorem volume_biUnion_gaussianCell (S : Finset GaussianInt) :
    volume (⋃ z ∈ S, gaussianCell z) = S.card := by
  rw [measure_biUnion_finset (fun z _ v _ hne => gaussianCell_pairwiseDisjoint hne)
    (fun z _ => measurableSet_gaussianCell z)]
  simp

/-- A centered unit square lies within Euclidean distance one of its center. -/
theorem norm_sub_le_one_of_mem_gaussianCell {z : GaussianInt} {w : ℂ}
    (hw : w ∈ gaussianCell z) : ‖w - (z : ℂ)‖ ≤ 1 := by
  rw [mem_gaussianCell_iff] at hw
  have hr : |w.re - (z.re : ℝ)| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith [hw.1, hw.2.1]
  have hi : |w.im - (z.im : ℝ)| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith [hw.2.2.1, hw.2.2.2]
  have hrsq := sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mpr hr
  have hisq := sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mpr hi
  have hnorm : ‖w - (z : ℂ)‖ ^ 2 =
      (w.re - (z.re : ℝ)) ^ 2 + (w.im - (z.im : ℝ)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, pow_two]
  rw [sq_abs] at hrsq hisq
  nlinarith [norm_nonneg (w - (z : ℂ))]

end FreshGaussian
