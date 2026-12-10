import FreshGaussian.LatticeRegionsCells

/-!
# Rotated rectangles and exact lattice main terms

The angular sieve can use a thin rotated rectangle containing its sector.
This avoids polar integration while retaining an exact area term for the
signed Selberg weights.
-/

open Set MeasureTheory
open scoped BigOperators

namespace FreshGaussian

/-- A rectangle, expressed in orthonormal coordinates. -/
def rotatedRectangle (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) : Set ℂ :=
  e ⁻¹' complexRectangle a b

theorem measurableSet_rotatedRectangle (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) :
    MeasurableSet (rotatedRectangle e a b) :=
  (measurableSet_complexRectangle a b).preimage e.continuous.measurable

theorem volume_rotatedRectangle (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) :
    volume (rotatedRectangle e a b) =
      ENNReal.ofReal (b.re - a.re) * ENNReal.ofReal (b.im - a.im) := by
  rw [rotatedRectangle, e.measurePreserving.measure_preimage
    (measurableSet_complexRectangle a b).nullMeasurableSet, volume_complexRectangle]

private theorem re_sub_le_of_norm_sub_le {z w : ℂ} {r : ℝ}
    (h : ‖z - w‖ ≤ r) : |z.re - w.re| ≤ r := by
  simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (z - w)).trans h

private theorem im_sub_le_of_norm_sub_le {z w : ℂ} {r : ℝ}
    (h : ‖z - w‖ ≤ r) : |z.im - w.im| ≤ r := by
  simpa only [Complex.sub_im] using (Complex.abs_im_le_norm (z - w)).trans h

/-- Every occupied cell is contained in the rectangle expanded by one in
both orthonormal coordinates. -/
theorem gaussianCell_subset_expanded_rotatedRectangle
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) {z : GaussianInt}
    (hz : (z : ℂ) ∈ rotatedRectangle e a b) :
    gaussianCell z ⊆ rotatedRectangle e (a - (1 + Complex.I)) (b + (1 + Complex.I)) := by
  intro w hw
  have hdist : ‖e w - e (z : ℂ)‖ ≤ 1 := by
    simpa only [← map_sub, e.norm_map] using norm_sub_le_one_of_mem_gaussianCell hw
  have hr := (abs_le.mp (re_sub_le_of_norm_sub_le hdist))
  have hi := (abs_le.mp (im_sub_le_of_norm_sub_le hdist))
  change a.re ≤ (e (z : ℂ)).re ∧ (e (z : ℂ)).re < b.re ∧
    a.im ≤ (e (z : ℂ)).im ∧ (e (z : ℂ)).im < b.im at hz
  change (a - (1 + Complex.I)).re ≤ (e w).re ∧
    (e w).re < (b + (1 + Complex.I)).re ∧
    (a - (1 + Complex.I)).im ≤ (e w).im ∧
    (e w).im < (b + (1 + Complex.I)).im
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, add_zero, zero_add]
  constructor
  · linarith [hz.1]
  constructor
  · linarith [hz.2.1]
  constructor <;> linarith [hz.2.2.1, hz.2.2.2]

/-- Conversely, a point in the contracted rectangle belongs to a cell whose
center belongs to the original half-open rectangle. -/
theorem gaussianRound_mem_rotatedRectangle_of_mem_contracted
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) {w : ℂ}
    (hw : w ∈ rotatedRectangle e (a + (1 + Complex.I)) (b - (1 + Complex.I))) :
    ((gaussianRound w : GaussianInt) : ℂ) ∈ rotatedRectangle e a b := by
  have hdist : ‖e w - e ((gaussianRound w : GaussianInt) : ℂ)‖ ≤ 1 := by
    simpa only [← map_sub, e.norm_map] using
      norm_sub_le_one_of_mem_gaussianCell (mem_gaussianCell_round w)
  have hr := (abs_le.mp (re_sub_le_of_norm_sub_le hdist))
  have hi := (abs_le.mp (im_sub_le_of_norm_sub_le hdist))
  change (a + (1 + Complex.I)).re ≤ (e w).re ∧
    (e w).re < (b - (1 + Complex.I)).re ∧
    (a + (1 + Complex.I)).im ≤ (e w).im ∧
    (e w).im < (b - (1 + Complex.I)).im at hw
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, add_zero, zero_add] at hw
  change a.re ≤ _ ∧ _ < b.re ∧ a.im ≤ _ ∧ _ < b.im
  constructor
  · linarith [hw.1]
  constructor
  · linarith [hw.2.1]
  constructor <;> linarith [hw.2.2.1, hw.2.2.2]

/-- Area packing, with leading coefficient exactly one. -/
theorem card_le_expanded_rectangle_area
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) (S : Finset GaussianInt)
    (ha : a.re ≤ b.re) (hb : a.im ≤ b.im)
    (hS : ∀ z ∈ S, (z : ℂ) ∈ rotatedRectangle e a b) :
    (S.card : ℝ) ≤ (b.re - a.re + 2) * (b.im - a.im + 2) := by
  have hsubset : (⋃ z ∈ S, gaussianCell z) ⊆
      rotatedRectangle e (a - (1 + Complex.I)) (b + (1 + Complex.I)) := by
    intro w hw
    obtain ⟨z, hz, hw⟩ := mem_iUnion₂.mp hw
    exact gaussianCell_subset_expanded_rotatedRectangle e a b (hS z hz) hw
  have hvol := measure_mono (μ := volume) hsubset
  rw [volume_biUnion_gaussianCell, volume_rotatedRectangle] at hvol
  have hwidth : (b + (1 + Complex.I)).re - (a - (1 + Complex.I)).re =
      b.re - a.re + 2 := by simp; ring
  have hheight : (b + (1 + Complex.I)).im - (a - (1 + Complex.I)).im =
      b.im - a.im + 2 := by simp; ring
  rw [hwidth, hheight, ← ENNReal.ofReal_mul (by linarith)] at hvol
  have hnonneg : 0 ≤ (b.re - a.re + 2) * (b.im - a.im + 2) := by positivity
  have hvol' : ENNReal.ofReal (S.card : ℝ) ≤
      ENNReal.ofReal ((b.re - a.re + 2) * (b.im - a.im + 2)) := by simpa using hvol
  exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hvol' 

/-- The contracted rectangle is covered by cells centered at all the lattice
points of the original rectangle. -/
theorem contracted_rectangle_area_le_card
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) (S : Finset GaussianInt)
    (ha : 2 ≤ b.re - a.re) (_hb : 2 ≤ b.im - a.im)
    (hS : ∀ z : GaussianInt, (z : ℂ) ∈ rotatedRectangle e a b → z ∈ S) :
    (b.re - a.re - 2) * (b.im - a.im - 2) ≤ (S.card : ℝ) := by
  have hsubset : rotatedRectangle e (a + (1 + Complex.I)) (b - (1 + Complex.I)) ⊆
      (⋃ z ∈ S, gaussianCell z) := by
    intro w hw
    exact mem_iUnion₂.mpr ⟨gaussianRound w,
      hS _ (gaussianRound_mem_rotatedRectangle_of_mem_contracted e a b hw),
      mem_gaussianCell_round w⟩
  have hvol := measure_mono (μ := volume) hsubset
  rw [volume_biUnion_gaussianCell, volume_rotatedRectangle] at hvol
  have hwidth : (b - (1 + Complex.I)).re - (a + (1 + Complex.I)).re =
      b.re - a.re - 2 := by simp; ring
  have hheight : (b - (1 + Complex.I)).im - (a + (1 + Complex.I)).im =
      b.im - a.im - 2 := by simp; ring
  rw [hwidth, hheight, ← ENNReal.ofReal_mul (by linarith)] at hvol
  have hvol' : ENNReal.ofReal ((b.re - a.re - 2) * (b.im - a.im - 2)) ≤
      ENNReal.ofReal (S.card : ℝ) := by simpa using hvol
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol'

/-- Uniform discrepancy for every rotated rectangle in the unit Gaussian
lattice. Both boundary conventions are explicit in `complexRectangle`. -/
theorem abs_card_sub_rectangle_area_le
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) (S : Finset GaussianInt)
    (ha : a.re ≤ b.re) (hb : a.im ≤ b.im)
    (hS : ∀ z : GaussianInt, z ∈ S ↔ (z : ℂ) ∈ rotatedRectangle e a b) :
    |(S.card : ℝ) - (b.re - a.re) * (b.im - a.im)| ≤
      2 * ((b.re - a.re) + (b.im - a.im)) + 4 := by
  have hu := card_le_expanded_rectangle_area e a b S ha hb (fun z hz => (hS z).mp hz)
  have hcard : (0 : ℝ) ≤ S.card := by positivity
  rw [abs_le]
  constructor
  · by_cases hr : 2 ≤ b.re - a.re
    · by_cases hi : 2 ≤ b.im - a.im
      · have hl := contracted_rectangle_area_le_card e a b S hr hi
          (fun z hz => (hS z).mpr hz)
        nlinarith only [hl]
      · have hh : 0 ≤ b.im - a.im := sub_nonneg.mpr hb
        have hw : 0 ≤ b.re - a.re := sub_nonneg.mpr ha
        have : (b.re - a.re) * (b.im - a.im) ≤ 2 * (b.re - a.re) := by
          nlinarith only [hi, hw]
        linarith only [hcard, this, hh]
    · have hh : 0 ≤ b.im - a.im := sub_nonneg.mpr hb
      have hw : 0 ≤ b.re - a.re := sub_nonneg.mpr ha
      have : (b.re - a.re) * (b.im - a.im) ≤ 2 * (b.im - a.im) := by
        nlinarith only [hr, hh]
      linarith only [hcard, this, hw]
  · nlinarith only [hu]

/-- Bounded disks contain finitely many Gaussian integers, by the two
coordinate bounds. -/
theorem finite_gaussian_norm_le (R : ℝ) :
    {z : GaussianInt | ‖(z : ℂ)‖ ≤ R}.Finite := by
  let M : ℤ := ⌈R⌉
  have hR : R ≤ (M : ℝ) := Int.le_ceil R
  have hfinite : (Icc (-M) M ×ˢ Icc (-M) M : Set (ℤ × ℤ)).Finite :=
    (finite_Icc _ _).prod (finite_Icc _ _)
  apply (hfinite.image (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt))).subset
  intro z hz
  have hr : |(z.re : ℝ)| ≤ (M : ℝ) := by
    simpa only [GaussianInt.toComplex_def₂] using (Complex.abs_re_le_norm (z : ℂ)).trans (hz.trans hR)
  have hi : |(z.im : ℝ)| ≤ (M : ℝ) := by
    simpa only [GaussianInt.toComplex_def₂] using (Complex.abs_im_le_norm (z : ℂ)).trans (hz.trans hR)
  have hr' : -M ≤ z.re ∧ z.re ≤ M := by exact_mod_cast abs_le.mp hr
  have hi' : -M ≤ z.im ∧ z.im ≤ M := by exact_mod_cast abs_le.mp hi
  exact ⟨(z.re, z.im), ⟨hr', hi'⟩, rfl⟩

/-- A rotated rectangle contains finitely many Gaussian integers. -/
theorem finite_gaussian_rotatedRectangle (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) :
    {z : GaussianInt | (z : ℂ) ∈ rotatedRectangle e a b}.Finite := by
  apply (finite_gaussian_norm_le (|a.re| + |b.re| + |a.im| + |b.im|)).subset
  intro z hz
  change a.re ≤ (e (z : ℂ)).re ∧ (e (z : ℂ)).re < b.re ∧
    a.im ≤ (e (z : ℂ)).im ∧ (e (z : ℂ)).im < b.im at hz
  have hr : |(e (z : ℂ)).re| ≤ |a.re| + |b.re| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le a.re, abs_nonneg b.re]
    · linarith [le_abs_self b.re, abs_nonneg a.re]
  have hi : |(e (z : ℂ)).im| ≤ |a.im| + |b.im| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le a.im, abs_nonneg b.im]
    · linarith [le_abs_self b.im, abs_nonneg a.im]
  have hn := Complex.norm_le_abs_re_add_abs_im (e (z : ℂ))
  rw [e.norm_map] at hn
  change ‖(z : ℂ)‖ ≤ _
  linarith

/-- The actual finite set of Gaussian lattice points in a rotated rectangle. -/
noncomputable def rectanglePoints (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) : Finset GaussianInt :=
  (finite_gaussian_rotatedRectangle e a b).toFinset

@[simp] theorem mem_rectanglePoints (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) (z : GaussianInt) :
    z ∈ rectanglePoints e a b ↔ (z : ℂ) ∈ rotatedRectangle e a b :=
  Set.Finite.mem_toFinset _

/-- An unconditional count of the actual finite point set. -/
theorem abs_card_rectanglePoints_sub_area_le
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ)
    (ha : a.re ≤ b.re) (hb : a.im ≤ b.im) :
    |((rectanglePoints e a b).card : ℝ) - (b.re - a.re) * (b.im - a.im)| ≤
      2 * ((b.re - a.re) + (b.im - a.im)) + 4 :=
  abs_card_sub_rectangle_area_le e a b (rectanglePoints e a b) ha hb
    (mem_rectanglePoints e a b)

end FreshGaussian
