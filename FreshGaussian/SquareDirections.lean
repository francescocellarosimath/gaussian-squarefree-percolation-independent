import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-!
# Two rectangular directions for a quadratic near-line condition

A unit square root rotates the condition on `p² w` into a bound on the product
of the two Cartesian coordinates of `β p`.  On a dyadic annulus one coordinate
is large, so the other lies in a thin strip.  No arguments or trigonometric arcs
are used.
-/

namespace FreshGaussian

noncomputable section

/-- Every unit complex number has a unit complex square root. -/
theorem exists_unit_square_root (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ β : ℂ, ‖β‖ = 1 ∧ β ^ 2 = u := by
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq u (by norm_num : 0 < (2 : ℕ))
  refine ⟨β, ?_, hβ⟩
  have h := congrArg norm hβ
  rw [norm_pow, hu] at h
  nlinarith [norm_nonneg β]

/-- The square root chooses the two perpendicular directions associated to
multiplication by a nonzero displacement `w` and a unit line normal `a`. -/
theorem exists_square_direction (a w : ℂ) (ha : ‖a‖ = 1) (hw : w ≠ 0) :
    ∃ β : ℂ, ‖β‖ = 1 ∧ β ^ 2 = a * w / (‖w‖ : ℂ) := by
  apply exists_unit_square_root
  rw [norm_div, norm_mul, ha, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg w), div_self (norm_ne_zero_iff.mpr hw)]

/-- The quadratic imaginary part becomes twice the coordinate product. -/
theorem square_direction_imaginary (a w β p : ℂ) (hw : w ≠ 0)
    (hβ : β ^ 2 = a * w / (‖w‖ : ℂ)) :
    (a * p ^ 2 * w).im = 2 * ‖w‖ * ((β * p).re * (β * p).im) := by
  have hwn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
  have he : (β * p) ^ 2 * (‖w‖ : ℂ) = a * p ^ 2 * w := by
    rw [mul_pow, hβ]
    field_simp
  rw [← he]
  simp only [pow_two, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero]
  ring

/-- The actual near-line condition bounds the Cartesian coordinate product. -/
theorem square_direction_product_bound (a w β p : ℂ) (B : ℝ) (hw : w ≠ 0)
    (hβ : β ^ 2 = a * w / (‖w‖ : ℂ))
    (hline : |(a * p ^ 2 * w).im| ≤ B) :
    |(β * p).re| * |(β * p).im| ≤ B / (2 * ‖w‖) := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [square_direction_imaginary a w β p hw hβ, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hn.le, abs_mul] at hline
  apply (le_div_iff₀ (by positivity : 0 < 2 * ‖w‖)).mpr
  nlinarith

/-- Elementary annular product estimate.  The weaker factor `1` in the strip
width avoids square-root constants and suffices for the counting argument. -/
theorem coordinate_product_two_strips (x y T D : ℝ) (hT : 0 < T)
    (hnorm : T ≤ x ^ 2 + y ^ 2) (hprod : |x| * |y| ≤ D / 2) :
    |x| ≤ D / Real.sqrt T ∨ |y| ≤ D / Real.sqrt T := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
  have hx : 0 ≤ |x| := abs_nonneg x
  have hy : 0 ≤ |y| := abs_nonneg y
  have hbig : Real.sqrt T / 2 ≤ |x| ∨ Real.sqrt T / 2 ≤ |y| := by
    by_contra hh
    push Not at hh
    have hxs : x ^ 2 < T / 4 := by nlinarith [sq_abs x]
    have hys : y ^ 2 < T / 4 := by nlinarith [sq_abs y]
    linarith
  rcases hbig with hbig | hbig
  · right
    apply (le_div_iff₀ hs).mpr
    have hm := mul_le_mul_of_nonneg_right hbig hy
    nlinarith
  · left
    apply (le_div_iff₀ hs).mpr
    have hm := mul_le_mul_of_nonneg_right hbig hx
    nlinarith

/-- A point satisfying a quadratic near-line condition on a dyadic annulus
lies in one of two perpendicular thin strips after one fixed unit rotation. -/
theorem square_direction_two_strips (a w β p : ℂ) (T B : ℝ)
    (hw : w ≠ 0) (hβunit : ‖β‖ = 1)
    (hβ : β ^ 2 = a * w / (‖w‖ : ℂ)) (hT : 0 < T)
    (hlo : T ≤ ‖p‖ ^ 2) (hline : |(a * p ^ 2 * w).im| ≤ B) :
    |(β * p).re| ≤ B / (‖w‖ * Real.sqrt T) ∨
      |(β * p).im| ≤ B / (‖w‖ * Real.sqrt T) := by
  have hnorm : ‖β * p‖ = ‖p‖ := by rw [norm_mul, hβunit, one_mul]
  have hxy : T ≤ (β * p).re ^ 2 + (β * p).im ^ 2 := by
    rw [← hnorm, Complex.sq_norm, Complex.normSq_apply] at hlo
    nlinarith
  have hprod := square_direction_product_bound a w β p B hw hβ hline
  have hprod' : |(β * p).re| * |(β * p).im| ≤ (B / ‖w‖) / 2 := by
    simpa only [div_mul_eq_div_div, div_right_comm] using hprod
  have h := coordinate_product_two_strips (β * p).re (β * p).im T (B / ‖w‖)
    hT hxy hprod'
  simpa only [div_div] using h

/-- Closed rotated rectangles for the two thin-strip alternatives. -/
def squareDirectionRectangle (β : ℂ) (R S : ℝ) : Set ℂ :=
  {p | |(β * p).re| ≤ R ∧ |(β * p).im| ≤ S}

/-- The full annular conclusion: one coordinate is thin and the other stays
inside the outer disk's bounding square. -/
theorem square_direction_two_rectangles (a w β p : ℂ) (T B : ℝ)
    (hw : w ≠ 0) (hβunit : ‖β‖ = 1)
    (hβ : β ^ 2 = a * w / (‖w‖ : ℂ)) (hT : 0 < T)
    (hlo : T ≤ ‖p‖ ^ 2) (hhi : ‖p‖ ^ 2 < 2 * T)
    (hline : |(a * p ^ 2 * w).im| ≤ B) :
    p ∈ squareDirectionRectangle β (B / (‖w‖ * Real.sqrt T)) (Real.sqrt (2 * T)) ∪
      squareDirectionRectangle β (Real.sqrt (2 * T)) (B / (‖w‖ * Real.sqrt T)) := by
  have hnorm : ‖β * p‖ = ‖p‖ := by rw [norm_mul, hβunit, one_mul]
  have hout : ‖β * p‖ ≤ Real.sqrt (2 * T) := by
    rw [hnorm]
    have hs : Real.sqrt (2 * T) ^ 2 = 2 * T := Real.sq_sqrt (by positivity)
    have hs0 := Real.sqrt_nonneg (2 * T)
    nlinarith [norm_nonneg p]
  have hre := (Complex.abs_re_le_norm (β * p)).trans hout
  have him := (Complex.abs_im_le_norm (β * p)).trans hout
  rcases square_direction_two_strips a w β p T B hw hβunit hβ hT hlo hline with h | h
  · exact Or.inl ⟨h, him⟩
  · exact Or.inr ⟨hre, h⟩

/-- One fixed rotation works simultaneously for every point of every positive
dyadic annulus associated to the same line normal and displacement. -/
theorem exists_square_direction_two_rectangles (a w : ℂ) (ha : ‖a‖ = 1) (hw : w ≠ 0) :
    ∃ β : ℂ, ‖β‖ = 1 ∧ β ^ 2 = a * w / (‖w‖ : ℂ) ∧
      ∀ (p : ℂ) (T B : ℝ), 0 < T → T ≤ ‖p‖ ^ 2 → ‖p‖ ^ 2 < 2 * T →
        |(a * p ^ 2 * w).im| ≤ B →
        p ∈ squareDirectionRectangle β (B / (‖w‖ * Real.sqrt T)) (Real.sqrt (2 * T)) ∪
          squareDirectionRectangle β (Real.sqrt (2 * T)) (B / (‖w‖ * Real.sqrt T)) := by
  obtain ⟨β, hβunit, hβ⟩ := exists_square_direction a w ha hw
  exact ⟨β, hβunit, hβ, fun p T B hT hlo hhi hline =>
    square_direction_two_rectangles a w β p T B hw hβunit hβ hT hlo hhi hline⟩

end
end FreshGaussian
