import FreshGaussian.LatticeRegionsMultiples

/-! # Thin rectangular containers for angular and tube counts -/

open Set

namespace FreshGaussian

attribute [local instance] Classical.propDecidable

/-- A finite rotated rectangle containing the closed strip cut out of the
disk of radius `R`. The added unit margin gives strict half-open membership
also for points on the boundary. -/
noncomputable def stripRectanglePoints (e : ℂ ≃ₗᵢ[ℝ] ℂ) (R h : ℝ) : Finset GaussianInt :=
  rectanglePoints e ⟨-R - 1, -h - 1⟩ ⟨R + 1, h + 1⟩

/-- Every Gaussian point in the disk and transverse strip lies in the
specified finite rectangular container. -/
theorem mem_stripRectanglePoints_of_norm_le
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (R h : ℝ) (z : GaussianInt)
    (hnorm : ‖(z : ℂ)‖ ≤ R) (hstrip : |(e (z : ℂ)).im| ≤ h) :
    z ∈ stripRectanglePoints e R h := by
  have hr : |(e (z : ℂ)).re| ≤ R := by
    exact (Complex.abs_re_le_norm _).trans (by simpa only [e.norm_map] using hnorm)
  rw [abs_le] at hr hstrip
  rw [stripRectanglePoints, mem_rectanglePoints]
  change -R - 1 ≤ (e (z : ℂ)).re ∧ (e (z : ℂ)).re < R + 1 ∧
    -h - 1 ≤ (e (z : ℂ)).im ∧ (e (z : ℂ)).im < h + 1
  constructor
  · linarith [hr.1]
  constructor
  · linarith [hr.2]
  constructor <;> linarith [hstrip.1, hstrip.2]

/-- Norm-squared bounds give the usual square-root radius without any
assumption about prime factorization. -/
theorem complex_norm_le_sqrt_of_q_le {z : GaussianInt} {X : ℝ}
    (hX : 0 ≤ X) (hz : (q z : ℝ) ≤ X) : ‖(z : ℂ)‖ ≤ Real.sqrt X := by
  have hs := Real.sq_sqrt hX
  have hn : ‖(z : ℂ)‖ ^ 2 ≤ X := by
    simpa only [q_cast, Complex.normSq_eq_norm_sq] using hz
  nlinarith [norm_nonneg (z : ℂ), Real.sqrt_nonneg X]

/-- The exact main term and uniform divisor error for the strip container.
This is the geometric input to the finite angular Selberg sieve. -/
theorem abs_card_filter_dvd_stripRectanglePoints_sub_area_div_q_le
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (R h : ℝ) (d : GaussianInt) (hd : d ≠ 0)
    (hR : 0 ≤ R) (hh : 0 ≤ h) :
    |(((stripRectanglePoints e R h).filter (fun z => d ∣ z)).card : ℝ) -
      4 * (R + 1) * (h + 1) / (q d : ℝ)| ≤ 4 * (R + h) + 12 := by
  have hcount := abs_card_filter_dvd_rectanglePoints_sub_area_div_q_le e
    ⟨-R - 1, -h - 1⟩ ⟨R + 1, h + 1⟩ d hd (by dsimp; linarith) (by dsimp; linarith)
  change |(((stripRectanglePoints e R h).filter (fun z => d ∣ z)).card : ℝ) -
    ((R + 1) - (-R - 1)) * ((h + 1) - (-h - 1)) / (q d : ℝ)| ≤
    2 * (((R + 1) - (-R - 1)) + ((h + 1) - (-h - 1))) + 4 at hcount
  have harea : ((R + 1) - (-R - 1)) * ((h + 1) - (-h - 1)) =
      4 * (R + 1) * (h + 1) := by ring
  have herr : 2 * (((R + 1) - (-R - 1)) + ((h + 1) - (-h - 1))) + 4 =
      4 * (R + h) + 12 := by ring
  simpa only [harea, herr] using hcount

/-- The unit enlargement costs only a perimeter-sized area. -/
theorem strip_rectangle_area_le (R h : ℝ) (hhR : h ≤ R) :
    4 * (R + 1) * (h + 1) ≤ 4 * h * R + 8 * R + 4 := by
  nlinarith

end FreshGaussian
