import FreshGaussian.LatticeRegions

/-! # The rectangle discrepancy for every Gaussian principal lattice -/

open Set

namespace FreshGaussian

attribute [local instance] Classical.propDecidable

/-- Multiplication by a complex number of norm one, as a real linear isometry. -/
noncomputable def complexUnitIsometry (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  let hne : u ≠ 0 := by intro h; simp [h] at hu
  { DistribMulAction.toLinearEquiv ℝ ℂ (Units.mk0 u hne) with
    norm_map' := fun z => by
      change ‖u * z‖ = ‖z‖
      rw [norm_mul, hu, one_mul] }

@[simp] theorem complexUnitIsometry_apply (u : ℂ) (hu : ‖u‖ = 1) (z : ℂ) :
    complexUnitIsometry u hu z = u * z := rfl

private theorem norm_div_norm_eq_one {u : ℂ} (hu : u ≠ 0) :
    ‖u / (‖u‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hu)]

/-- Divide Gaussian multiplication by its dilation factor. -/
noncomputable def gaussianMulIsometry (d : GaussianInt) (hd : d ≠ 0) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  complexUnitIsometry ((d : ℂ) / (‖(d : ℂ)‖ : ℂ))
    (norm_div_norm_eq_one (by
      intro h
      apply hd
      exact GaussianInt.toComplex_injective (by simpa only [map_zero] using h)))

@[simp] theorem gaussianMulIsometry_apply (d : GaussianInt) (hd : d ≠ 0) (w : ℂ) :
    gaussianMulIsometry d hd w = (d : ℂ) * w / (‖(d : ℂ)‖ : ℂ) := by
  simp only [gaussianMulIsometry, complexUnitIsometry_apply]
  ring

private theorem map_div_ofReal (e : ℂ ≃ₗᵢ[ℝ] ℂ) (z : ℂ) (s : ℝ) :
    e (z / (s : ℂ)) = e z / (s : ℂ) := by
  simpa only [Complex.real_smul, div_eq_mul_inv, Complex.ofReal_inv, mul_comm] using
    e.map_smul (s⁻¹ : ℝ) z

/-- Pulling a rectangle back by `d` divides its lengths by `|d|` and rotates
its orthonormal coordinates. -/
theorem mul_mem_rotatedRectangle_iff
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) (d : GaussianInt) (hd : d ≠ 0) (w : GaussianInt) :
    ((d * w : GaussianInt) : ℂ) ∈ rotatedRectangle e a b ↔
      (w : ℂ) ∈ rotatedRectangle ((gaussianMulIsometry d hd).trans e)
        (a / (‖(d : ℂ)‖ : ℂ)) (b / (‖(d : ℂ)‖ : ℂ)) := by
  have hs : 0 < ‖(d : ℂ)‖ := lt_of_lt_of_le (by norm_num) (one_le_complex_norm hd)
  have he : ((gaussianMulIsometry d hd).trans e) (w : ℂ) =
      e (((d * w : GaussianInt) : ℂ)) / (‖(d : ℂ)‖ : ℂ) := by
    simp only [LinearIsometryEquiv.trans_apply, gaussianMulIsometry_apply, map_div_ofReal,
      map_mul]
  change a.re ≤ _ ∧ _ < b.re ∧ a.im ≤ _ ∧ _ < b.im ↔ _
  simp only [rotatedRectangle, mem_preimage, complexRectangle, mem_ofPred_eq, he,
    Complex.div_ofReal_re, Complex.div_ofReal_im,
    div_le_div_iff_of_pos_right hs, div_lt_div_iff_of_pos_right hs]

/-- Gaussian multiplication is a bijection from the pulled-back rectangle
onto the multiples of `d` in the original rectangle. -/
theorem card_filter_dvd_rectanglePoints
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) (d : GaussianInt) (hd : d ≠ 0) :
    ((rectanglePoints e a b).filter (fun z => d ∣ z)).card =
      (rectanglePoints ((gaussianMulIsometry d hd).trans e)
        (a / (‖(d : ℂ)‖ : ℂ)) (b / (‖(d : ℂ)‖ : ℂ))).card := by
  classical
  symm
  apply Finset.card_bij (fun w _ => d * w)
  · intro w hw
    simp only [Finset.mem_filter, mem_rectanglePoints] at hw ⊢
    exact ⟨(mul_mem_rotatedRectangle_iff e a b d hd w).mpr hw, dvd_mul_right d w⟩
  · intro w _ v _ h
    exact mul_left_cancel₀ hd h
  · intro z hz
    simp only [Finset.mem_filter, mem_rectanglePoints] at hz
    obtain ⟨w, rfl⟩ := hz.2
    exact ⟨w, (mem_rectanglePoints _ _ _ _).mpr
      ((mul_mem_rotatedRectangle_iff e a b d hd w).mp hz.1), rfl⟩

/-- The exact-area discrepancy required by signed sieve weights. The
constant is independent of the nonzero Gaussian divisor `d`. -/
theorem abs_card_filter_dvd_rectanglePoints_sub_area_div_q_le
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) (d : GaussianInt) (hd : d ≠ 0)
    (ha : a.re ≤ b.re) (hb : a.im ≤ b.im) :
    |(((rectanglePoints e a b).filter (fun z => d ∣ z)).card : ℝ) -
      (b.re - a.re) * (b.im - a.im) / (q d : ℝ)| ≤
      2 * ((b.re - a.re) + (b.im - a.im)) + 4 := by
  have hs : 0 < ‖(d : ℂ)‖ := lt_of_lt_of_le (by norm_num) (one_le_complex_norm hd)
  have hsa : (a / (‖(d : ℂ)‖ : ℂ)).re ≤ (b / (‖(d : ℂ)‖ : ℂ)).re := by
    simpa only [Complex.div_ofReal_re] using div_le_div_of_nonneg_right ha hs.le
  have hsb : (a / (‖(d : ℂ)‖ : ℂ)).im ≤ (b / (‖(d : ℂ)‖ : ℂ)).im := by
    simpa only [Complex.div_ofReal_im] using div_le_div_of_nonneg_right hb hs.le
  have hcount := abs_card_rectanglePoints_sub_area_le
    ((gaussianMulIsometry d hd).trans e)
    (a / (‖(d : ℂ)‖ : ℂ)) (b / (‖(d : ℂ)‖ : ℂ)) hsa hsb
  simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, ← sub_div] at hcount
  have hmain : ((b.re - a.re) / ‖(d : ℂ)‖) * ((b.im - a.im) / ‖(d : ℂ)‖) =
      (b.re - a.re) * (b.im - a.im) / (q d : ℝ) := by
    rw [q_cast, Complex.normSq_eq_norm_sq]
    field_simp
  rw [hmain, ← card_filter_dvd_rectanglePoints e a b d hd] at hcount
  have hwidth : (b.re - a.re) / ‖(d : ℂ)‖ ≤ b.re - a.re :=
    div_le_self (sub_nonneg.mpr ha) (one_le_complex_norm hd)
  have hheight : (b.im - a.im) / ‖(d : ℂ)‖ ≤ b.im - a.im :=
    div_le_self (sub_nonneg.mpr hb) (one_le_complex_norm hd)
  exact hcount.trans (by linarith)

end FreshGaussian
