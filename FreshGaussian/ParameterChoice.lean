import FreshGaussian.PrimeCountSieve
import FreshGaussian.FiniteCover

/-! The final dyadic scale is selected from the actual Gaussian small-prime
budget and the unconditional prime-counting theorem. -/

namespace FreshGaussian

/-- The actual small-prime budget satisfies the quantified ratio estimate. -/
theorem smallPrimeBudget_hasSmallCoverRatio : HasSmallCoverRatio smallPrimeBudget := by
  apply hasSmallCoverRatio_of_error_bound smallPrimeBudget gaussianPrimeCountConstant
  intro H hH
  have h := smallPrimeBudget_div_sq_le H (by omega)
  simpa only [smallCoverError, smallPrimeCutoff, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow, add_assoc] using h

/-- The single dyadic block scale used in the final covering contradiction. -/
theorem exists_smallPrimeBudget_dyadic_scale (CT : ℝ) (J₀ : ℕ) :
    ∃ k : ℕ, 2 ≤ k ∧ J₀ ≤ 2 * k + 4 ∧
      smallPrimeBudget (2 ^ k) + 4 * (CT + 9) * (2 ^ k : ℕ) <
        ((2 ^ k : ℕ) : ℝ) ^ 2 :=
  exists_dyadic_scale smallPrimeBudget (CT + 9) J₀ smallPrimeBudget_hasSmallCoverRatio

end FreshGaussian
