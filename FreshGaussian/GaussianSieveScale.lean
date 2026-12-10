import FreshGaussian.GaussianSieveUpper
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semifield

/-! The real-parameter choice of the finite Gaussian sieve cutoff. -/

open scoped BigOperators

namespace FreshGaussian

attribute [local instance] Classical.propDecidable

/-- A norm cutoff of order `T^(1/8)` with elementary quantitative bounds. -/
theorem exists_gaussian_sieve_cutoff (T : ℝ) (hT : 65536 ≤ T) :
    ∃ R : ℕ, 4 ≤ R ∧ (R : ℝ) < T ∧
      Real.log T ≤ 16 * Real.log R ∧
      (R : ℝ) ^ 2 * Real.sqrt T ≤ T ^ (3 / 4 : ℝ) := by
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  let x := T ^ (1 / 8 : ℝ)
  let R := ⌊x⌋₊
  have hx0 : 0 < x := Real.rpow_pos_of_pos hT0 _
  have hx4 : 4 ≤ x := by
    change 4 ≤ T ^ (1 / 8 : ℝ)
    rw [one_div]
    apply (Real.le_rpow_inv_iff_of_pos (by norm_num : (0 : ℝ) ≤ 4) hT0.le
      (by norm_num : (0 : ℝ) < 8)).mpr
    norm_num [show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast]
    exact hT
  have hR4 : 4 ≤ R := (Nat.le_floor_iff hx0.le).mpr hx4
  have hRx : (R : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxR : x ≤ 2 * (R : ℝ) := by
    have h := Nat.lt_floor_add_one x
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
    dsimp [R] at hR1 ⊢
    linarith
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hRT : (R : ℝ) < T := by
    have hxT : x < T := by
      simpa [x] using (Real.rpow_lt_rpow_of_exponent_lt hT1 (by norm_num : (1 / 8 : ℝ) < 1))
    exact hRx.trans_lt hxT
  have hlog : Real.log T ≤ 16 * Real.log R := by
    have h1 := Real.log_le_log hx0 hxR
    rw [Real.log_mul (by norm_num) (ne_of_gt hR0), Real.log_rpow hT0] at h1
    have h2 : Real.log 2 ≤ Real.log (R : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ R by omega))
    linarith
  have hx2 : x ^ 2 = T ^ (1 / 4 : ℝ) := by
    dsimp [x]
    rw [← Real.rpow_mul_natCast hT0.le]
    norm_num
  have hpow : x ^ 2 * Real.sqrt T = T ^ (3 / 4 : ℝ) := by
    rw [hx2, Real.sqrt_eq_rpow, ← Real.rpow_add hT0]
    norm_num
  refine ⟨R, hR4, hRT, hlog, ?_⟩
  calc
    (R : ℝ) ^ 2 * Real.sqrt T ≤ x ^ 2 * Real.sqrt T := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg T)
      nlinarith
    _ = _ := hpow

/-- A real-parameter Gaussian upper sieve.  Its only remaining hypothesis is the
lattice discrepancy, at the exact finite population being sieved. -/
theorem gaussian_selberg_scaled_upper_bound
    (S Ω : Finset GaussianInt) (T X K : ℝ) (hT : 65536 ≤ T) (hX : 0 ≤ X)
    (hSΩ : S ⊆ Ω) (hprime : ∀ p ∈ S, Prime p)
    (hband : ∀ p ∈ S, T ≤ (q p : ℝ))
    (hcount : ∀ m : GaussianInt, m ≠ 0 →
      |((Ω.filter fun z => m ∣ z).card : ℝ) - X / (q m : ℝ)| ≤ K * Real.sqrt T) :
    (S.card : ℝ) ≤ 112 * X / Real.log T + 81 * K * T ^ (3 / 4 : ℝ) := by
  obtain ⟨R, hR, hRT, hlogcmp, hpow⟩ := exists_gaussian_sieve_cutoff T hT
  have hT0 : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hlogR : 0 < Real.log (R : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hcut : ∀ p ∈ S, R < q p := by
    intro p hp
    have h := hRT.trans_le (hband p hp)
    exact_mod_cast h
  have hK : 0 ≤ K := by
    have hE := (abs_nonneg _).trans (hcount 1 one_ne_zero)
    exact nonneg_of_mul_nonneg_left hE (Real.sqrt_pos.mpr hT0)
  have hmain : 7 * X / Real.log R ≤ 112 * X / Real.log T := by
    apply (div_le_div_iff₀ hlogR hlogT).mpr
    nlinarith [mul_nonneg hX (sub_nonneg.mpr hlogcmp)]
  have herr : 81 * (R : ℝ) ^ 2 * (K * Real.sqrt T) ≤
      81 * K * T ^ (3 / 4 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 81 * K by positivity)
    nlinarith
  exact (gaussian_selberg_log_upper_bound S Ω R hR X (K * Real.sqrt T) hX
    hSΩ hprime hcut hcount).trans (add_le_add hmain herr)

end FreshGaussian
