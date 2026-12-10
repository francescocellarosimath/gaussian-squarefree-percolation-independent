import FreshGaussian.GaussianSieveScale
import FreshGaussian.LatticeRegionsStrips

/-!
# Unconditional Gaussian prime counts in rectangles and thin strips

These estimates combine the concrete arithmetic sieve with the proved
Gaussian fundamental-cell discrepancy. No counting or sieve hypothesis is
left in the statements.
-/

namespace FreshGaussian

/-- The finite Gaussian prime sieve in any rotated rectangle of controlled perimeter. -/
theorem gaussian_primes_rectangle_upper_bound
    (S : Finset GaussianInt) (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) (T L : ℝ)
    (hT : 65536 ≤ T) (ha : a.re ≤ b.re) (hb : a.im ≤ b.im)
    (hS : ∀ p ∈ S, (p : ℂ) ∈ rotatedRectangle e a b)
    (hprime : ∀ p ∈ S, Prime p) (hband : ∀ p ∈ S, T ≤ (q p : ℝ))
    (hsize : (b.re - a.re) + (b.im - a.im) ≤ L * Real.sqrt T) :
    (S.card : ℝ) ≤
      112 * ((b.re - a.re) * (b.im - a.im)) / Real.log T +
        81 * (2 * L + 4) * T ^ (3 / 4 : ℝ) := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hsqrt : 1 ≤ Real.sqrt T := by
    simpa using Real.sqrt_le_sqrt hT1
  apply gaussian_selberg_scaled_upper_bound S (rectanglePoints e a b) T
    ((b.re - a.re) * (b.im - a.im)) (2 * L + 4) hT
    (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
    (fun p hp => (mem_rectanglePoints e a b p).mpr (hS p hp)) hprime hband
  intro m hm
  exact (abs_card_filter_dvd_rectanglePoints_sub_area_div_q_le e a b m hm ha hb).trans
    (by nlinarith)

/-- Large parameters have logarithm at least one. -/
theorem one_le_log_of_gaussian_sieve_threshold {T : ℝ} (hT : 65536 ≤ T) :
    1 ≤ Real.log T := by
  have htwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hfour : 1 ≤ Real.log (4 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith
  exact hfour.trans (Real.log_le_log (by norm_num) (by linarith))

/-- A uniform thin-strip upper bound for actual Gaussian primes in a norm band.
The strip can be rotated arbitrarily and includes its boundary. -/
theorem gaussian_primes_strip_upper_bound
    (S : Finset GaussianInt) (e : ℂ ≃ₗᵢ[ℝ] ℂ) (T h : ℝ)
    (hT : 65536 ≤ T) (hh : 0 ≤ h) (hhT : h ≤ Real.sqrt (2 * T))
    (hprime : ∀ p ∈ S, Prime p)
    (hband : ∀ p ∈ S, T ≤ (q p : ℝ) ∧ (q p : ℝ) ≤ 2 * T)
    (hstrip : ∀ p ∈ S, |(e (p : ℂ)).im| ≤ h) :
    (S.card : ℝ) ≤ 4096 * (h * Real.sqrt T / Real.log T + T ^ (3 / 4 : ℝ)) := by
  have hT0 : 0 ≤ T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hsqrt : 1 ≤ Real.sqrt T := by simpa using Real.sqrt_le_sqrt hT1
  have hrad : Real.sqrt (2 * T) ≤ 2 * Real.sqrt T := by
    calc
      _ ≤ Real.sqrt (4 * T) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * Real.sqrt T := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hX : 0 ≤ 4 * (Real.sqrt (2 * T) + 1) * (h + 1) := by positivity
  have hS : S ⊆ stripRectanglePoints e (Real.sqrt (2 * T)) h := by
    intro p hp
    exact mem_stripRectanglePoints_of_norm_le e _ h p
      (complex_norm_le_sqrt_of_q_le (by positivity) (hband p hp).2) (hstrip p hp)
  have hcount := gaussian_selberg_scaled_upper_bound S
    (stripRectanglePoints e (Real.sqrt (2 * T)) h) T
    (4 * (Real.sqrt (2 * T) + 1) * (h + 1)) 28 hT hX hS hprime
    (fun p hp => (hband p hp).1) (by
      intro m hm
      exact (abs_card_filter_dvd_stripRectanglePoints_sub_area_div_q_le e
        (Real.sqrt (2 * T)) h m hm (Real.sqrt_nonneg _) hh).trans (by nlinarith))
  have hlog1 := one_le_log_of_gaussian_sieve_threshold hT
  have hlog : 0 < Real.log T := by linarith
  have harea : 4 * (Real.sqrt (2 * T) + 1) * (h + 1) ≤
      12 * (h + 1) * Real.sqrt T := by
    nlinarith [mul_nonneg (show 0 ≤ h + 1 by linarith)
      (show 0 ≤ 3 * Real.sqrt T - (Real.sqrt (2 * T) + 1) by linarith)]
  have hmain : 112 * (4 * (Real.sqrt (2 * T) + 1) * (h + 1)) / Real.log T ≤
      1344 * (h * Real.sqrt T / Real.log T) + 1344 * (Real.sqrt T / Real.log T) := by
    calc
      _ ≤ 112 * (12 * (h + 1) * Real.sqrt T) / Real.log T := by gcongr
      _ = _ := by ring
  have hsqrtpow : Real.sqrt T ≤ T ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have hmargin : Real.sqrt T / Real.log T ≤ T ^ (3 / 4 : ℝ) :=
    (div_le_self (Real.sqrt_nonneg T) hlog1).trans hsqrtpow
  have hnonneg : 0 ≤ h * Real.sqrt T / Real.log T :=
    div_nonneg (mul_nonneg hh (Real.sqrt_nonneg T)) hlog.le
  have hpow0 : 0 ≤ T ^ (3 / 4 : ℝ) := Real.rpow_nonneg hT0 _
  nlinarith only [hcount, hmain, hmargin, hnonneg, hpow0]

end FreshGaussian
