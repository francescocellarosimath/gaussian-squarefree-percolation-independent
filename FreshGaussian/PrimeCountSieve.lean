import FreshGaussian.GaussianSieveRectangles
import FreshGaussian.SquareLatticeCount

/-!
# Actual global and dyadic Gaussian prime counts

The bounds below are consequences of the proved finite Gaussian Selberg sieve
and fundamental-cell discrepancy. They count actual Gaussian primes and retain
one absolute constant for every real parameter at least two.
-/

open Set
open scoped BigOperators

namespace FreshGaussian

attribute [local instance] Classical.propDecidable

/-- A convenient shared absolute constant; numerical optimization is irrelevant
to the qualitative argument. -/
def gaussianPrimeCountConstant : ℝ := 2097152

/-- The elementary logarithm versus power comparison used to absorb the sieve
remainder. -/
theorem log_le_four_rpow_quarter {T : ℝ} (hT : 0 < T) :
    Real.log T ≤ 4 * T ^ (1 / 4 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hT (1 / 4 : ℝ))
  rw [Real.log_rpow hT] at h
  linarith

theorem rpow_three_quarters_le_four_div_log {T : ℝ} (hT : 1 < T) :
    T ^ (3 / 4 : ℝ) ≤ 4 * T / Real.log T := by
  have hT0 : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos hT
  apply (le_div_iff₀ hlog).mpr
  have hp : 0 ≤ T ^ (3 / 4 : ℝ) := Real.rpow_nonneg hT0.le _
  have h := mul_le_mul_of_nonneg_left (log_le_four_rpow_quarter hT0) hp
  have hid : T ^ (3 / 4 : ℝ) * T ^ (1 / 4 : ℝ) = T := by
    rw [← Real.rpow_add hT0]
    norm_num
  nlinarith

/-- The containing integer square bounds any finite norm population, without
needing an associate or primality hypothesis. -/
theorem card_finite_gaussian_q_le_real (S : Finset GaussianInt) (X : ℝ)
    (hX : 1 ≤ X) (hS : ∀ z ∈ S, (q z : ℝ) ≤ X) :
    (S.card : ℝ) ≤ 9 * X := by
  have hX0 : 0 ≤ X := by linarith
  have hfloor : 1 ≤ ⌊X⌋₊ := (Nat.le_floor_iff hX0).mpr (by simpa using hX)
  have hsub : S ⊆ gaussianQBall ⌊X⌋₊ := by
    intro z hz
    exact mem_gaussianQBall.mpr ((Nat.le_floor_iff hX0).mpr (hS z hz))
  have hc := (Finset.card_le_card hsub).trans (card_gaussianQBall_le ⌊X⌋₊ hfloor)
  have hc' : (S.card : ℝ) ≤ 9 * (⌊X⌋₊ : ℝ) := by exact_mod_cast hc
  exact hc'.trans (by nlinarith [Nat.floor_le hX0])

/-- The full-width strip sieve gives an actual Gaussian prime band bound for
large parameters. This includes primes on the coordinate axes. -/
theorem card_finite_gaussian_prime_band_large_le
    (S : Finset GaussianInt) (T : ℝ) (hT : 65536 ≤ T)
    (hprime : ∀ p ∈ S, Prime p)
    (hband : ∀ p ∈ S, T ≤ (q p : ℝ) ∧ (q p : ℝ) ≤ 2 * T) :
    (S.card : ℝ) ≤ 24576 * T / Real.log T := by
  have hT0 : 0 ≤ T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hcount := gaussian_primes_strip_upper_bound S (LinearIsometryEquiv.refl ℝ ℂ)
    T (Real.sqrt (2 * T)) hT (Real.sqrt_nonneg _) le_rfl hprime hband (by
      intro p hp
      exact (Complex.abs_im_le_norm (p : ℂ)).trans
        (complex_norm_le_sqrt_of_q_le (by positivity) (hband p hp).2))
  have hrad : Real.sqrt (2 * T) ≤ 2 * Real.sqrt T := by
    calc
      _ ≤ Real.sqrt (4 * T) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * Real.sqrt T := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hmain : Real.sqrt (2 * T) * Real.sqrt T / Real.log T ≤ 2 * T / Real.log T := by
    apply div_le_div_of_nonneg_right _ hlog.le
    nlinarith [Real.sq_sqrt hT0, Real.sqrt_nonneg T,
      mul_le_mul_of_nonneg_right hrad (Real.sqrt_nonneg T)]
  have herr := rpow_three_quarters_le_four_div_log (show 1 < T by linarith)
  calc
    (S.card : ℝ) ≤ 4096 * (Real.sqrt (2 * T) * Real.sqrt T / Real.log T + T ^ (3 / 4 : ℝ)) := hcount
    _ ≤ 4096 * (2 * T / Real.log T + 4 * T / Real.log T) := by gcongr
    _ = 24576 * T / Real.log T := by ring

/-- A uniform actual prime-band bound for every real parameter at least two. -/
theorem card_finite_gaussian_prime_band_le
    (S : Finset GaussianInt) (T : ℝ) (hT : 2 ≤ T)
    (hprime : ∀ p ∈ S, Prime p)
    (hband : ∀ p ∈ S, T ≤ (q p : ℝ) ∧ (q p : ℝ) ≤ 2 * T) :
    (S.card : ℝ) ≤ gaussianPrimeCountConstant * T / Real.log T := by
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  by_cases hlarge : 65536 ≤ T
  · exact (card_finite_gaussian_prime_band_large_le S T hlarge hprime hband).trans
      (by unfold gaussianPrimeCountConstant; gcongr; norm_num)
  have hcrude := card_finite_gaussian_q_le_real S (2 * T) (by linarith)
    (fun p hp => (hband p hp).2)
  have hlogle : Real.log T ≤ 65536 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < T by linarith)
    linarith
  apply (le_div_iff₀ hlog).mpr
  have hmul := mul_le_mul_of_nonneg_right hcrude hlog.le
  have hmul' := mul_le_mul_of_nonneg_left hlogle (show 0 ≤ 18 * T by linarith)
  unfold gaussianPrimeCountConstant
  nlinarith

/-- A direct global sieve bound. Primes below `sqrt X` are counted crudely;
the remaining primes are sieved in one finite containing square. -/
theorem card_finite_gaussian_primes_norm_large_le
    (S : Finset GaussianInt) (X : ℝ) (hX : 65536 ≤ X)
    (hprime : ∀ p ∈ S, Prime p) (hbound : ∀ p ∈ S, (q p : ℝ) ≤ X) :
    (S.card : ℝ) ≤ 8308 * X / Real.log X := by
  have hX0 : 0 < X := by linarith
  have hX1 : 1 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos hX1
  have hroot : 1 ≤ Real.sqrt X := by simpa using Real.sqrt_le_sqrt hX1.le
  have hsqrt : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX0.le
  obtain ⟨R, hR, _, hlogcmp, hRpower⟩ := exists_gaussian_sieve_cutoff X hX
  have hlogR : 0 < Real.log (R : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hpowlt : X ^ (3 / 4 : ℝ) < X := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num : (3 / 4 : ℝ) < 1)
  have hRsq : (R : ℝ) ^ 2 < X := by
    have hm := mul_le_mul_of_nonneg_left hroot (sq_nonneg (R : ℝ))
    nlinarith
  have hRroot : (R : ℝ) < Real.sqrt X := by nlinarith
  let Shi := S.filter fun p => Real.sqrt X ≤ (q p : ℝ)
  let Slo := S.filter fun p => ¬ Real.sqrt X ≤ (q p : ℝ)
  have hcard : (Shi.card : ℝ) + (Slo.card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not
      (s := S) (fun p => Real.sqrt X ≤ (q p : ℝ))
  have hlo : (Slo.card : ℝ) ≤ 9 * Real.sqrt X := by
    apply card_finite_gaussian_q_le_real Slo (Real.sqrt X) hroot
    intro p hp
    exact (lt_of_not_ge (Finset.mem_filter.mp hp).2).le
  have hshi : Shi ⊆ stripRectanglePoints (LinearIsometryEquiv.refl ℝ ℂ)
      (Real.sqrt X) (Real.sqrt X) := by
    intro p hp
    have hn := complex_norm_le_sqrt_of_q_le hX0.le (hbound p (Finset.mem_filter.mp hp).1)
    exact mem_stripRectanglePoints_of_norm_le (LinearIsometryEquiv.refl ℝ ℂ)
      _ _ p hn ((Complex.abs_im_le_norm (p : ℂ)).trans hn)
  have harea : 4 * (Real.sqrt X + 1) * (Real.sqrt X + 1) ≤ 16 * X := by nlinarith
  have hcount := gaussian_selberg_log_upper_bound Shi
    (stripRectanglePoints (LinearIsometryEquiv.refl ℝ ℂ) (Real.sqrt X) (Real.sqrt X))
    R hR (4 * (Real.sqrt X + 1) * (Real.sqrt X + 1)) (20 * Real.sqrt X)
    (by positivity) hshi
    (fun p hp => hprime p (Finset.mem_filter.mp hp).1)
    (by intro p hp; exact_mod_cast hRroot.trans_le (Finset.mem_filter.mp hp).2)
    (by
      intro m hm
      exact (abs_card_filter_dvd_stripRectanglePoints_sub_area_div_q_le
        (LinearIsometryEquiv.refl ℝ ℂ) (Real.sqrt X) (Real.sqrt X) m hm
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (by nlinarith))
  have hmain : 7 * (4 * (Real.sqrt X + 1) * (Real.sqrt X + 1)) / Real.log R ≤
      1792 * X / Real.log X := by
    apply (div_le_div_iff₀ hlogR hlog).mpr
    have hm := mul_le_mul_of_nonneg_left hlogcmp (show 0 ≤ X by linarith)
    have hm' := mul_le_mul_of_nonneg_right harea hlog.le
    nlinarith
  have herr : 81 * (R : ℝ) ^ 2 * (20 * Real.sqrt X) ≤ 6480 * X / Real.log X := by
    have hm := mul_le_mul_of_nonneg_left hRpower (by norm_num : (0 : ℝ) ≤ 1620)
    have hp := mul_le_mul_of_nonneg_left
      (rpow_three_quarters_le_four_div_log hX1) (by norm_num : (0 : ℝ) ≤ 1620)
    calc
      81 * (R : ℝ) ^ 2 * (20 * Real.sqrt X) = 1620 * ((R : ℝ) ^ 2 * Real.sqrt X) := by ring
      _ ≤ 1620 * X ^ (3 / 4 : ℝ) := hm
      _ ≤ 1620 * (4 * X / Real.log X) := hp
      _ = 6480 * X / Real.log X := by ring
  have hlower : 9 * Real.sqrt X ≤ 36 * X / Real.log X := by
    apply (le_div_iff₀ hlog).mpr
    have hquarter : X ^ (1 / 4 : ℝ) ≤ Real.sqrt X := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hX1.le (by norm_num)
    have hlogbound : Real.log X ≤ 4 * Real.sqrt X :=
      (log_le_four_rpow_quarter hX0).trans (by linarith)
    have hm := mul_le_mul_of_nonneg_left hlogbound (Real.sqrt_nonneg X)
    nlinarith
  calc
    (S.card : ℝ) = (Shi.card : ℝ) + (Slo.card : ℝ) := hcard.symm
    _ ≤ (1792 * X / Real.log X + 6480 * X / Real.log X) + 36 * X / Real.log X :=
      add_le_add (hcount.trans (add_le_add hmain herr)) (hlo.trans hlower)
    _ = 8308 * X / Real.log X := by ring

/-- The actual global Gaussian prime count, with one absolute constant and no
sieve or lattice hypothesis in the statement. -/
theorem card_finite_gaussian_primes_norm_le
    (S : Finset GaussianInt) (X : ℝ) (hX : 2 ≤ X)
    (hprime : ∀ p ∈ S, Prime p) (hbound : ∀ p ∈ S, (q p : ℝ) ≤ X) :
    (S.card : ℝ) ≤ gaussianPrimeCountConstant * X / Real.log X := by
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  by_cases hlarge : 65536 ≤ X
  · exact (card_finite_gaussian_primes_norm_large_le S X hlarge hprime hbound).trans
      (by unfold gaussianPrimeCountConstant; gcongr; norm_num)
  have hcrude := card_finite_gaussian_q_le_real S X (by linarith) hbound
  have hlogle : Real.log X ≤ 65536 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < X by linarith)
    linarith
  apply (le_div_iff₀ hlog).mpr
  have hmul := mul_le_mul_of_nonneg_right hcrude hlog.le
  have hmul' := mul_le_mul_of_nonneg_left hlogle (show 0 ≤ 9 * X by linarith)
  unfold gaussianPrimeCountConstant
  nlinarith

/-- The paper's actual canonical prime counting function at real cutoffs. -/
theorem card_canonicalPrimesLEReal_sieve_le (X : ℝ) (hX : 2 ≤ X) :
    ((canonicalPrimesLEReal X).card : ℝ) ≤ gaussianPrimeCountConstant * X / Real.log X := by
  apply card_finite_gaussian_primes_norm_le (canonicalPrimesLEReal X) X hX
  · intro p hp
    exact ((mem_canonicalPrimesLEReal (by linarith)).mp hp).2.2
  · intro p hp
    exact ((mem_canonicalPrimesLEReal (by linarith)).mp hp).1

theorem card_canonicalPrimesLE_sieve_le (R : ℕ) (hR : 2 ≤ R) :
    ((canonicalPrimesLE R).card : ℝ) ≤
      gaussianPrimeCountConstant * (R : ℝ) / Real.log (R : ℝ) := by
  apply card_finite_gaussian_primes_norm_le (canonicalPrimesLE R) (R : ℝ) (by exact_mod_cast hR)
  · intro p hp
    exact (mem_canonicalPrimesLE.mp hp).2.2
  · intro p hp
    exact_mod_cast (mem_canonicalPrimesLE.mp hp).1

theorem card_canonicalPrimesBandReal_sieve_le (T : ℝ) (hT : 2 ≤ T) :
    ((canonicalPrimesBandReal T).card : ℝ) ≤ gaussianPrimeCountConstant * T / Real.log T := by
  apply card_finite_gaussian_prime_band_le (canonicalPrimesBandReal T) T hT
  · intro p hp
    exact ((mem_canonicalPrimesBandReal (by linarith)).mp hp).2.1
  · intro p hp
    have h := (mem_canonicalPrimesBandReal (by linarith)).mp hp
    exact ⟨h.2.2.1, h.2.2.2.le⟩

/-- The logarithm of two has a convenient elementary positive lower bound. -/
theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h
  exact h

/-- The dyadic prime-band bound used by the local tube incidence estimate. -/
theorem card_finite_gaussian_prime_dyadic_band_le
    (S : Finset GaussianInt) (s : ℕ) (hs : 1 ≤ s)
    (hprime : ∀ p ∈ S, Prime p)
    (hband : ∀ p ∈ S, (2 : ℝ) ^ s ≤ (q p : ℝ) ∧ (q p : ℝ) ≤ (2 : ℝ) ^ (s + 1)) :
    (S.card : ℝ) ≤ (2 * gaussianPrimeCountConstant) * (2 : ℝ) ^ s / (s : ℝ) := by
  have hT : (2 : ℝ) ≤ (2 : ℝ) ^ s := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hs
  have hlog : 0 < Real.log ((2 : ℝ) ^ s) := Real.log_pos (by linarith)
  have hsr : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hlogcmp : (s : ℝ) ≤ 2 * Real.log ((2 : ℝ) ^ s) := by
    rw [Real.log_pow]
    have hm := mul_le_mul_of_nonneg_left half_le_log_two (by positivity : (0 : ℝ) ≤ s)
    nlinarith
  have hcount := card_finite_gaussian_prime_band_le S ((2 : ℝ) ^ s) hT hprime (by
    intro p hp
    have h := hband p hp
    exact ⟨h.1, by simpa [pow_succ, mul_comm] using h.2⟩)
  exact hcount.trans (by
    apply (div_le_div_iff₀ hlog hsr).mpr
    have hm := mul_le_mul_of_nonneg_left hlogcmp
      (show 0 ≤ gaussianPrimeCountConstant * (2 : ℝ) ^ s by unfold gaussianPrimeCountConstant; positivity)
    nlinarith)

/-- The small-prime head budget now has its unconditional asymptotic-form
upper bound, with the actual proved Gaussian prime counting constant. -/
theorem smallPrimeBudget_div_sq_le (H : ℕ) (hH : 0 < H) :
    smallPrimeBudget H / (H : ℝ) ^ 2 ≤
      (3 / 4 : ℝ) + 4 * (2 + Real.log (smallPrimeCutoff H : ℝ)) / (H : ℝ) +
        64 * gaussianPrimeCountConstant / Real.log (smallPrimeCutoff H : ℝ) := by
  apply smallPrimeBudget_div_sq_le_of_prime_count H hH gaussianPrimeCountConstant
  apply card_canonicalPrimesLE_sieve_le
  dsimp [smallPrimeCutoff]
  nlinarith

end FreshGaussian
