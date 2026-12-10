import FreshGaussian.GaussianSieveRectangles
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Actual argument intervals and the angular sieve containers

An argument interval is enclosed in a thin rotated rectangle. Its area is
bounded by a constant times its angular length times the squared radius,
with only a perimeter-sized cost for the explicit half-open convention.
-/

namespace FreshGaussian

/-- Rotation through the negative angle, used to put an angular interval
next to the real axis. -/
noncomputable def angleIsometry (a : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  complexUnitIsometry (Complex.exp ((-a : ℂ) * Complex.I)) (by simp [Complex.norm_exp])

@[simp] theorem angleIsometry_apply (a : ℝ) (z : ℂ) :
    angleIsometry a z = Complex.exp ((-a : ℂ) * Complex.I) * z := rfl

/-- The transverse coordinate after rotation is the usual sine formula,
including `z=0` by Mathlib's convention for its argument. -/
theorem im_angleIsometry (a : ℝ) (z : ℂ) :
    (angleIsometry a z).im = ‖z‖ * Real.sin (Complex.arg z - a) := by
  have hpolar := Complex.norm_mul_exp_arg_mul_I z
  have hprod : Complex.exp ((-a : ℂ) * Complex.I) *
      ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) =
      (‖z‖ : ℂ) * Complex.exp (((Complex.arg z - a : ℝ) : ℂ) * Complex.I) := by
    calc
      _ = (‖z‖ : ℂ) * (Complex.exp ((-a : ℂ) * Complex.I) *
          Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by ring
      _ = (‖z‖ : ℂ) * Complex.exp
          (((-a : ℂ) * Complex.I) + ((Complex.arg z : ℂ) * Complex.I)) := by
        rw [Complex.exp_add]
      _ = _ := by congr 2; push_cast; ring
  rw [angleIsometry_apply]
  conv_lhs => rw [← hpolar, hprod]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_im,
    Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one,
    Real.exp_zero, one_mul, zero_mul, add_zero]

/-- An actual argument interval of length `δ` is contained in a transverse
strip of half-width `R*δ` inside the radius-`R` disk. -/
theorem abs_im_angleIsometry_le_of_arg_mem
    (a δ R : ℝ) (z : ℂ) (hδ : 0 ≤ δ)
    (hnorm : ‖z‖ ≤ R) (hlo : a ≤ Complex.arg z) (hhi : Complex.arg z ≤ a + δ) :
    |(angleIsometry a z).im| ≤ R * δ := by
  have hangle : |Complex.arg z - a| ≤ δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith
  have hsin : |Real.sin (Complex.arg z - a)| ≤ δ :=
    Real.abs_sin_le_abs.trans hangle
  rw [im_angleIsometry, abs_mul, abs_of_nonneg (norm_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hsin (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hnorm hδ)

/-- The finite angular annulus with an ordinary (nonwrapping) argument
interval. Prime restrictions can be imposed by filtering this set. -/
noncomputable def angularPoints (T a δ : ℝ) : Finset GaussianInt := by
  classical
  exact (stripRectanglePoints (angleIsometry a) (Real.sqrt (2 * max T 0))
    (Real.sqrt (2 * max T 0) * max δ 0)).filter
      (fun z => T ≤ (q z : ℝ) ∧ (q z : ℝ) < 2 * T ∧
        a ≤ Complex.arg (z : ℂ) ∧ Complex.arg (z : ℂ) ≤ a + δ)

/-- The definition counts exactly the Gaussian sites in the angular
annulus; no geometric enclosure hypothesis remains. -/
@[simp] theorem mem_angularPoints (T a δ : ℝ) (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (z : GaussianInt) :
    z ∈ angularPoints T a δ ↔
      T ≤ (q z : ℝ) ∧ (q z : ℝ) < 2 * T ∧
        a ≤ Complex.arg (z : ℂ) ∧ Complex.arg (z : ℂ) ≤ a + δ := by
  classical
  unfold angularPoints
  rw [Finset.mem_filter]
  constructor
  · exact And.right
  · intro hz
    refine ⟨?_, hz⟩
    rw [max_eq_left hT, max_eq_left hδ]
    have hn : ‖(z : ℂ)‖ ≤ Real.sqrt (2 * T) :=
      complex_norm_le_sqrt_of_q_le (by positivity) hz.2.1.le
    exact mem_stripRectanglePoints_of_norm_le _ _ _ z hn
      (abs_im_angleIsometry_le_of_arg_mem a δ _ (z : ℂ) hδ hn hz.2.2.1 hz.2.2.2)

/-- The paper's angular upper sieve for an ordinary argument interval. It
counts actual Gaussian primes and is uniform in the angle and interval
length. Canonical associate representatives are a special case. -/
theorem gaussian_primes_arg_interval_upper_bound
    (S : Finset GaussianInt) (T a δ : ℝ)
    (hT : 65536 ≤ T) (hδ : 0 ≤ δ)
    (hprime : ∀ p ∈ S, Prime p)
    (hband : ∀ p ∈ S, T ≤ (q p : ℝ) ∧ (q p : ℝ) ≤ 2 * T)
    (harg : ∀ p ∈ S, a ≤ Complex.arg (p : ℂ) ∧ Complex.arg (p : ℂ) ≤ a + δ) :
    (S.card : ℝ) ≤ 8192 * (δ * T / Real.log T + T ^ (3 / 4 : ℝ)) := by
  let R := Real.sqrt (2 * T)
  let h := min (R * δ) R
  have hT0 : 0 ≤ T := by linarith
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hh : 0 ≤ h := le_min (mul_nonneg hR hδ) hR
  have hhR : h ≤ Real.sqrt (2 * T) := min_le_right _ _
  have hstrip : ∀ p ∈ S, |(angleIsometry a (p : ℂ)).im| ≤ h := by
    intro p hp
    have hn : ‖(p : ℂ)‖ ≤ R :=
      complex_norm_le_sqrt_of_q_le (by positivity) (hband p hp).2
    have he : |(angleIsometry a (p : ℂ)).im| ≤ R :=
      (Complex.abs_im_le_norm _).trans (by simpa only [(angleIsometry a).norm_map] using hn)
    exact le_min (abs_im_angleIsometry_le_of_arg_mem a δ R (p : ℂ) hδ hn
      (harg p hp).1 (harg p hp).2) he
  have hcount := gaussian_primes_strip_upper_bound S (angleIsometry a) T h hT hh hhR
    hprime hband hstrip
  have hrad : R ≤ 2 * Real.sqrt T := by
    calc
      _ ≤ Real.sqrt (4 * T) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * Real.sqrt T := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hprod : R * Real.sqrt T ≤ 2 * T := by
    nlinarith [Real.sq_sqrt hT0, Real.sqrt_nonneg T]
  have hmainnum : h * Real.sqrt T ≤ 2 * (δ * T) := by
    calc
      _ ≤ (R * δ) * Real.sqrt T :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg T)
      _ = δ * (R * Real.sqrt T) := by ring
      _ ≤ δ * (2 * T) := mul_le_mul_of_nonneg_left hprod hδ
      _ = _ := by ring
  have hlog : 0 < Real.log T := by
    have := one_le_log_of_gaussian_sieve_threshold hT
    linarith
  have hmain : h * Real.sqrt T / Real.log T ≤ 2 * (δ * T / Real.log T) := by
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hmainnum hlog.le
  have hpow : 0 ≤ T ^ (3 / 4 : ℝ) := Real.rpow_nonneg hT0 _
  nlinarith

/-- The actual finite population of canonical prime classes in an ordinary
angular annulus. -/
noncomputable def angularPrimes (T a δ : ℝ) : Finset GaussianInt := by
  classical
  exact (angularPoints T a δ).filter (fun p => Canonical p ∧ Prime p)

@[simp] theorem mem_angularPrimes (T a δ : ℝ) (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (p : GaussianInt) :
    p ∈ angularPrimes T a δ ↔
      T ≤ (q p : ℝ) ∧ (q p : ℝ) < 2 * T ∧
      a ≤ Complex.arg (p : ℂ) ∧ Complex.arg (p : ℂ) ≤ a + δ ∧ Canonical p ∧ Prime p := by
  classical
  simp only [angularPrimes, Finset.mem_filter, mem_angularPoints T a δ hT hδ]
  tauto

/-- An unconditional angular sieve for the actual finite prime population. -/
theorem card_angularPrimes_le (T a δ : ℝ) (hT : 65536 ≤ T) (hδ : 0 ≤ δ) :
    ((angularPrimes T a δ).card : ℝ) ≤
      8192 * (δ * T / Real.log T + T ^ (3 / 4 : ℝ)) := by
  have hT0 : 0 ≤ T := by linarith
  apply gaussian_primes_arg_interval_upper_bound (angularPrimes T a δ) T a δ hT hδ
  · intro p hp
    exact ((mem_angularPrimes T a δ hT0 hδ p).mp hp).2.2.2.2.2
  · intro p hp
    have hp' := (mem_angularPrimes T a δ hT0 hδ p).mp hp
    exact ⟨hp'.1, hp'.2.1.le⟩
  · intro p hp
    have hp' := (mem_angularPrimes T a δ hT0 hδ p).mp hp
    exact ⟨hp'.2.2.1, hp'.2.2.2.1⟩

/-- Canonical Gaussian representatives have precisely the paper's
half-open argument range. -/
theorem Canonical.arg_mem {z : GaussianInt} (hz : Canonical z) :
    Complex.arg (z : ℂ) ∈ Set.Ico 0 (Real.pi / 2) := by
  have hre : 0 < (z : ℂ).re := by
    simpa only [← GaussianInt.intCast_re] using (show (0 : ℝ) < (z.re : ℝ) by exact_mod_cast hz.1)
  have him : 0 ≤ (z : ℂ).im := by
    simpa only [← GaussianInt.intCast_im] using (show (0 : ℝ) ≤ (z.im : ℝ) by exact_mod_cast hz.2)
  exact ⟨Complex.arg_nonneg_iff.mpr him, Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)⟩

/-- A circular interval modulo the Gaussian associate angle `π/2`. The
closed endpoint convention is harmless and also includes zero-length arcs. -/
structure CircularAngularInterval where
  start : ℝ
  length : ℝ
  start_nonneg : 0 ≤ start
  start_lt : start < Real.pi / 2
  length_nonneg : 0 ≤ length
  length_le : length ≤ Real.pi / 2

/-- Membership, represented in the canonical argument range. At most two
ordinary intervals are needed when the arc crosses zero. -/
def CircularAngularInterval.Contains (A : CircularAngularInterval) (θ : ℝ) : Prop :=
  (A.start ≤ θ ∧ θ ≤ A.start + A.length) ∨
    (A.start - Real.pi / 2 ≤ θ ∧ θ ≤ A.start - Real.pi / 2 + A.length)

/-- Actual canonical Gaussian primes in an annular circular angular interval. -/
noncomputable def circularAngularPrimes (T : ℝ) (A : CircularAngularInterval) :
    Finset GaussianInt := by
  classical
  exact angularPrimes T A.start A.length ∪
    angularPrimes T (A.start - Real.pi / 2) A.length

@[simp] theorem mem_circularAngularPrimes (T : ℝ) (hT : 0 ≤ T)
    (A : CircularAngularInterval) (p : GaussianInt) :
    p ∈ circularAngularPrimes T A ↔
      T ≤ (q p : ℝ) ∧ (q p : ℝ) < 2 * T ∧ Canonical p ∧ Prime p ∧
        A.Contains (Complex.arg (p : ℂ)) := by
  classical
  simp only [circularAngularPrimes, Finset.mem_union,
    mem_angularPrimes T _ A.length hT A.length_nonneg, CircularAngularInterval.Contains]
  tauto

/-- The paper's angular upper bound, with one absolute pair of constants
for all actual circular intervals and all sufficiently large real bands.
No prime number theorem or classification of Gaussian primes is used. -/
theorem card_circularAngularPrimes_le (T : ℝ) (hT : 65536 ≤ T)
    (A : CircularAngularInterval) :
    ((circularAngularPrimes T A).card : ℝ) ≤
      16384 * (A.length * T / Real.log T + T ^ (3 / 4 : ℝ)) := by
  classical
  have hc : (circularAngularPrimes T A).card ≤
      (angularPrimes T A.start A.length).card +
      (angularPrimes T (A.start - Real.pi / 2) A.length).card := Finset.card_union_le _ _
  have hc' : ((circularAngularPrimes T A).card : ℝ) ≤
      ((angularPrimes T A.start A.length).card : ℝ) +
      ((angularPrimes T (A.start - Real.pi / 2) A.length).card : ℝ) := by exact_mod_cast hc
  have h₁ := card_angularPrimes_le T A.start A.length hT A.length_nonneg
  have h₂ := card_angularPrimes_le T (A.start - Real.pi / 2) A.length hT A.length_nonneg
  linarith

end FreshGaussian
