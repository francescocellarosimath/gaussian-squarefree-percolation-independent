import FreshGaussian.GaussianSieveDenominator
import FreshGaussian.SieveWeights

/-!
# The actual finite Gaussian Selberg upper sieve

All arithmetic inputs are discharged for Gaussian integers.  The only input
is a lattice-point count for the concrete finite population; the lattice
geometry module supplies that estimate for enclosing rectangles.
-/

open scoped BigOperators

namespace FreshGaussian

noncomputable section

attribute [local instance] Classical.decEq Classical.propDecidable

/-- The normalized transform used by the actual Gaussian sieve. -/
def gaussianSelbergY (R : ℕ) (d : Finset GaussianClass) : ℝ :=
  (-1 : ℝ) ^ d.card /
    (supportPhi (fun p => (associateQ p : ℝ)) d * gaussianSelbergG R)

/-- The explicit Gaussian Selberg weights, defined by finite divisor inversion. -/
def gaussianSelbergWeight (R : ℕ) (d : Finset GaussianClass) : ℝ :=
  supportSelbergWeight (fun p => (associateQ p : ℝ))
    (gaussianSieveSupports R) (gaussianSelbergY R) d

theorem gaussianSelbergWeight_empty {R : ℕ} (hR : 1 ≤ R) :
    gaussianSelbergWeight R ∅ = 1 := by
  exact support_optimal_unit_weight _ _ (ne_of_gt (gaussianSelbergG_pos hR))

/-- The bound on every explicit Gaussian sieve coefficient is proved, not assumed. -/
theorem gaussianSelbergWeight_abs_le_one {R : ℕ} {d : Finset GaussianClass}
    (hd : d ∈ gaussianSieveSupports R) : |gaussianSelbergWeight R d| ≤ 1 := by
  exact support_optimal_weight_abs_le_one _ _ (gaussianSieveSupports_downward R)
    (gaussianSieveSupports_prime_norms R) hd

/-- A prime above the cutoff has only the empty supported prime divisor. -/
theorem gaussian_prime_support_divisor_eq_empty {R : ℕ} {d : Finset GaussianClass}
    (hd : d ∈ gaussianSieveSupports R) {p : GaussianInt} (hp : Prime p)
    (hpR : R < q p) (hdp : gaussianSupportProduct d ∣ Associates.mk p) : d = ∅ := by
  obtain ⟨hdprime, hdq⟩ := mem_gaussianSieveSupports.mp hd
  have hpc : Prime (Associates.mk p) := Associates.prime_mk.mpr hp
  rcases hpc.irreducible.dvd_iff.mp hdp with hu | ha
  · have heq : gaussianSupportProduct d = gaussianSupportProduct ∅ := by
      rw [gaussianSupportProduct_empty]
      exact (Associates.isUnit_iff_eq_one _).mp hu
    exact (gaussianSupportProduct_injective hdprime (by simp [GaussianPrimeSupport])).mp heq
  · have heq : Associates.mk p = gaussianSupportProduct d := associated_iff_eq.mp ha
    have hnorm : q p ≤ R := by
      rw [← associateQ_mk, heq]
      exact hdq
    omega

/-- The divisor-weight sum at every prime above the truncation is exactly one. -/
theorem gaussian_prime_selberg_divisor_sum {R : ℕ} (hR : 1 ≤ R)
    {p : GaussianInt} (hp : Prime p) (hpR : R < q p) :
    (∑ d ∈ gaussianSieveSupports R,
      if gaussianSupportProduct d ∣ Associates.mk p then gaussianSelbergWeight R d else 0) = 1 := by
  rw [Finset.sum_eq_single ∅]
  · simp [gaussianSelbergWeight_empty hR]
  · intro d hd hdne
    have hndvd : ¬ gaussianSupportProduct d ∣ Associates.mk p :=
      fun h => hdne (gaussian_prime_support_divisor_eq_empty hd hp hpR h)
    simp [hndvd]
  · intro h
    exact (h (empty_mem_gaussianSieveSupports hR)).elim

/-- The only geometric input needed by the sieve is a uniform count of Gaussian multiples. -/
theorem gaussian_selberg_upper_bound
    (S Ω : Finset GaussianInt) (R : ℕ) (hR : 1 ≤ R) (X E : ℝ)
    (hSΩ : S ⊆ Ω) (hprime : ∀ p ∈ S, Prime p) (hcut : ∀ p ∈ S, R < q p)
    (hcount : ∀ m : GaussianInt, m ≠ 0 →
      |((Ω.filter fun z => m ∣ z).card : ℝ) - X / (q m : ℝ)| ≤ E) :
    (S.card : ℝ) ≤ X / gaussianSelbergG R +
      ((gaussianSieveSupports R).card : ℝ) ^ 2 * E := by
  let N : GaussianClass → ℝ := fun p => (associateQ p : ℝ)
  let D := gaussianSieveSupports R
  have hnorm : ∀ d ∈ D, supportNorm N d ≠ 0 := by
    intro d hd
    exact ne_of_gt (support_norm_pos N d (fun p hp =>
      lt_trans zero_lt_one (gaussianSieveSupports_prime_norms R d hd p hp)))
  have hpaircount : ∀ d ∈ D, ∀ e ∈ D,
      |((Ω.filter fun z => gaussianSupportProduct d ∣ Associates.mk z ∧
          gaussianSupportProduct e ∣ Associates.mk z).card : ℝ) -
        X / supportNorm N (d ∪ e)| ≤ E := by
    intro d hd e he
    have hdp := (mem_gaussianSieveSupports.mp hd).1
    have hep := (mem_gaussianSieveSupports.mp he).1
    have hup : GaussianPrimeSupport (d ∪ e) := by
      intro p hp
      exact (Finset.mem_union.mp hp).elim (hdp p) (hep p)
    have hu0 := gaussianSupportProduct_ne_zero hup
    let m := canonicalClassRep (gaussianSupportProduct (d ∪ e))
    have hm0 : m ≠ 0 := (canonicalClassRep_canonical hu0).ne_zero
    have hmk : Associates.mk m = gaussianSupportProduct (d ∪ e) := mk_canonicalClassRep hu0
    have hf : (Ω.filter fun z => gaussianSupportProduct d ∣ Associates.mk z ∧
        gaussianSupportProduct e ∣ Associates.mk z) = (Ω.filter fun z => m ∣ z) := by
      ext z
      simp only [Finset.mem_filter]
      rw [← gaussianSupportProduct_union_dvd_iff hdp hep, ← hmk, Associates.mk_dvd_mk]
    rw [hf]
    have hq : supportNorm N (d ∪ e) = (q m : ℝ) := by
      rw [supportNorm_gaussian, ← hmk, associateQ_mk]
    rw [hq]
    exact hcount m hm0
  have hbound := finite_selberg_upper_bound S Ω D D hSΩ
    (fun d z => gaussianSupportProduct d ∣ Associates.mk z)
    (gaussianSelbergWeight R) (supportPhi N) (supportIncidence N)
    (fun d e => supportNorm N (d ∪ e)) (gaussianSelbergY R) X E
    (fun p hp => gaussian_prime_selberg_divisor_sum hR (hprime p hp) (hcut p hp))
    (fun d hd => gaussianSelbergWeight_abs_le_one hd) hpaircount
    (fun d hd e he => support_closed_lcm_kernel N D (gaussianSieveSupports_downward R) hnorm hd he)
    (fun r hr => support_selberg_weight_transform N D
      (gaussianSieveSupports_downward R) hnorm (gaussianSelbergY R) hr)
  have hdiagonal : (∑ r ∈ D, supportPhi N r * gaussianSelbergY R r ^ 2) =
      1 / gaussianSelbergG R := by
    apply selberg_normalized_diagonal D (supportPhi N) (fun r => (-1 : ℝ) ^ r.card)
    · intro r hr
      exact ne_of_gt (support_phi_pos N r (gaussianSieveSupports_prime_norms R r hr))
    · intro r _
      exact support_mobius_sign_sq r
    · exact ne_of_gt (gaussianSelbergG_pos hR)
  rw [hdiagonal] at hbound
  simpa only [div_eq_mul_inv, one_mul] using hbound

/-- The full logarithmic finite upper sieve with absolute arithmetic constants. -/
theorem gaussian_selberg_log_upper_bound
    (S Ω : Finset GaussianInt) (R : ℕ) (hR : 4 ≤ R) (X E : ℝ) (hX : 0 ≤ X)
    (hSΩ : S ⊆ Ω) (hprime : ∀ p ∈ S, Prime p) (hcut : ∀ p ∈ S, R < q p)
    (hcount : ∀ m : GaussianInt, m ≠ 0 →
      |((Ω.filter fun z => m ∣ z).card : ℝ) - X / (q m : ℝ)| ≤ E) :
    (S.card : ℝ) ≤ 7 * X / Real.log R + 81 * (R : ℝ) ^ 2 * E := by
  have hR1 : 1 ≤ R := by omega
  have hlog : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hmain : X / gaussianSelbergG R ≤ 7 * X / Real.log R := by
    have hden := log_le_gaussianSelbergG R hR
    calc
      _ ≤ X / ((1 / 7 : ℝ) * Real.log R) :=
        div_le_div_of_nonneg_left hX (by positivity) hden
      _ = 7 * X / Real.log R := by ring
  have hE : 0 ≤ E := (abs_nonneg _).trans (hcount 1 one_ne_zero)
  have hcard : ((gaussianSieveSupports R).card : ℝ) ^ 2 ≤ 81 * (R : ℝ) ^ 2 := by
    have hc : ((gaussianSieveSupports R).card : ℝ) ≤ 9 * (R : ℝ) := by
      exact_mod_cast card_gaussianSieveSupports_le R hR1
    nlinarith [show (0 : ℝ) ≤ (gaussianSieveSupports R).card by positivity,
      show (0 : ℝ) ≤ R by positivity]
  exact (gaussian_selberg_upper_bound S Ω R hR1 X E hSΩ hprime hcut hcount).trans
    (add_le_add hmain (mul_le_mul_of_nonneg_right hcard hE))

end

end FreshGaussian
