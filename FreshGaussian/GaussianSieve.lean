import FreshGaussian.SieveAlgebra
import FreshGaussian.PrimeCounts

/-!
# The Gaussian prime-support realization of the finite Selberg algebra

This file uses standard Gaussian integers and their associate classes.  The
finite prime-support model is identified with actual squarefree divisor
classes; norms and common-multiple conditions are transported explicitly.
-/

open scoped BigOperators

namespace FreshGaussian

noncomputable section

attribute [local instance] Classical.decEq

open UniqueFactorizationMonoid

abbrev GaussianClass := Associates GaussianInt

/-- The actual Gaussian class represented by a finite prime support. -/
def gaussianSupportProduct (d : Finset GaussianClass) : GaussianClass := ∏ p ∈ d, p

/-- All entries of a support are actual Gaussian prime classes. -/
def GaussianPrimeSupport (d : Finset GaussianClass) : Prop := ∀ p ∈ d, Prime p

/-- The finite prime support of an actual Gaussian class. -/
noncomputable def gaussianPrimeSupport (a : GaussianClass) : Finset GaussianClass :=
  (normalizedFactors a).toFinset

@[simp] theorem associateQ_zero : associateQ 0 = 0 := q_zero

@[simp] theorem associateQ_eq_zero {a : GaussianClass} : associateQ a = 0 ↔ a = 0 := by
  refine Quotient.inductionOn a (fun z => ?_)
  simp

/-- Divisibility of nonzero classes implies monotonicity of the integer norm. -/
theorem associateQ_le_of_dvd {a b : GaussianClass} (hb : b ≠ 0) (hab : a ∣ b) :
    associateQ a ≤ associateQ b := by
  obtain ⟨c, rfl⟩ := hab
  have hc : c ≠ 0 := right_ne_zero_of_mul hb
  have hcq : 1 ≤ associateQ c := by
    have hne : associateQ c ≠ 0 := associateQ_eq_zero.not.mpr hc
    omega
  rw [associateQ_mul]
  exact Nat.le_mul_of_pos_right _ hcq

/-- Every Gaussian prime class has integer norm at least two. -/
theorem two_le_associateQ_of_prime {p : GaussianClass} (hp : Prime p) :
    2 ≤ associateQ p := by
  obtain ⟨z, rfl⟩ := Associates.mk_surjective p
  exact two_le_q_of_prime (Associates.prime_mk.mp hp)

@[simp] theorem gaussianSupportProduct_empty : gaussianSupportProduct ∅ = 1 := by
  simp [gaussianSupportProduct]

/-- A product of genuine prime classes is nonzero. -/
theorem gaussianSupportProduct_ne_zero {d : Finset GaussianClass}
    (hd : GaussianPrimeSupport d) : gaussianSupportProduct d ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun p hp => (hd p hp).ne_zero)

/-- Normalized factorization recovers a prime support without repetitions. -/
theorem normalizedFactors_gaussianSupportProduct {d : Finset GaussianClass}
    (hd : GaussianPrimeSupport d) : normalizedFactors (gaussianSupportProduct d) = d.val := by
  simpa [gaussianSupportProduct] using
    (normalizedFactors_prod_of_prime (m := d.val) (fun p hp => hd p hp))

/-- Every genuine finite prime support gives a squarefree Gaussian class. -/
theorem gaussianSupportProduct_squarefree {d : Finset GaussianClass}
    (hd : GaussianPrimeSupport d) : Squarefree (gaussianSupportProduct d) := by
  rw [squarefree_iff_nodup_normalizedFactors (gaussianSupportProduct_ne_zero hd),
    normalizedFactors_gaussianSupportProduct hd]
  exact d.nodup

/-- Actual prime supports are recovered from their products. -/
theorem gaussianPrimeSupport_product {d : Finset GaussianClass}
    (hd : GaussianPrimeSupport d) : gaussianPrimeSupport (gaussianSupportProduct d) = d := by
  simp [gaussianPrimeSupport, normalizedFactors_gaussianSupportProduct hd]

/-- The prime support of every class consists of genuine prime classes. -/
theorem gaussianPrimeSupport_prime (a : GaussianClass) :
    GaussianPrimeSupport (gaussianPrimeSupport a) := by
  intro p hp
  exact prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)

/-- The product of the prime support of a squarefree class is the class itself. -/
theorem gaussianSupportProduct_primeSupport {a : GaussianClass} (ha : Squarefree a) :
    gaussianSupportProduct (gaussianPrimeSupport a) = a := by
  have hn := (squarefree_iff_nodup_normalizedFactors ha.ne_zero).mp ha
  have hv : (normalizedFactors a).toFinset.val = normalizedFactors a := by
    exact Multiset.dedup_eq_self.mpr hn
  change (∏ p ∈ (normalizedFactors a).toFinset, p) = a
  simpa only [Finset.prod_eq_multiset_prod, Multiset.map_id', hv] using
    (associated_iff_eq.mp (prod_normalizedFactors ha.ne_zero))

/-- Two actual squarefree support products agree exactly when their supports agree. -/
theorem gaussianSupportProduct_injective {d e : Finset GaussianClass}
    (hd : GaussianPrimeSupport d) (he : GaussianPrimeSupport e) :
    gaussianSupportProduct d = gaussianSupportProduct e ↔ d = e := by
  constructor
  · intro h
    have := congrArg gaussianPrimeSupport h
    simpa [gaussianPrimeSupport_product hd, gaussianPrimeSupport_product he] using this
  · rintro rfl
    rfl

/-- Divisibility of squarefree products is exactly containment of prime supports. -/
theorem gaussianSupportProduct_dvd_iff {d e : Finset GaussianClass}
    (hd : GaussianPrimeSupport d) (he : GaussianPrimeSupport e) :
    gaussianSupportProduct d ∣ gaussianSupportProduct e ↔ d ⊆ e := by
  rw [dvd_iff_normalizedFactors_le_normalizedFactors
    (gaussianSupportProduct_ne_zero hd) (gaussianSupportProduct_ne_zero he),
    normalizedFactors_gaussianSupportProduct hd, normalizedFactors_gaussianSupportProduct he]
  exact Finset.val_le_iff

/-- The support product has precisely the product norm used in the finite algebra. -/
theorem associateQ_gaussianSupportProduct (d : Finset GaussianClass) :
    associateQ (gaussianSupportProduct d) = ∏ p ∈ d, associateQ p := by
  exact map_prod associateQHom (fun p : GaussianClass => p) d

/-- Real norm compatibility with `supportNorm`. -/
theorem supportNorm_gaussian (d : Finset GaussianClass) :
    supportNorm (fun p => (associateQ p : ℝ)) d =
      (associateQ (gaussianSupportProduct d) : ℝ) := by
  rw [associateQ_gaussianSupportProduct]
  simp [supportNorm]

/-- Union of supports gives exactly the common-multiple divisor condition. -/
theorem gaussianSupportProduct_union_dvd_iff {d e : Finset GaussianClass}
    (hd : GaussianPrimeSupport d) (he : GaussianPrimeSupport e) (z : GaussianClass) :
    gaussianSupportProduct (d ∪ e) ∣ z ↔
      gaussianSupportProduct d ∣ z ∧ gaussianSupportProduct e ∣ z := by
  by_cases hz : z = 0
  · simp [hz]
  have hu : GaussianPrimeSupport (d ∪ e) := by
    intro p hp
    exact (Finset.mem_union.mp hp).elim (hd p) (he p)
  rw [dvd_iff_normalizedFactors_le_normalizedFactors
      (gaussianSupportProduct_ne_zero hu) hz,
    dvd_iff_normalizedFactors_le_normalizedFactors
      (gaussianSupportProduct_ne_zero hd) hz,
    dvd_iff_normalizedFactors_le_normalizedFactors
      (gaussianSupportProduct_ne_zero he) hz,
    normalizedFactors_gaussianSupportProduct hu,
    normalizedFactors_gaussianSupportProduct hd,
    normalizedFactors_gaussianSupportProduct he]
  constructor
  · intro h
    exact ⟨(Finset.val_le_iff.mpr Finset.subset_union_left).trans h,
      (Finset.val_le_iff.mpr Finset.subset_union_right).trans h⟩
  · rintro ⟨hdz, hez⟩
    exact (Multiset.le_iff_subset (d ∪ e).nodup).mpr (by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact Multiset.subset_of_le hdz hp
      · exact Multiset.subset_of_le hez hp)

/-- The norm-truncated squarefree divisor population, represented by prime supports. -/
def gaussianSieveSupports (R : ℕ) : Finset (Finset GaussianClass) :=
  (squarefreeAssociateQBall R).image gaussianPrimeSupport

/-- The support truncation contains exactly the genuine squarefree products of bounded norm. -/
@[simp] theorem mem_gaussianSieveSupports {R : ℕ} {d : Finset GaussianClass} :
    d ∈ gaussianSieveSupports R ↔
      GaussianPrimeSupport d ∧ associateQ (gaussianSupportProduct d) ≤ R := by
  constructor
  · intro hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hq, _, hs⟩ := mem_squarefreeAssociateQBall.mp ha
    exact ⟨gaussianPrimeSupport_prime a, by rwa [gaussianSupportProduct_primeSupport hs]⟩
  · rintro ⟨hd, hq⟩
    apply Finset.mem_image.mpr
    refine ⟨gaussianSupportProduct d, ?_, gaussianPrimeSupport_product hd⟩
    exact mem_squarefreeAssociateQBall.mpr
      ⟨hq, gaussianSupportProduct_ne_zero hd, gaussianSupportProduct_squarefree hd⟩

/-- Norm truncation is downward closed under actual divisor containment. -/
theorem gaussianSieveSupports_downward (R : ℕ) :
    ∀ u ∈ gaussianSieveSupports R, ∀ d, d ⊆ u → d ∈ gaussianSieveSupports R := by
  intro u hu d hdu
  obtain ⟨hup, huq⟩ := mem_gaussianSieveSupports.mp hu
  have hdp : GaussianPrimeSupport d := fun p hp => hup p (hdu hp)
  exact mem_gaussianSieveSupports.mpr ⟨hdp,
    (associateQ_le_of_dvd (gaussianSupportProduct_ne_zero hup)
      ((gaussianSupportProduct_dvd_iff hdp hup).mpr hdu)).trans huq⟩

/-- The empty support is present as soon as the norm cutoff includes one. -/
theorem empty_mem_gaussianSieveSupports {R : ℕ} (hR : 1 ≤ R) :
    ∅ ∈ gaussianSieveSupports R := by
  simp only [mem_gaussianSieveSupports, gaussianSupportProduct_empty, associateQ_one]
  exact ⟨by simp [GaussianPrimeSupport], hR⟩

/-- All prime norms in the sieve family are strictly greater than one. -/
theorem gaussianSieveSupports_prime_norms (R : ℕ) :
    ∀ d ∈ gaussianSieveSupports R, ∀ p ∈ d, 1 < (associateQ p : ℝ) := by
  intro d hd p hp
  have hq := two_le_associateQ_of_prime ((mem_gaussianSieveSupports.mp hd).1 p hp)
  exact_mod_cast (show 1 < associateQ p by omega)

/-- The actual support family has the same finite cardinality as the squarefree class population. -/
theorem card_gaussianSieveSupports (R : ℕ) :
    (gaussianSieveSupports R).card = (squarefreeAssociateQBall R).card := by
  apply Finset.card_image_iff.mpr
  intro a ha b hb hab
  have hsa := (mem_squarefreeAssociateQBall.mp ha).2.2
  have hsb := (mem_squarefreeAssociateQBall.mp hb).2.2
  have h := congrArg gaussianSupportProduct hab
  simpa only [gaussianSupportProduct_primeSupport hsa,
    gaussianSupportProduct_primeSupport hsb] using h

/-- The containing square gives the required linear bound on the sieve support size. -/
theorem card_gaussianSieveSupports_le (R : ℕ) (hR : 1 ≤ R) :
    (gaussianSieveSupports R).card ≤ 9 * R := by
  rw [card_gaussianSieveSupports]
  exact card_squarefreeAssociateQBall_le R hR

/-- The Gaussian Selberg denominator, with all divisors and norms now concrete. -/
def gaussianSelbergG (R : ℕ) : ℝ :=
  ∑ r ∈ gaussianSieveSupports R, (supportPhi (fun p => (associateQ p : ℝ)) r)⁻¹

/-- The denominator is positive for every nontrivial norm cutoff. -/
theorem gaussianSelbergG_pos {R : ℕ} (hR : 1 ≤ R) : 0 < gaussianSelbergG R := by
  exact support_normalizing_sum_pos _ _
    ⟨∅, empty_mem_gaussianSieveSupports hR⟩ (gaussianSieveSupports_prime_norms R)

/-- Actual Gaussian norm truncation satisfies the exact Selberg quadratic identity. -/
theorem gaussian_selberg_quadratic_value {R : ℕ} (hR : 1 ≤ R) :
    let N : GaussianClass → ℝ := fun p => (associateQ p : ℝ)
    let D := gaussianSieveSupports R
    let y := fun r => (-1 : ℝ) ^ r.card / (supportPhi N r * gaussianSelbergG R)
    (∑ d ∈ D, ∑ e ∈ D,
      supportSelbergWeight N D y d * supportSelbergWeight N D y e /
        (associateQ (gaussianSupportProduct (d ∪ e)) : ℝ)) = 1 / gaussianSelbergG R := by
  dsimp only
  simp_rw [← supportNorm_gaussian]
  exact support_optimal_quadratic_value_of_prime_norms _ _
    ⟨∅, empty_mem_gaussianSieveSupports hR⟩
    (gaussianSieveSupports_downward R) (gaussianSieveSupports_prime_norms R)

end

end FreshGaussian
