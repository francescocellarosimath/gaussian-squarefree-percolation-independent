import FreshGaussian.PrimeCounts
import FreshGaussian.BlockGeometry
import FreshGaussian.LatticeRegionsCells
import Mathlib.RingTheory.Complex

/-!
Fundamental-cell counting for a translated square. The leading area coefficient
is one, as required for the finite three-quarters prime-square budget.
-/

open Set MeasureTheory Classical
open scoped BigOperators

namespace FreshGaussian

/-- Complex multiplication scales area by the squared complex norm. -/
theorem volume_complex_mul (d : ℂ) (s : Set ℂ) :
    volume ((fun w : ℂ => d * w) '' s) =
      ENNReal.ofReal (Complex.normSq d) * volume s := by
  change volume (((Algebra.lmul ℝ ℂ) d) '' s) = _
  rw [Measure.addHaar_image_linearMap, ← Algebra.norm_apply,
    Algebra.norm_complex_apply, abs_of_nonneg (Complex.normSq_nonneg d)]

/-- A finite population in a rotated and scaled unit lattice is counted by
its disjoint fundamental cells inside an expanded axis-parallel square. -/
theorem card_mul_in_square_area_le (S : Finset GaussianInt) (d a : ℂ) (H : ℝ)
    (hH : 0 ≤ H)
    (hS : ∀ z ∈ S, d * (z : ℂ) ∈ complexRectangle a (a + ⟨H, H⟩)) :
    Complex.normSq d * (S.card : ℝ) ≤ (H + 2 * ‖d‖) ^ 2 := by
  let r := ‖d‖
  let U := ⋃ z ∈ S, gaussianCell z
  have hsub : (fun w : ℂ => d * w) '' U ⊆
      complexRectangle (a - ⟨r, r⟩) (a + ⟨H + r, H + r⟩) := by
    rintro w ⟨v, hv, rfl⟩
    obtain ⟨z, hz, hv⟩ := mem_iUnion₂.mp hv
    have hcenter := hS z hz
    have hdist : ‖d * v - d * (z : ℂ)‖ ≤ r := by
      rw [← mul_sub, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg d)
        (norm_sub_le_one_of_mem_gaussianCell hv)
    have hr := (Complex.abs_re_le_norm (d * v - d * (z : ℂ))).trans hdist
    have hi := (Complex.abs_im_le_norm (d * v - d * (z : ℂ))).trans hdist
    rw [abs_le] at hr hi
    simp only [complexRectangle, mem_ofPred_eq, Complex.add_re, Complex.add_im] at hcenter
    simp only [complexRectangle, mem_ofPred_eq, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im]
    simp only [Complex.sub_re, Complex.sub_im] at hr hi
    constructor
    · linarith [hcenter.1, hr.1]
    constructor
    · linarith [hcenter.2.1, hr.2]
    constructor
    · linarith [hcenter.2.2.1, hi.1]
    · linarith [hcenter.2.2.2, hi.2]
  have hmeasure : volume ((fun w : ℂ => d * w) '' U) ≤
      volume (complexRectangle (a - ⟨r, r⟩) (a + ⟨H + r, H + r⟩)) :=
    measure_mono hsub
  rw [volume_complex_mul, volume_biUnion_gaussianCell, volume_complexRectangle] at hmeasure
  have hr : 0 ≤ r := norm_nonneg d
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im] at hmeasure
  have hwidth : a.re + (H + r) - (a.re - r) = H + 2 * r := by ring
  have hheight : a.im + (H + r) - (a.im - r) = H + 2 * r := by ring
  rw [hwidth, hheight] at hmeasure
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hmeasure
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Complex.normSq_nonneg d),
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity : 0 ≤ H + 2 * r)] at ht
  simpa only [pow_two] using ht

/-- Division by the fundamental area gives the square-lattice estimate. -/
theorem card_mul_in_square_le (S : Finset GaussianInt) (d a : ℂ) (hd : d ≠ 0) (H : ℝ)
    (hH : 0 ≤ H)
    (hS : ∀ z ∈ S, d * (z : ℂ) ∈ complexRectangle a (a + ⟨H, H⟩)) :
    (S.card : ℝ) ≤ H ^ 2 / ‖d‖ ^ 2 + 4 * H / ‖d‖ + 4 := by
  have hr : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have harea := card_mul_in_square_area_le S d a H hH hS
  rw [Complex.normSq_eq_norm_sq] at harea
  calc
    (S.card : ℝ) ≤ (H + 2 * ‖d‖) ^ 2 / ‖d‖ ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by nlinarith [harea])
    _ = H ^ 2 / ‖d‖ ^ 2 + 4 * H / ‖d‖ + 4 := by
      field_simp
      ring

/-- The actual square-divisibility population in any finite set of sites
inside a translated half-open square satisfies the paper's uniform bound. -/
theorem card_sq_dvd_in_rectangle_le (F : Finset GaussianInt) (p : GaussianInt)
    (hp : p ≠ 0) (a : ℂ) (H : ℝ) (hH : 0 ≤ H)
    (hF : ∀ z ∈ F, (z : ℂ) ∈ complexRectangle a (a + ⟨H, H⟩)) :
    ((F.filter fun z => p ^ 2 ∣ z).card : ℝ) ≤
      H ^ 2 / (q p : ℝ) ^ 2 + 4 * H / (q p : ℝ) + 4 := by
  classical
  let T := F.filter fun z => p ^ 2 ∣ z
  let S := T.image fun z => z / p ^ 2
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero _ hp
  have hquot : ∀ z ∈ T, p ^ 2 * (z / p ^ 2) = z := by
    intro z hz
    exact EuclideanDomain.mul_div_cancel' hp2 (Finset.mem_filter.mp hz).2
  have hcard : S.card = T.card := by
    apply Finset.card_image_iff.mpr
    intro z hz w hw heq
    calc
      z = p ^ 2 * (z / p ^ 2) := (hquot z hz).symm
      _ = p ^ 2 * (w / p ^ 2) := congrArg (p ^ 2 * ·) heq
      _ = w := hquot w hw
  have hS : ∀ z ∈ S, ((p ^ 2 : GaussianInt) : ℂ) * (z : ℂ) ∈
      complexRectangle a (a + ⟨H, H⟩) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rw [← map_mul, hquot w hw]
    exact hF w (Finset.mem_filter.mp hw).1
  have hpcast : ((p ^ 2 : GaussianInt) : ℂ) ≠ 0 := by
    exact fun h => hp2 (GaussianInt.toComplex_eq_zero.mp h)
  have hbound := card_mul_in_square_le S ((p ^ 2 : GaussianInt) : ℂ) a hpcast H hH hS
  rw [hcard, complex_norm_sq] at hbound
  exact hbound

/-- The same estimate for the image lattice of any nonzero Gaussian divisor. -/
theorem card_dvd_in_rectangle_area_le (F : Finset GaussianInt) (d : GaussianInt)
    (hd : d ≠ 0) (a : ℂ) (H : ℝ) (hH : 0 ≤ H)
    (hF : ∀ z ∈ F, (z : ℂ) ∈ complexRectangle a (a + ⟨H, H⟩)) :
    (q d : ℝ) * ((F.filter fun z => d ∣ z).card : ℝ) ≤
      (H + 2 * ‖(d : ℂ)‖) ^ 2 := by
  classical
  let T := F.filter fun z => d ∣ z
  let S := T.image fun z => z / d
  have hquot : ∀ z ∈ T, d * (z / d) = z := by
    intro z hz
    exact EuclideanDomain.mul_div_cancel' hd (Finset.mem_filter.mp hz).2
  have hcard : S.card = T.card := by
    apply Finset.card_image_iff.mpr
    intro z hz w hw heq
    calc
      z = d * (z / d) := (hquot z hz).symm
      _ = d * (w / d) := congrArg (d * ·) heq
      _ = w := hquot w hw
  have hS : ∀ z ∈ S, (d : ℂ) * (z : ℂ) ∈
      complexRectangle a (a + ⟨H, H⟩) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rw [← map_mul, hquot w hw]
    exact hF w (Finset.mem_filter.mp hw).1
  have hbound := card_mul_in_square_area_le S (d : ℂ) a H hH hS
  rw [hcard, ← q_cast] at hbound
  exact hbound

/-- The actual finite sites covered by the squares in a finite prime population. -/
noncomputable def primeSquareCover (B P : Finset GaussianInt) : Finset GaussianInt :=
  P.biUnion fun p => B.filter fun z => p ^ 2 ∣ z

@[simp] theorem mem_primeSquareCover {B P : Finset GaussianInt} {z : GaussianInt} :
    z ∈ primeSquareCover B P ↔ z ∈ B ∧ ∃ p ∈ P, p ^ 2 ∣ z := by
  simp only [primeSquareCover, Finset.mem_biUnion, Finset.mem_filter]
  tauto

/-- The finite small-prime cover estimate, with the exact leading density
coefficient `3/4`, uniformly over the translated square. -/
theorem card_small_prime_sq_cover_le (B P : Finset GaussianInt) (a : ℂ) (H : ℝ)
    (hH : 0 ≤ H)
    (hB : ∀ z ∈ B, (z : ℂ) ∈ complexRectangle a (a + ⟨H, H⟩))
    (hcanonical : ∀ p ∈ P, Canonical p) (hprime : ∀ p ∈ P, Prime p)
    (R : ℕ) (hbound : ∀ p ∈ P, q p ≤ R) :
    ((primeSquareCover B P).card : ℝ) ≤
      (3 / 4 : ℝ) * H ^ 2 + 4 * H * (2 + Real.log (R : ℝ)) + 4 * (P.card : ℝ) := by
  have hcard : (primeSquareCover B P).card ≤ ∑ p ∈ P, (B.filter fun z => p ^ 2 ∣ z).card :=
    Finset.card_biUnion_le
  have hcard' : ((primeSquareCover B P).card : ℝ) ≤
      ∑ p ∈ P, ((B.filter fun z => p ^ 2 ∣ z).card : ℝ) := by exact_mod_cast hcard
  have hsum : (∑ p ∈ P, ((B.filter fun z => p ^ 2 ∣ z).card : ℝ)) ≤
      ∑ p ∈ P, (H ^ 2 / (q p : ℝ) ^ 2 + 4 * H / (q p : ℝ) + 4) := by
    apply Finset.sum_le_sum
    intro p hp
    exact card_sq_dvd_in_rectangle_le B p (hprime p hp).ne_zero a H hH hB
  have heq : (∑ p ∈ P, (H ^ 2 / (q p : ℝ) ^ 2 + 4 * H / (q p : ℝ) + 4)) =
      H ^ 2 * (∑ p ∈ P, 1 / (q p : ℝ) ^ 2) +
        4 * H * (∑ p ∈ P, 1 / (q p : ℝ)) + 4 * (P.card : ℝ) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum, div_eq_mul_inv, one_mul,
      Finset.sum_const, nsmul_eq_mul]
    ring
  rw [heq] at hsum
  have hdensity := mul_le_mul_of_nonneg_left
    (finite_canonical_prime_reciprocal_budget P hcanonical hprime) (sq_nonneg H)
  have hharmonic := mul_le_mul_of_nonneg_left
    (finite_canonical_reciprocal_two_add_log_le P R hcanonical hbound)
    (by positivity : 0 ≤ 4 * H)
  nlinarith

/-- Every actual centered block is contained in its defining half-open square. -/
theorem blockSites_subset_complexRectangle (H : ℕ) (a : LatticeVertex) :
    ∀ z ∈ blockSites H a, (z : ℂ) ∈
      complexRectangle ⟨blockLower H a.1, blockLower H a.2⟩
        (⟨blockLower H a.1, blockLower H a.2⟩ + ⟨(H : ℝ), (H : ℝ)⟩) := by
  intro z hz
  obtain ⟨hx₁, hx₂, hy₁, hy₂⟩ := (mem_blockSites H a z).mp hz
  simp only [complexRectangle, mem_ofPred_eq, Complex.add_re, Complex.add_im,
    ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
  exact ⟨by exact_mod_cast hx₁, by exact_mod_cast hx₂,
    by exact_mod_cast hy₁, by exact_mod_cast hy₂⟩

/-- The uniform small-prime budget for every actual block. -/
theorem card_block_small_prime_sq_cover_le (H R : ℕ) (a : LatticeVertex) :
    ((primeSquareCover (blockSites H a) (canonicalPrimesLE R)).card : ℝ) ≤
      (3 / 4 : ℝ) * (H : ℝ) ^ 2 +
        4 * (H : ℝ) * (2 + Real.log (R : ℝ)) +
        4 * ((canonicalPrimesLE R).card : ℝ) := by
  apply card_small_prime_sq_cover_le (blockSites H a) (canonicalPrimesLE R)
    ⟨blockLower H a.1, blockLower H a.2⟩ (H : ℝ) (by positivity)
    (blockSites_subset_complexRectangle H a)
  · intro p hp
    exact (mem_canonicalPrimesLE.mp hp).2.1
  · intro p hp
    exact (mem_canonicalPrimesLE.mp hp).2.2
  · intro p hp
    exact (mem_canonicalPrimesLE.mp hp).1

/-- The finite small-prime budget at arbitrary block and norm cutoffs. -/
noncomputable def blockSmallPrimeBudget (H R : ℕ) : ℝ :=
  (3 / 4 : ℝ) * (H : ℝ) ^ 2 + 4 * (H : ℝ) * (2 + Real.log (R : ℝ)) +
    4 * ((canonicalPrimesLE R).card : ℝ)

/-- The cutoff in the final boundary argument. -/
def smallPrimeCutoff (H : ℕ) : ℕ := 16 * H ^ 2

noncomputable def smallPrimeBudget (H : ℕ) : ℝ :=
  blockSmallPrimeBudget H (smallPrimeCutoff H)

/-- The actual cover estimate for a finite union of blocks. -/
theorem card_blocks_small_prime_sq_cover_le (H R : ℕ) (A : Finset LatticeVertex) :
    ((primeSquareCover (A.biUnion (blockSites H)) (canonicalPrimesLE R)).card : ℝ) ≤
      (A.card : ℝ) * blockSmallPrimeBudget H R := by
  have heq : primeSquareCover (A.biUnion (blockSites H)) (canonicalPrimesLE R) =
      A.biUnion fun a => primeSquareCover (blockSites H a) (canonicalPrimesLE R) := by
    ext z
    simp only [mem_primeSquareCover, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨a, ha, hz⟩, p, hp, hd⟩
      exact ⟨a, ha, hz, p, hp, hd⟩
    · rintro ⟨a, ha, hz, p, hp, hd⟩
      exact ⟨⟨a, ha, hz⟩, p, hp, hd⟩
  rw [heq]
  have hc : (A.biUnion fun a => primeSquareCover (blockSites H a) (canonicalPrimesLE R)).card ≤
      ∑ a ∈ A, (primeSquareCover (blockSites H a) (canonicalPrimesLE R)).card :=
    Finset.card_biUnion_le
  have hc' : ((A.biUnion fun a => primeSquareCover (blockSites H a) (canonicalPrimesLE R)).card : ℝ) ≤
      ∑ a ∈ A, ((primeSquareCover (blockSites H a) (canonicalPrimesLE R)).card : ℝ) := by
    exact_mod_cast hc
  calc
    _ ≤ ∑ a ∈ A, ((primeSquareCover (blockSites H a) (canonicalPrimesLE R)).card : ℝ) := hc'
    _ ≤ ∑ _a ∈ A, blockSmallPrimeBudget H R :=
      Finset.sum_le_sum fun a _ => card_block_small_prime_sq_cover_le H R a
    _ = (A.card : ℝ) * blockSmallPrimeBudget H R := by simp

/-- Algebraic specialization of an actual global prime count to the small-prime
budget. This bridge does not assert a prime count; its final input is supplied by
the angular sieve. -/
theorem smallPrimeBudget_div_sq_le_of_prime_count (H : ℕ) (hH : 0 < H) (CP : ℝ)
    (hcount : ((canonicalPrimesLE (smallPrimeCutoff H)).card : ℝ) ≤
      CP * (smallPrimeCutoff H : ℝ) / Real.log (smallPrimeCutoff H : ℝ)) :
    smallPrimeBudget H / (H : ℝ) ^ 2 ≤
      (3 / 4 : ℝ) + 4 * (2 + Real.log (smallPrimeCutoff H : ℝ)) / (H : ℝ) +
        64 * CP / Real.log (smallPrimeCutoff H : ℝ) := by
  have hHr : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hQ : (smallPrimeCutoff H : ℝ) = 16 * (H : ℝ) ^ 2 := by
    simp only [smallPrimeCutoff, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  have hlarge : 1 < (smallPrimeCutoff H : ℝ) := by
    have hOne : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    rw [hQ]
    nlinarith
  have hlog : Real.log (smallPrimeCutoff H : ℝ) ≠ 0 := (Real.log_pos hlarge).ne'
  apply (div_le_iff₀ (sq_pos_of_pos hHr)).mpr
  have hcount' := mul_le_mul_of_nonneg_left hcount (by norm_num : (0 : ℝ) ≤ 4)
  rw [hQ] at hcount'
  have heq : ((3 / 4 : ℝ) +
      4 * (2 + Real.log (smallPrimeCutoff H : ℝ)) / (H : ℝ) +
      64 * CP / Real.log (smallPrimeCutoff H : ℝ)) * (H : ℝ) ^ 2 =
      (3 / 4 : ℝ) * (H : ℝ) ^ 2 + 4 * (H : ℝ) * (2 + Real.log (smallPrimeCutoff H : ℝ)) +
      4 * (CP * (16 * (H : ℝ) ^ 2) / Real.log (smallPrimeCutoff H : ℝ)) := by
    field_simp
    ring
  rw [heq]
  unfold smallPrimeBudget blockSmallPrimeBudget
  rw [hQ]
  linarith

end FreshGaussian
