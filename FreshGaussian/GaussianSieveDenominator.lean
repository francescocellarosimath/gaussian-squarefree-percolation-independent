import FreshGaussian.GaussianSieve

/-!
A lower bound for the Gaussian Selberg denominator.  A finite square-times-
squarefree decomposition replaces the infinite Euler-product comparison: the
square factor has uniformly bounded reciprocal norm mass by the elementary
three-quarters budget.
-/

open scoped BigOperators

namespace FreshGaussian

noncomputable section

attribute [local instance] Classical.decEq Classical.propDecidable

/-- Every nonzero Gaussian class has a canonical representative. -/
theorem exists_canonical_mk {a : GaussianClass} (ha : a ≠ 0) :
    ∃ z : GaussianInt, Canonical z ∧ Associates.mk z = a := by
  obtain ⟨w, rfl⟩ := Associates.mk_surjective a
  have hw : w ≠ 0 := by simpa using ha
  obtain ⟨z, hz, hwz⟩ := exists_canonical_associate hw
  exact ⟨z, hz, Associates.mk_eq_mk_iff_associated.mpr hwz.symm⟩

/-- The unique canonical representative, with zero fixed. -/
def canonicalClassRep (a : GaussianClass) : GaussianInt :=
  if ha : a ≠ 0 then Classical.choose (exists_canonical_mk ha) else 0

theorem canonicalClassRep_canonical {a : GaussianClass} (ha : a ≠ 0) :
    Canonical (canonicalClassRep a) := by
  simp only [canonicalClassRep, dite_eq_left ha]
  exact (Classical.choose_spec (exists_canonical_mk ha)).1

theorem mk_canonicalClassRep {a : GaussianClass} (ha : a ≠ 0) :
    Associates.mk (canonicalClassRep a) = a := by
  simp only [canonicalClassRep, dite_eq_left ha]
  exact (Classical.choose_spec (exists_canonical_mk ha)).2

theorem q_canonicalClassRep {a : GaussianClass} (ha : a ≠ 0) :
    q (canonicalClassRep a) = associateQ a := by
  rw [← associateQ_mk, mk_canonicalClassRep ha]

/-- The full finite nonunit reciprocal-square budget on actual classes. -/
theorem finite_associate_nonunit_reciprocal_budget (F : Finset GaussianClass)
    (hzero : ∀ a ∈ F, a ≠ 0) (hone : ∀ a ∈ F, a ≠ 1) :
    (∑ a ∈ F, 1 / (associateQ a : ℝ) ^ 2) ≤ (3 / 4 : ℝ) := by
  have hinj : Set.InjOn canonicalClassRep (F : Set GaussianClass) := by
    intro a ha b hb hab
    have h := congrArg Associates.mk hab
    simpa [mk_canonicalClassRep (hzero a ha), mk_canonicalClassRep (hzero b hb)] using h
  have hsum : (∑ a ∈ F, 1 / (associateQ a : ℝ) ^ 2) =
      ∑ z ∈ F.image canonicalClassRep, 1 / (q z : ℝ) ^ 2 := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl (fun a ha => by rw [q_canonicalClassRep (hzero a ha)])
  rw [hsum]
  apply finite_canonical_nonunit_reciprocal_budget
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact canonicalClassRep_canonical (hzero a ha)
  · intro z hz hu
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    apply hone a ha
    rw [← mk_canonicalClassRep (hzero a ha)]
    exact Associates.mk_eq_one.mpr hu

/-- Including the unit adds exactly one to the uniform reciprocal-square budget. -/
theorem finite_associate_reciprocal_square_le (F : Finset GaussianClass)
    (hzero : ∀ a ∈ F, a ≠ 0) :
    (∑ a ∈ F, 1 / (associateQ a : ℝ) ^ 2) ≤ (7 / 4 : ℝ) := by
  have htail := finite_associate_nonunit_reciprocal_budget (F.erase 1)
    (fun a ha => hzero a (Finset.mem_of_mem_erase ha))
    (fun a ha => (Finset.mem_erase.mp ha).1)
  by_cases h1 : (1 : GaussianClass) ∈ F
  · rw [← Finset.sum_erase_add _ _ h1]
    simp only [associateQ_one, Nat.cast_one, one_pow, div_one]
    linarith
  · have hf : F.erase 1 = F := Finset.erase_eq_of_notMem h1
    rw [hf] at htail
    linarith

/-- The finite population of nonzero Gaussian associate classes. -/
def nonzeroAssociateQBall (R : ℕ) : Finset GaussianClass := (associateQBall R).erase 0

@[simp] theorem mem_nonzeroAssociateQBall {a : GaussianClass} {R : ℕ} :
    a ∈ nonzeroAssociateQBall R ↔ a ≠ 0 ∧ associateQ a ≤ R := by
  simp [nonzeroAssociateQBall]

/-- Choose the square factor in the standard square-times-squarefree decomposition. -/
def gaussianSquarePart (a : GaussianClass) : GaussianClass :=
  Classical.choose (exists_sq_mul_squarefree a)

/-- Choose the squarefree factor in the same decomposition. -/
def gaussianSquarefreePart (a : GaussianClass) : GaussianClass :=
  Classical.choose (Classical.choose_spec (exists_sq_mul_squarefree a))

theorem gaussianSquareParts_spec (a : GaussianClass) :
    gaussianSquarePart a ^ 2 * gaussianSquarefreePart a = a ∧
      Squarefree (gaussianSquarefreePart a) :=
  Classical.choose_spec (Classical.choose_spec (exists_sq_mul_squarefree a))

/-- The factor-pair assignment is injective, because its product is the original class. -/
theorem gaussianSquareParts_injective : Function.Injective
    (fun a => (gaussianSquarePart a, gaussianSquarefreePart a)) := by
  intro a b hab
  calc
    a = gaussianSquarePart a ^ 2 * gaussianSquarefreePart a := (gaussianSquareParts_spec a).1.symm
    _ = gaussianSquarePart b ^ 2 * gaussianSquarefreePart b := by
      have he : gaussianSquarePart a = gaussianSquarePart b := congrArg Prod.fst hab
      have hr : gaussianSquarefreePart a = gaussianSquarefreePart b := congrArg Prod.snd hab
      rw [he, hr]
    _ = b := (gaussianSquareParts_spec b).1

/-- Both selected factors stay below the original norm cutoff. -/
theorem gaussianSquareParts_mem {a : GaussianClass} {R : ℕ}
    (ha : a ∈ nonzeroAssociateQBall R) :
    (gaussianSquarePart a, gaussianSquarefreePart a) ∈
      nonzeroAssociateQBall R ×ˢ squarefreeAssociateQBall R := by
  obtain ⟨ha0, haq⟩ := mem_nonzeroAssociateQBall.mp ha
  obtain ⟨heq, hsf⟩ := gaussianSquareParts_spec a
  have he0 : gaussianSquarePart a ≠ 0 := by
    intro h
    simp [h] at heq
    exact ha0 heq.symm
  have hd0 : gaussianSquarefreePart a ≠ 0 := hsf.ne_zero
  have hedvd : gaussianSquarePart a ∣ a := by
    refine ⟨gaussianSquarePart a * gaussianSquarefreePart a, ?_⟩
    calc
      a = gaussianSquarePart a ^ 2 * gaussianSquarefreePart a := heq.symm
      _ = gaussianSquarePart a * (gaussianSquarePart a * gaussianSquarefreePart a) := by
        rw [pow_two, mul_assoc]
  have hddvd : gaussianSquarefreePart a ∣ a := by
    refine ⟨gaussianSquarePart a ^ 2, ?_⟩
    exact heq.symm.trans (mul_comm _ _)
  exact Finset.mem_product.mpr
    ⟨mem_nonzeroAssociateQBall.mpr ⟨he0, (associateQ_le_of_dvd ha0 hedvd).trans haq⟩,
      mem_squarefreeAssociateQBall.mpr
        ⟨(associateQ_le_of_dvd ha0 hddvd).trans haq, hd0, hsf⟩⟩

@[simp] theorem associateQ_pow (a : GaussianClass) (n : ℕ) :
    associateQ (a ^ n) = associateQ a ^ n := map_pow associateQHom a n

/-- The selected factors split the reciprocal norm exactly. -/
theorem reciprocal_gaussianSquareParts (a : GaussianClass) :
    1 / (associateQ a : ℝ) =
      (1 / (associateQ (gaussianSquarePart a) : ℝ) ^ 2) *
        (1 / (associateQ (gaussianSquarefreePart a) : ℝ)) := by
  conv_lhs => rw [← (gaussianSquareParts_spec a).1]
  rw [associateQ_mul, associateQ_pow, Nat.cast_mul, Nat.cast_pow, one_div_mul_one_div]

/-- Summing the square decomposition gives a genuine finite Gaussian lower bound.
No prime-density or Euler-product result is assumed. -/
theorem gaussian_harmonic_le_squarefree_reciprocal (R : ℕ) :
    (∑ a ∈ nonzeroAssociateQBall R, 1 / (associateQ a : ℝ)) ≤
      (7 / 4 : ℝ) * ∑ r ∈ squarefreeAssociateQBall R, 1 / (associateQ r : ℝ) := by
  let f := fun a => (gaussianSquarePart a, gaussianSquarefreePart a)
  let w : GaussianClass × GaussianClass → ℝ := fun x =>
    (1 / (associateQ x.1 : ℝ) ^ 2) * (1 / (associateQ x.2 : ℝ))
  have hinj : Set.InjOn f (nonzeroAssociateQBall R : Set GaussianClass) :=
    gaussianSquareParts_injective.injOn
  have hsub : (nonzeroAssociateQBall R).image f ⊆
      nonzeroAssociateQBall R ×ˢ squarefreeAssociateQBall R := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact gaussianSquareParts_mem ha
  calc
    _ = ∑ x ∈ (nonzeroAssociateQBall R).image f, w x := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl (fun a _ => reciprocal_gaussianSquareParts a)
    _ ≤ ∑ x ∈ nonzeroAssociateQBall R ×ˢ squarefreeAssociateQBall R, w x := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by dsimp [w]; positivity)
    _ = (∑ a ∈ nonzeroAssociateQBall R, 1 / (associateQ a : ℝ) ^ 2) *
        ∑ r ∈ squarefreeAssociateQBall R, 1 / (associateQ r : ℝ) := by
      rw [Finset.sum_product]
      simp only [w, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right
        (finite_associate_reciprocal_square_le _
          (fun a ha => (mem_nonzeroAssociateQBall.mp ha).1))
      exact Finset.sum_nonneg (fun _ _ => by positivity)

/-- Euler factors are smaller than the corresponding prime norms. -/
theorem supportPhi_le_supportNorm {d : Finset GaussianClass}
    (hd : GaussianPrimeSupport d) :
    supportPhi (fun p => (associateQ p : ℝ)) d ≤
      supportNorm (fun p => (associateQ p : ℝ)) d := by
  apply Finset.prod_le_prod₀
  · intro p hp
    have h := two_le_associateQ_of_prime (hd p hp)
    have : (1 : ℝ) ≤ (associateQ p : ℝ) := by exact_mod_cast (show 1 ≤ associateQ p by omega)
    linarith
  · intro p _
    linarith

/-- The squarefree reciprocal norm sum is bounded by the concrete Selberg denominator. -/
theorem squarefree_reciprocal_le_gaussianSelbergG (R : ℕ) :
    (∑ a ∈ squarefreeAssociateQBall R, 1 / (associateQ a : ℝ)) ≤ gaussianSelbergG R := by
  have hinj : Set.InjOn gaussianPrimeSupport (squarefreeAssociateQBall R : Set GaussianClass) := by
    intro a ha b hb hab
    have hsa := (mem_squarefreeAssociateQBall.mp ha).2.2
    have hsb := (mem_squarefreeAssociateQBall.mp hb).2.2
    have h := congrArg gaussianSupportProduct hab
    simpa only [gaussianSupportProduct_primeSupport hsa,
      gaussianSupportProduct_primeSupport hsb] using h
  unfold gaussianSelbergG gaussianSieveSupports
  rw [Finset.sum_image hinj]
  apply Finset.sum_le_sum
  intro a ha
  have hsa := (mem_squarefreeAssociateQBall.mp ha).2.2
  have hp := gaussianPrimeSupport_prime a
  have hpos : 0 < supportPhi (fun p => (associateQ p : ℝ)) (gaussianPrimeSupport a) := by
    apply support_phi_pos
    intro p hpa
    have hq := two_le_associateQ_of_prime (hp p hpa)
    exact_mod_cast (show 1 < associateQ p by omega)
  rw [← one_div]
  apply one_div_le_one_div_of_le hpos
  calc
    _ ≤ supportNorm (fun p => (associateQ p : ℝ)) (gaussianPrimeSupport a) :=
      supportPhi_le_supportNorm hp
    _ = (associateQ a : ℝ) := by
      rw [supportNorm_gaussian, gaussianSupportProduct_primeSupport hsa]

/-- The finite full Gaussian harmonic sum is controlled by the Selberg denominator. -/
theorem gaussian_harmonic_le_selbergG (R : ℕ) :
    (∑ a ∈ nonzeroAssociateQBall R, 1 / (associateQ a : ℝ)) ≤
      (7 / 4 : ℝ) * gaussianSelbergG R := by
  exact (gaussian_harmonic_le_squarefree_reciprocal R).trans
    (mul_le_mul_of_nonneg_left (squarefree_reciprocal_le_gaussianSelbergG R) (by norm_num))

/-- Canonical representatives inject into the full nonzero associate population. -/
theorem canonical_harmonic_le_associate_harmonic (R : ℕ) :
    (∑ z ∈ canonicalQBall R, 1 / (q z : ℝ)) ≤
      ∑ a ∈ nonzeroAssociateQBall R, 1 / (associateQ a : ℝ) := by
  have hinj : Set.InjOn Associates.mk (canonicalQBall R : Set GaussianInt) := by
    intro z hz w hw hzw
    exact canonical_eq_of_associated (mem_canonicalQBall.mp hz).2
      (mem_canonicalQBall.mp hw).2 (Associates.mk_eq_mk_iff_associated.mp hzw)
  have hsub : (canonicalQBall R).image Associates.mk ⊆ nonzeroAssociateQBall R := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hzq, hzc⟩ := mem_canonicalQBall.mp hz
    exact mem_nonzeroAssociateQBall.mpr ⟨by simpa using hzc.ne_zero, hzq⟩
  calc
    _ = ∑ a ∈ (canonicalQBall R).image Associates.mk, 1 / (associateQ a : ℝ) := by
      rw [Finset.sum_image hinj]
      rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-- The concrete Selberg denominator dominates a fixed positive multiple of every available shell harmonic sum. -/
theorem harmonic_le_gaussianSelbergG (M R : ℕ) (hMR : 2 * M ^ 2 ≤ R) :
    (4 / 7 : ℝ) * (harmonic M : ℝ) ≤ gaussianSelbergG R := by
  have h := (harmonic_le_sum_canonicalQBall_reciprocal M R hMR).trans
    ((canonical_harmonic_le_associate_harmonic R).trans (gaussian_harmonic_le_selbergG R))
  linarith

/-- A finite logarithmic lower bound, with arbitrary shell cutoff. -/
theorem log_shell_le_gaussianSelbergG (M R : ℕ) (hMR : 2 * M ^ 2 ≤ R) :
    (4 / 7 : ℝ) * Real.log (M + 1 : ℕ) ≤ gaussianSelbergG R := by
  exact (mul_le_mul_of_nonneg_left (log_add_one_le_harmonic M) (by norm_num)).trans
    (harmonic_le_gaussianSelbergG M R hMR)

/-- The shell cutoff supplies the logarithmic denominator required by the angular sieve. -/
theorem log_le_gaussianSelbergG (R : ℕ) (hR : 4 ≤ R) :
    (1 / 7 : ℝ) * Real.log R ≤ gaussianSelbergG R := by
  let M := Nat.sqrt (R / 2)
  have hMR : 2 * M ^ 2 ≤ R := by
    have hs : M ^ 2 ≤ R / 2 := Nat.sqrt_le' _
    exact (Nat.mul_le_mul_left 2 hs).trans (Nat.mul_div_le R 2)
  have hupper : R < 2 * (M + 1) ^ 2 := by
    have hs : R / 2 < (M + 1) ^ 2 := Nat.lt_succ_sqrt' _
    have := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).mp hs
    simpa [Nat.mul_comm] using this
  have hlog : Real.log (R : ℝ) ≤ Real.log 2 + 2 * Real.log (M + 1 : ℕ) := by
    have hpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
    have hbound : (R : ℝ) ≤ 2 * (M + 1 : ℕ) ^ 2 := by exact_mod_cast hupper.le
    have h := Real.log_le_log hpos hbound
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
    exact h
  have hlog2 : 2 * Real.log 2 ≤ Real.log (R : ℝ) := by
    have h : Real.log (4 : ℝ) ≤ Real.log (R : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hR)
    have heq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rwa [heq] at h
  have hden := log_shell_le_gaussianSelbergG M R hMR
  linarith

end

end FreshGaussian
