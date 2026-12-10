import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
The finite algebra and counting part of the Selberg upper sieve.

The statements below separate finite linear algebra from arithmetic.  The
`finite_gram_identity` is unconditional.  Its `selberg_diagonalization`
corollary takes the common-divisor kernel identity as an explicit hypothesis.
The final lemmas also prove that identity in the finite prime-support model.
No assertion about Gaussian lattice counting is used or made here.
-/

namespace FreshGaussian

open scoped BigOperators

section FiniteAlgebra

variable {ι κ : Type*}

/-- Expanding a square of a finite sum gives the corresponding double sum. -/
theorem finite_sum_sq (D : Finset ι) (a : ι → ℝ) :
    (∑ d ∈ D, a d) ^ 2 = ∑ d ∈ D, ∑ e ∈ D, a d * a e := by
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]

/-- The exact diagonalization of a finite Gram kernel. -/
theorem finite_gram_identity (D : Finset ι) (R : Finset κ)
    (a : ι → ℝ) (c : κ → ℝ) (b : κ → ι → ℝ) :
    (∑ d ∈ D, ∑ e ∈ D,
      a d * a e * (∑ r ∈ R, c r * b r d * b r e)) =
      ∑ r ∈ R, c r * (∑ d ∈ D, a d * b r d) ^ 2 := by
  calc
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ r ∈ R,
        c r * (a d * b r d) * (a e * b r e) := by
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = ∑ d ∈ D, ∑ r ∈ R, ∑ e ∈ D,
        c r * (a d * b r d) * (a e * b r e) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
    _ = ∑ r ∈ R, ∑ d ∈ D, ∑ e ∈ D,
        c r * (a d * b r d) * (a e * b r e) := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [finite_sum_sq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring

/-- A finite left inverse remains a left inverse when applied to a vector.
This is the sum-interchange step in finite divisor inversion. -/
theorem finite_left_inverse_apply [DecidableEq κ]
    (D : Finset ι) (R : Finset κ) (A : κ → ι → ℝ) (B : ι → κ → ℝ)
    (hAB : ∀ r ∈ R, ∀ u ∈ R,
      (∑ d ∈ D, A r d * B d u) = if r = u then 1 else 0)
    (y : κ → ℝ) {r : κ} (hr : r ∈ R) :
    (∑ d ∈ D, A r d * (∑ u ∈ R, B d u * y u)) = y r := by
  calc
    _ = ∑ d ∈ D, ∑ u ∈ R, (A r d * B d u) * y u := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = ∑ u ∈ R, (∑ d ∈ D, A r d * B d u) * y u := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_mul]
    _ = ∑ u ∈ R, (if r = u then 1 else 0) * y u := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [hAB r hr u hu]
    _ = y r := by simp [hr]

/-- Common-divisor kernel diagonalization, with arithmetic input visible.
Here `b r d` is normally `1 / N d` when `r ∣ d`, and zero otherwise. -/
theorem selberg_diagonalization (D : Finset ι) (R : Finset κ)
    (weight : ι → ℝ) (phi : κ → ℝ) (b : κ → ι → ℝ)
    (lcmNorm : ι → ι → ℝ)
    (hkernel : ∀ d ∈ D, ∀ e ∈ D,
      (lcmNorm d e)⁻¹ = ∑ r ∈ R, phi r * b r d * b r e) :
    (∑ d ∈ D, ∑ e ∈ D, weight d * weight e / lcmNorm d e) =
      ∑ r ∈ R, phi r * (∑ d ∈ D, weight d * b r d) ^ 2 := by
  calc
    _ = ∑ d ∈ D, ∑ e ∈ D,
        weight d * weight e * (∑ r ∈ R, phi r * b r d * b r e) := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      rw [div_eq_mul_inv, hkernel d hd e he]
    _ = _ := finite_gram_identity D R weight phi b

/-- Substituting the inverse transform in the diagonalized quadratic form. -/
theorem selberg_diagonalization_of_transform (D : Finset ι) (R : Finset κ)
    (weight : ι → ℝ) (phi : κ → ℝ) (b : κ → ι → ℝ)
    (lcmNorm : ι → ι → ℝ) (y : κ → ℝ)
    (hkernel : ∀ d ∈ D, ∀ e ∈ D,
      (lcmNorm d e)⁻¹ = ∑ r ∈ R, phi r * b r d * b r e)
    (htransform : ∀ r ∈ R, (∑ d ∈ D, weight d * b r d) = y r) :
    (∑ d ∈ D, ∑ e ∈ D, weight d * weight e / lcmNorm d e) =
      ∑ r ∈ R, phi r * y r ^ 2 := by
  rw [selberg_diagonalization D R weight phi b lcmNorm hkernel]
  apply Finset.sum_congr rfl
  intro r hr
  rw [htransform r hr]

/-- The last normalization in the paper: the optimal diagonal value is `1/G`.
Only nonvanishing of `phi` and the normalizing sum is required. -/
theorem selberg_normalized_diagonal (R : Finset κ) (phi mu : κ → ℝ)
    (hphi : ∀ r ∈ R, phi r ≠ 0) (hmu : ∀ r ∈ R, mu r ^ 2 = 1)
    (hG : (∑ r ∈ R, (phi r)⁻¹) ≠ 0) :
    (∑ r ∈ R, phi r *
      (mu r / (phi r * (∑ u ∈ R, (phi u)⁻¹))) ^ 2) =
      1 / (∑ r ∈ R, (phi r)⁻¹) := by
  let G := ∑ r ∈ R, (phi r)⁻¹
  have hG' : G ≠ 0 := hG
  change (∑ r ∈ R, phi r * (mu r / (phi r * G)) ^ 2) = 1 / G
  calc
    _ = ∑ r ∈ R, (phi r)⁻¹ / G ^ 2 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [div_pow, mul_pow, hmu r hr]
      field_simp [hphi r hr, hG']
    _ = G / G ^ 2 := by rw [← Finset.sum_div]
    _ = 1 / G := by field_simp [hG']

end FiniteAlgebra

section FiniteCounting

variable {α ι κ : Type*}

/-- Any real function equal to one on the objects being counted gives a
nonnegative square majorant on a larger finite population. -/
theorem count_le_sum_sq (S Ω : Finset α) (hSΩ : S ⊆ Ω) (f : α → ℝ)
    (hf : ∀ z ∈ S, f z = 1) :
    (S.card : ℝ) ≤ ∑ z ∈ Ω, f z ^ 2 := by
  calc
    (S.card : ℝ) = ∑ z ∈ S, f z ^ 2 := by
      symm
      calc
        _ = ∑ _z ∈ S, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro z hz
          rw [hf z hz, one_pow]
        _ = _ := by simp
    _ ≤ ∑ z ∈ Ω, f z ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hSΩ (fun _ _ _ => sq_nonneg _)

/-- The square majorant applies to divisor weights once the divisor sum at
all objects of interest is one. -/
theorem sieve_square_majorant (S Ω : Finset α) (D : Finset ι)
    (hSΩ : S ⊆ Ω) (divides : ι → α → Prop) [DecidableRel divides]
    (weight : ι → ℝ)
    (hprime : ∀ z ∈ S, (∑ d ∈ D, if divides d z then weight d else 0) = 1) :
    (S.card : ℝ) ≤
      ∑ z ∈ Ω, (∑ d ∈ D, if divides d z then weight d else 0) ^ 2 := by
  exact count_le_sum_sq S Ω hSΩ _ hprime

/-- Expanding and reversing the square majorant gives exactly the number
of common multiples in each pair of divisor classes. -/
theorem sum_sieve_square_eq_common_multiple_counts
    (Ω : Finset α) (D : Finset ι)
    (divides : ι → α → Prop) [DecidableRel divides] (weight : ι → ℝ) :
    (∑ z ∈ Ω, (∑ d ∈ D, if divides d z then weight d else 0) ^ 2) =
      ∑ d ∈ D, ∑ e ∈ D, weight d * weight e *
        ((Ω.filter fun z => divides d z ∧ divides e z).card : ℝ) := by
  classical
  let b : α → ι → ℝ := fun z d => if divides d z then 1 else 0
  have h := finite_gram_identity D Ω weight (fun _ => 1) b
  have hs : ∀ z d, weight d * b z d = if divides d z then weight d else 0 := by
    intro z d
    simp only [b]
    split_ifs <;> simp
  have hc : ∀ d e, (∑ z ∈ Ω, (1 : ℝ) * b z d * b z e) =
      ((Ω.filter fun z => divides d z ∧ divides e z).card : ℝ) := by
    intro d e
    have hp : ∀ z, (1 : ℝ) * b z d * b z e =
        if divides d z ∧ divides e z then 1 else 0 := by
      intro z
      by_cases hd : divides d z <;> by_cases he : divides e z <;> simp [b, hd, he]
    simp_rw [hp]
    simp
  simp_rw [hc, hs, one_mul] at h
  exact h.symm

/-- A uniform pair-counting error contributes at most `card D ^ 2 * E`
when every sieve weight has absolute value at most one. -/
theorem sieve_quadratic_error_bound (D : Finset ι) (weight : ι → ℝ)
    (error : ι → ι → ℝ) (E : ℝ)
    (hw : ∀ d ∈ D, |weight d| ≤ 1)
    (he : ∀ d ∈ D, ∀ e ∈ D, |error d e| ≤ E) :
    |∑ d ∈ D, ∑ e ∈ D, weight d * weight e * error d e| ≤
      (D.card : ℝ) ^ 2 * E := by
  calc
    _ ≤ ∑ d ∈ D, |∑ e ∈ D, weight d * weight e * error d e| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ D, ∑ _ ∈ D, E := by
      apply Finset.sum_le_sum
      intro d hd
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      apply Finset.sum_le_sum
      intro e heD
      rw [abs_mul, abs_mul]
      calc
        |weight d| * |weight e| * |error d e| ≤ 1 * 1 * E := by
          exact mul_le_mul (mul_le_mul (hw d hd) (hw e heD) (abs_nonneg _) (by norm_num))
            (he d hd e heD) (abs_nonneg _) (by norm_num)
        _ = E := by ring
    _ = (D.card : ℝ) ^ 2 * E := by simp [pow_two, mul_assoc]

/-- A complete finite upper sieve from a common-multiple counting estimate,
a common-divisor kernel, and a specified divisor transform.  All geometric
and arithmetic inputs remain explicit hypotheses. -/
theorem finite_selberg_upper_bound
    (S Ω : Finset α) (D : Finset ι) (R : Finset κ)
    (hSΩ : S ⊆ Ω) (divides : ι → α → Prop) [DecidableRel divides]
    (weight : ι → ℝ) (phi : κ → ℝ) (b : κ → ι → ℝ)
    (lcmNorm : ι → ι → ℝ) (y : κ → ℝ) (X E : ℝ)
    (hprime : ∀ z ∈ S, (∑ d ∈ D, if divides d z then weight d else 0) = 1)
    (hw : ∀ d ∈ D, |weight d| ≤ 1)
    (hcount : ∀ d ∈ D, ∀ e ∈ D,
      |((Ω.filter fun z => divides d z ∧ divides e z).card : ℝ) -
        X / lcmNorm d e| ≤ E)
    (hkernel : ∀ d ∈ D, ∀ e ∈ D,
      (lcmNorm d e)⁻¹ = ∑ r ∈ R, phi r * b r d * b r e)
    (htransform : ∀ r ∈ R, (∑ d ∈ D, weight d * b r d) = y r) :
    (S.card : ℝ) ≤ X * (∑ r ∈ R, phi r * y r ^ 2) + (D.card : ℝ) ^ 2 * E := by
  let C : ι → ι → ℝ := fun d e =>
    ((Ω.filter fun z => divides d z ∧ divides e z).card : ℝ)
  have hsplit :
      (∑ d ∈ D, ∑ e ∈ D, weight d * weight e * C d e) =
        X * (∑ d ∈ D, ∑ e ∈ D, weight d * weight e / lcmNorm d e) +
          ∑ d ∈ D, ∑ e ∈ D,
            weight d * weight e * (C d e - X / lcmNorm d e) := by
    calc
      _ = ∑ d ∈ D, ∑ e ∈ D,
          (X * (weight d * weight e / lcmNorm d e) +
            weight d * weight e * (C d e - X / lcmNorm d e)) := by
        apply Finset.sum_congr rfl
        intro d _
        apply Finset.sum_congr rfl
        intro e _
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have herr := sieve_quadratic_error_bound D weight
    (fun d e => C d e - X / lcmNorm d e) E hw hcount
  have hquad := selberg_diagonalization_of_transform
    D R weight phi b lcmNorm y hkernel htransform
  calc
    (S.card : ℝ) ≤
        ∑ z ∈ Ω, (∑ d ∈ D, if divides d z then weight d else 0) ^ 2 :=
      sieve_square_majorant S Ω D hSΩ divides weight hprime
    _ = ∑ d ∈ D, ∑ e ∈ D, weight d * weight e * C d e :=
      sum_sieve_square_eq_common_multiple_counts Ω D divides weight
    _ = X * (∑ r ∈ R, phi r * y r ^ 2) +
        ∑ d ∈ D, ∑ e ∈ D,
          weight d * weight e * (C d e - X / lcmNorm d e) := by
      rw [hsplit, hquad]
    _ ≤ _ := add_le_add le_rfl ((le_abs_self _).trans herr)

end FiniteCounting

section AssociatesMajorant

attribute [local instance] Classical.propDecidable

variable {M : Type*} [CommMonoidWithZero M] [IsCancelMulZero M]

/-- A prime associate class outside the divisor support has only the unit
class as a supported divisor. -/
theorem associates_prime_divisor_sum
    (D : Finset (Associates M)) (weight : Associates M → ℝ)
    (h1 : (1 : Associates M) ∈ D) (hw1 : weight 1 = 1)
    {p : Associates M} (hp : Prime p) (hpD : p ∉ D) :
    (∑ d ∈ D, if d ∣ p then weight d else 0) = 1 := by
  classical
  rw [Finset.sum_eq_single (1 : Associates M)]
  · simp [hw1]
  · intro d hd hd1
    have hndvd : ¬ d ∣ p := by
      intro hdp
      rcases hp.irreducible.dvd_iff.mp hdp with hu | ha
      · exact hd1 ((Associates.isUnit_iff_eq_one d).mp hu)
      · have hpd : p = d := associated_iff_eq.mp ha
        exact hpD (hpd.symm ▸ hd)
    simp [hndvd]
  · intro h
    exact (h h1).elim

/-- The finite square majorant for primes stated directly on associate
classes.  Exclusion from `D` is the exact consequence needed from a norm
cutoff below the prime's norm. -/
theorem associates_prime_square_majorant
    (S Ω D : Finset (Associates M)) (weight : Associates M → ℝ)
    (hSΩ : S ⊆ Ω) (h1 : (1 : Associates M) ∈ D) (hw1 : weight 1 = 1)
    (hprime : ∀ p ∈ S, Prime p) (hexclude : ∀ p ∈ S, p ∉ D) :
    (S.card : ℝ) ≤
      ∑ z ∈ Ω, (∑ d ∈ D, if d ∣ z then weight d else 0) ^ 2 := by
  classical
  apply sieve_square_majorant S Ω D hSΩ (fun d z => d ∣ z) weight
  intro p hp
  exact associates_prime_divisor_sum D weight h1 hw1 (hprime p hp) (hexclude p hp)

/-- The same square majorant on actual Gaussian associate classes. -/
theorem gaussian_prime_square_majorant
    (S Ω D : Finset (Associates GaussianInt)) (weight : Associates GaussianInt → ℝ)
    (hSΩ : S ⊆ Ω) (h1 : (1 : Associates GaussianInt) ∈ D) (hw1 : weight 1 = 1)
    (hprime : ∀ p ∈ S, Prime p) (hexclude : ∀ p ∈ S, p ∉ D) :
    (S.card : ℝ) ≤
      ∑ z ∈ Ω, (∑ d ∈ D, if d ∣ z then weight d else 0) ^ 2 := by
  classical
  exact associates_prime_square_majorant S Ω D weight hSΩ h1 hw1 hprime hexclude

end AssociatesMajorant

section PrimeSupports

variable {π : Type*} [DecidableEq π]

/-- Alternating subset sums vanish away from the empty prime support. -/
theorem support_alternating_sum (s : Finset π) :
    (∑ d ∈ s.powerset, (-1 : ℝ) ^ d.card) = if s = ∅ then 1 else 0 := by
  calc
    _ = ∏ _p ∈ s, (1 + (-1 : ℝ)) := by
      simpa [Finset.prod_const] using
        (Finset.prod_one_add (f := fun _p : π => (-1 : ℝ)) s).symm
    _ = _ := by by_cases hs : s = ∅ <;> simp [hs]

/-- Complementing divisors inside `u` turns an interval of the divisor
lattice into the powerset of `u \ r`. -/
theorem support_mobius_coefficient (r u : Finset π) :
    (∑ d ∈ u.powerset, if r ⊆ d then (-1 : ℝ) ^ (u \ d).card else 0) =
      if r = u then 1 else 0 := by
  by_cases hru : r ⊆ u
  · have hbij :
        (∑ d ∈ u.powerset.filter (fun d => r ⊆ d), (-1 : ℝ) ^ (u \ d).card) =
          ∑ b ∈ (u \ r).powerset, (-1 : ℝ) ^ b.card := by
      apply Finset.sum_nbij' (fun d => u \ d) (fun b => u \ b)
      · intro d hd
        obtain ⟨_, hrd⟩ := Finset.mem_filter.mp hd
        apply Finset.mem_powerset.mpr
        intro p hp
        obtain ⟨hpu, hpnd⟩ := Finset.mem_sdiff.mp hp
        exact Finset.mem_sdiff.mpr ⟨hpu, fun hpr => hpnd (hrd hpr)⟩
      · intro b hb
        have hbs := Finset.mem_powerset.mp hb
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
        intro p hpr
        exact Finset.mem_sdiff.mpr ⟨hru hpr,
          fun hpb => (Finset.mem_sdiff.mp (hbs hpb)).2 hpr⟩
      · intro d hd
        exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hd).1)
      · intro b hb
        exact Finset.sdiff_sdiff_eq_self ((Finset.mem_powerset.mp hb).trans Finset.sdiff_subset)
      · intro d _
        rfl
    rw [← Finset.sum_filter, hbij, support_alternating_sum]
    by_cases hEq : r = u
    · simp [hEq]
    · have hne : u \ r ≠ ∅ := by
        intro h
        exact hEq (Finset.Subset.antisymm hru (Finset.sdiff_eq_empty_iff_subset.mp h))
      simp [hne, hEq]
  · have hne : r ≠ u := fun h => hru (h ▸ Finset.Subset.refl _)
    rw [ite_eq_right hne]
    apply Finset.sum_eq_zero
    intro d hd
    have hrd : ¬ r ⊆ d := fun h => hru (h.trans (Finset.mem_powerset.mp hd))
    simp [hrd]

/-- Zeta matrix of finite squarefree supports. -/
def supportZeta (r d : Finset π) : ℝ := if r ⊆ d then 1 else 0

/-- Möbius matrix of finite squarefree supports. -/
def supportMobius (d u : Finset π) : ℝ :=
  if d ⊆ u then (-1 : ℝ) ^ (u \ d).card else 0

/-- Exact inverse coefficients for any finite downward-closed collection
of squarefree supports, including norm-truncated collections. -/
theorem support_zeta_mul_mobius
    (D : Finset (Finset π))
    (hclosed : ∀ u ∈ D, ∀ d, d ⊆ u → d ∈ D)
    (r u : Finset π) (hu : u ∈ D) :
    (∑ d ∈ D, supportZeta r d * supportMobius d u) = if r = u then 1 else 0 := by
  have hf : D.filter (fun d => d ⊆ u) = u.powerset := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨hclosed u hu d h, h⟩⟩
  calc
    _ = ∑ d ∈ D, if d ⊆ u then
        (if r ⊆ d then (-1 : ℝ) ^ (u \ d).card else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d ⊆ u <;> by_cases hr : r ⊆ d <;>
        simp [supportZeta, supportMobius, hd, hr]
    _ = ∑ d ∈ D.filter (fun d => d ⊆ u),
        if r ⊆ d then (-1 : ℝ) ^ (u \ d).card else 0 := by rw [Finset.sum_filter]
    _ = _ := by rw [hf, support_mobius_coefficient]

/-- Finite Möbius inversion on downward-closed squarefree supports. -/
theorem support_mobius_inversion (D : Finset (Finset π))
    (hclosed : ∀ u ∈ D, ∀ d, d ⊆ u → d ∈ D)
    (y : Finset π → ℝ) {r : Finset π} (hr : r ∈ D) :
    (∑ d ∈ D, supportZeta r d * (∑ u ∈ D, supportMobius d u * y u)) = y r := by
  apply finite_left_inverse_apply D D supportZeta supportMobius _ y hr
  intro r _ u hu
  exact support_zeta_mul_mobius D hclosed r u hu

/-- On squarefree prime supports, the norm is the product of prime norms. -/
def supportNorm (N : π → ℝ) (d : Finset π) : ℝ := ∏ p ∈ d, N p

/-- Euler's factor on a squarefree support. -/
def supportPhi (N : π → ℝ) (d : Finset π) : ℝ := ∏ p ∈ d, (N p - 1)

omit [DecidableEq π] in
/-- The divisor sum of Euler factors is the norm; this is precisely the
product of `1 + (N p - 1)` over a squarefree support. -/
theorem support_divisor_phi_sum (N : π → ℝ) (s : Finset π) :
    (∑ r ∈ s.powerset, supportPhi N r) = supportNorm N s := by
  simpa [supportPhi, supportNorm] using
    (Finset.prod_one_add (f := fun p => N p - 1) s).symm

/-- The product formula for gcd and lcm in the squarefree support model. -/
theorem support_norm_union_inter (N : π → ℝ) (d e : Finset π) :
    supportNorm N (d ∪ e) * supportNorm N (d ∩ e) =
      supportNorm N d * supportNorm N e := by
  exact Finset.prod_union_inter

/-- The common-divisor identity for squarefree supports. -/
theorem support_gcd_phi_sum (N : π → ℝ) (d e : Finset π) :
    (∑ r ∈ (d ∩ e).powerset, supportPhi N r) = supportNorm N (d ∩ e) :=
  support_divisor_phi_sum N (d ∩ e)

/-- A divisor sum over an ambient support can be restricted to the common
prime support without introducing or dropping any common divisor. -/
theorem support_common_divisor_sum (N : π → ℝ) (P d e : Finset π)
    (hd : d ⊆ P) :
    (∑ r ∈ P.powerset, if r ⊆ d ∧ r ⊆ e then supportPhi N r else 0) =
      supportNorm N (d ∩ e) := by
  have hf : P.powerset.filter (fun r => r ⊆ d ∧ r ⊆ e) = (d ∩ e).powerset := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h.1.trans hd, h⟩
  rw [← Finset.sum_filter, hf]
  exact support_gcd_phi_sum N d e

/-- The normalized incidence matrix of squarefree prime supports. -/
noncomputable def supportIncidence (N : π → ℝ) (r d : Finset π) : ℝ :=
  if r ⊆ d then (supportNorm N d)⁻¹ else 0

/-- The actual common-divisor kernel identity, proved in the squarefree
prime-support model.  The Gaussian application requires identification of
squarefree associate classes with their finite prime supports. -/
theorem support_lcm_kernel (N : π → ℝ) (P d e : Finset π)
    (hN : ∀ p ∈ P, N p ≠ 0) (hd : d ⊆ P) (he : e ⊆ P) :
    (supportNorm N (d ∪ e))⁻¹ =
      ∑ r ∈ P.powerset,
        supportPhi N r * supportIncidence N r d * supportIncidence N r e := by
  have hnonzero : ∀ s : Finset π, s ⊆ P → supportNorm N s ≠ 0 := by
    intro s hs
    exact Finset.prod_ne_zero_iff.mpr (fun p hp => hN p (hs hp))
  have hde : supportNorm N d * supportNorm N e ≠ 0 :=
    mul_ne_zero (hnonzero d hd) (hnonzero e he)
  have hu : supportNorm N (d ∪ e) ≠ 0 :=
    hnonzero _ (Finset.union_subset hd he)
  calc
    _ = supportNorm N (d ∩ e) / (supportNorm N d * supportNorm N e) := by
      apply (eq_div_iff hde).mpr
      rw [← support_norm_union_inter N d e]
      field_simp [hu]
    _ = (∑ r ∈ P.powerset, if r ⊆ d ∧ r ⊆ e then supportPhi N r else 0) /
        (supportNorm N d * supportNorm N e) := by
      rw [support_common_divisor_sum N P d e hd]
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hrd : r ⊆ d <;> by_cases hre : r ⊆ e <;>
        simp [supportIncidence, hrd, hre, div_eq_mul_inv, mul_inv_rev,
          mul_assoc, mul_comm]

/-- Fully specialized finite diagonalization for a finite squarefree
prime-support universe. -/
theorem support_selberg_diagonalization (N : π → ℝ) (P : Finset π)
    (D : Finset (Finset π)) (weight : Finset π → ℝ)
    (hN : ∀ p ∈ P, N p ≠ 0) (hD : ∀ d ∈ D, d ⊆ P) :
    (∑ d ∈ D, ∑ e ∈ D,
      weight d * weight e / supportNorm N (d ∪ e)) =
      ∑ r ∈ P.powerset, supportPhi N r *
        (∑ d ∈ D, weight d * supportIncidence N r d) ^ 2 := by
  apply selberg_diagonalization D P.powerset weight (supportPhi N)
    (supportIncidence N) (fun d e => supportNorm N (d ∪ e))
  intro d hd e he
  exact support_lcm_kernel N P d e hN (hD d hd) (hD e he)

/-- The Selberg weights obtained by the explicit finite Möbius inverse. -/
def supportSelbergWeight (N : π → ℝ) (D : Finset (Finset π))
    (y : Finset π → ℝ) (d : Finset π) : ℝ :=
  supportNorm N d * (∑ u ∈ D, supportMobius d u * y u)

/-- The explicit weights have exactly the required divisor transform. -/
theorem support_selberg_weight_transform (N : π → ℝ) (D : Finset (Finset π))
    (hclosed : ∀ u ∈ D, ∀ d, d ⊆ u → d ∈ D)
    (hnorm : ∀ d ∈ D, supportNorm N d ≠ 0)
    (y : Finset π → ℝ) {r : Finset π} (hr : r ∈ D) :
    (∑ d ∈ D, supportSelbergWeight N D y d * supportIncidence N r d) = y r := by
  calc
    _ = ∑ d ∈ D, supportZeta r d * (∑ u ∈ D, supportMobius d u * y u) := by
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hrd : r ⊆ d
      · simp only [supportSelbergWeight, supportIncidence, supportZeta, hrd,
          ite_true, one_mul]
        field_simp [hnorm d hd]
      · simp [supportIncidence, supportZeta, hrd]
    _ = y r := support_mobius_inversion D hclosed y hr

/-- Restricting the common-divisor sum to a downward-closed support does
not change the gcd identity. -/
theorem support_closed_common_divisor_sum (N : π → ℝ) (D : Finset (Finset π))
    (hclosed : ∀ u ∈ D, ∀ d, d ⊆ u → d ∈ D)
    {d : Finset π} (hd : d ∈ D) (e : Finset π) :
    (∑ r ∈ D, if r ⊆ d ∧ r ⊆ e then supportPhi N r else 0) =
      supportNorm N (d ∩ e) := by
  have hf : D.filter (fun r => r ⊆ d ∧ r ⊆ e) = (d ∩ e).powerset := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
    exact ⟨fun h => h.2, fun h => ⟨hclosed d hd r h.1, h⟩⟩
  rw [← Finset.sum_filter, hf, support_gcd_phi_sum]

/-- The lcm kernel identity for a finite downward-closed support. -/
theorem support_closed_lcm_kernel (N : π → ℝ) (D : Finset (Finset π))
    (hclosed : ∀ u ∈ D, ∀ d, d ⊆ u → d ∈ D)
    (hnorm : ∀ d ∈ D, supportNorm N d ≠ 0)
    {d e : Finset π} (hd : d ∈ D) (he : e ∈ D) :
    (supportNorm N (d ∪ e))⁻¹ =
      ∑ r ∈ D, supportPhi N r * supportIncidence N r d * supportIncidence N r e := by
  have hde := mul_ne_zero (hnorm d hd) (hnorm e he)
  have hu : supportNorm N (d ∪ e) ≠ 0 := by
    intro h
    have hprod := support_norm_union_inter N d e
    rw [h, zero_mul] at hprod
    exact hde hprod.symm
  calc
    _ = supportNorm N (d ∩ e) / (supportNorm N d * supportNorm N e) := by
      apply (eq_div_iff hde).mpr
      rw [← support_norm_union_inter N d e]
      field_simp [hu]
    _ = (∑ r ∈ D, if r ⊆ d ∧ r ⊆ e then supportPhi N r else 0) /
        (supportNorm N d * supportNorm N e) := by
      rw [support_closed_common_divisor_sum N D hclosed hd e]
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hrd : r ⊆ d <;> by_cases hre : r ⊆ e <;>
        simp [supportIncidence, hrd, hre, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm]

/-- Exact Selberg quadratic diagonalization for the explicit Möbius
weights on any finite downward-closed squarefree support. -/
theorem support_closed_selberg_diagonalization (N : π → ℝ)
    (D : Finset (Finset π))
    (hclosed : ∀ u ∈ D, ∀ d, d ⊆ u → d ∈ D)
    (hnorm : ∀ d ∈ D, supportNorm N d ≠ 0) (y : Finset π → ℝ) :
    (∑ d ∈ D, ∑ e ∈ D,
      supportSelbergWeight N D y d * supportSelbergWeight N D y e /
        supportNorm N (d ∪ e)) = ∑ r ∈ D, supportPhi N r * y r ^ 2 := by
  apply selberg_diagonalization_of_transform D D (supportSelbergWeight N D y)
    (supportPhi N) (supportIncidence N) (fun d e => supportNorm N (d ∪ e)) y
  · intro d hd e he
    exact support_closed_lcm_kernel N D hclosed hnorm hd he
  · intro r hr
    exact support_selberg_weight_transform N D hclosed hnorm y hr

omit [DecidableEq π] in
/-- The Möbius signs of squarefree supports have square one. -/
theorem support_mobius_sign_sq (r : Finset π) : ((-1 : ℝ) ^ r.card) ^ 2 = 1 := by
  rw [← pow_mul, Nat.mul_comm r.card 2, pow_mul]
  norm_num

/-- Explicit Selberg weights attain the exact quadratic value `1/G`.
This is the finite identity in the paper, in its squarefree prime-support
model, with every combinatorial inversion proved above. -/
theorem support_optimal_quadratic_value (N : π → ℝ) (D : Finset (Finset π))
    (hclosed : ∀ u ∈ D, ∀ d, d ⊆ u → d ∈ D)
    (hnorm : ∀ d ∈ D, supportNorm N d ≠ 0)
    (hphi : ∀ d ∈ D, supportPhi N d ≠ 0)
    (hG : (∑ r ∈ D, (supportPhi N r)⁻¹) ≠ 0) :
    let G := ∑ r ∈ D, (supportPhi N r)⁻¹
    let y := fun r => (-1 : ℝ) ^ r.card / (supportPhi N r * G)
    (∑ d ∈ D, ∑ e ∈ D,
      supportSelbergWeight N D y d * supportSelbergWeight N D y e /
        supportNorm N (d ∪ e)) = 1 / G := by
  dsimp only
  rw [support_closed_selberg_diagonalization N D hclosed hnorm]
  apply selberg_normalized_diagonal D (supportPhi N) (fun r => (-1 : ℝ) ^ r.card) hphi
  · intro r _
    exact support_mobius_sign_sq r
  · exact hG

/-- The unit coefficient of the normalized explicit weights is one. -/
theorem support_optimal_unit_weight (N : π → ℝ) (D : Finset (Finset π))
    (hG : (∑ r ∈ D, (supportPhi N r)⁻¹) ≠ 0) :
    let G := ∑ r ∈ D, (supportPhi N r)⁻¹
    let y := fun r => (-1 : ℝ) ^ r.card / (supportPhi N r * G)
    supportSelbergWeight N D y ∅ = 1 := by
  let G := ∑ r ∈ D, (supportPhi N r)⁻¹
  have hG' : G ≠ 0 := hG
  change supportSelbergWeight N D
    (fun r => (-1 : ℝ) ^ r.card / (supportPhi N r * G)) ∅ = 1
  simp only [supportSelbergWeight, supportNorm, Finset.prod_empty, one_mul,
    supportMobius, Finset.empty_subset, ite_true, Finset.sdiff_empty]
  calc
    _ = ∑ u ∈ D, (supportPhi N u)⁻¹ / G := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← mul_div_assoc, ← pow_two, support_mobius_sign_sq]
      simp [div_eq_mul_inv, mul_inv_rev, mul_comm]
    _ = G / G := by rw [← Finset.sum_div]
    _ = 1 := div_self hG'

omit [DecidableEq π] in
/-- Positive prime norms give positive support norms. -/
theorem support_norm_pos (N : π → ℝ) (d : Finset π)
    (hN : ∀ p ∈ d, 0 < N p) : 0 < supportNorm N d :=
  Finset.prod_pos hN

omit [DecidableEq π] in
/-- Prime norms greater than one give positive Euler factors. -/
theorem support_phi_pos (N : π → ℝ) (d : Finset π)
    (hN : ∀ p ∈ d, 1 < N p) : 0 < supportPhi N d :=
  Finset.prod_pos (fun p hp => sub_pos.mpr (hN p hp))

omit [DecidableEq π] in
/-- The Selberg normalizing sum is positive on a nonempty support family. -/
theorem support_normalizing_sum_pos (N : π → ℝ) (D : Finset (Finset π))
    (hD : D.Nonempty) (hN : ∀ d ∈ D, ∀ p ∈ d, 1 < N p) :
    0 < ∑ r ∈ D, (supportPhi N r)⁻¹ := by
  exact Finset.sum_pos (fun r hr => inv_pos.mpr (support_phi_pos N r (hN r hr))) hD

/-- The exact finite optimum follows from the natural prime-norm
hypothesis `N p > 1`; nonvanishing conditions are consequences. -/
theorem support_optimal_quadratic_value_of_prime_norms
    (N : π → ℝ) (D : Finset (Finset π))
    (hD : D.Nonempty) (hclosed : ∀ u ∈ D, ∀ d, d ⊆ u → d ∈ D)
    (hN : ∀ d ∈ D, ∀ p ∈ d, 1 < N p) :
    let G := ∑ r ∈ D, (supportPhi N r)⁻¹
    let y := fun r => (-1 : ℝ) ^ r.card / (supportPhi N r * G)
    (∑ d ∈ D, ∑ e ∈ D,
      supportSelbergWeight N D y d * supportSelbergWeight N D y e /
        supportNorm N (d ∪ e)) = 1 / G := by
  apply support_optimal_quadratic_value N D hclosed
  · intro d hd
    exact ne_of_gt (support_norm_pos N d
      (fun p hp => lt_trans zero_lt_one (hN d hd p hp)))
  · intro d hd
    exact ne_of_gt (support_phi_pos N d (hN d hd))
  · exact ne_of_gt (support_normalizing_sum_pos N D hD hN)

end PrimeSupports

end FreshGaussian
