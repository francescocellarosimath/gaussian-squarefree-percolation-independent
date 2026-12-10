import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-!
Foundational arithmetic for the squarefree Gaussian graph.
All Gaussian integers, primes, and squarefreeness predicates are the standard Mathlib objects.
-/

namespace FreshGaussian

/-- The sites in the paper: nonzero squarefree Gaussian integers. -/
def IsSquarefreeSite (z : GaussianInt) : Prop := z ≠ 0 ∧ Squarefree z

/-- The integer-valued Gaussian norm, regarded as a natural number. -/
def q (z : GaussianInt) : ℕ := z.norm.natAbs

@[simp] theorem q_zero : q 0 = 0 := by simp [q, Zsqrtd.norm]
@[simp] theorem q_one : q 1 = 1 := by simp [q, Zsqrtd.norm_one]

@[simp] theorem q_mul (z w : GaussianInt) : q (z * w) = q z * q w := by
  simp [q, Zsqrtd.norm_mul, Int.natAbs_mul]

@[simp] theorem q_pow (z : GaussianInt) (n : ℕ) : q (z ^ n) = q z ^ n := by
  induction n with
  | zero => simp
  | succ n hn => simp [pow_succ, hn]

@[simp] theorem q_eq_zero {z : GaussianInt} : q z = 0 ↔ z = 0 := by
  simp [q, GaussianInt.norm_eq_zero]

theorem one_le_q {z : GaussianInt} (hz : z ≠ 0) : 1 ≤ q z := by
  have : q z ≠ 0 := by simpa using hz
  omega

@[simp] theorem q_cast (z : GaussianInt) : (q z : ℝ) = Complex.normSq (z : ℂ) := by
  rw [q, GaussianInt.natCast_natAbs_norm, GaussianInt.intCast_real_norm]

/-- Multiplicativity of the paper's squared Euclidean norm. -/
theorem gaussian_norm_mul (z w : GaussianInt) :
    (z * w).norm = z.norm * w.norm := Zsqrtd.norm_mul z w

/-- A nonzero Gaussian integer has Euclidean norm at least one. -/
theorem one_le_complex_norm {z : GaussianInt} (hz : z ≠ 0) : 1 ≤ ‖(z : ℂ)‖ := by
  apply Complex.one_le_normSq_iff.mp
  rw [← q_cast]
  exact_mod_cast one_le_q hz

/-- The Euclidean norm is at most the integer norm. -/
theorem complex_norm_le_q (z : GaussianInt) : ‖(z : ℂ)‖ ≤ (q z : ℝ) := by
  by_cases hz : z = 0
  · subst z
    simp [GaussianInt.toComplex_zero]
  · have hone : (1 : ℝ) ≤ (q z : ℝ) := by exact_mod_cast one_le_q hz
    have hsq : ‖(z : ℂ)‖ ^ 2 = (q z : ℝ) := by
      rw [q_cast, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (z : ℂ)]

/-- The norm of the square is the squared Gaussian norm. -/
theorem complex_norm_sq (z : GaussianInt) : ‖((z ^ 2 : GaussianInt) : ℂ)‖ = (q z : ℝ) := by
  rw [map_pow, norm_pow, q_cast, Complex.normSq_eq_norm_sq]

/-- A Gaussian prime has integer norm at least two. -/
theorem two_le_q_of_prime {p : GaussianInt} (hp : Prime p) : 2 ≤ q p := by
  have hpos := one_le_q hp.ne_zero
  have hne : q p ≠ 1 := by
    intro h
    exact hp.not_isUnit (Zsqrtd.norm_eq_one_iff.mp h)
  omega

/-- The imaginary Gaussian unit. -/
def gaussianI : GaussianInt := ⟨0, 1⟩

/-- Gaussian units are exactly the four units listed in the paper. -/
theorem isUnit_iff_four (z : GaussianInt) :
    IsUnit z ↔ z = 1 ∨ z = -1 ∨ z = gaussianI ∨ z = -gaussianI := by
  constructor
  · intro hu
    have hn : z.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) z).mpr hu
    obtain ⟨x, y⟩ := z
    change x * x - (-1) * y * y = 1 at hn
    have hx : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith [sq_nonneg y]
    have hy : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith [sq_nonneg x]
    obtain ⟨hxlo, hxhi⟩ := hx
    obtain ⟨hylo, hyhi⟩ := hy
    interval_cases x <;> interval_cases y <;>
      norm_num [gaussianI, Zsqrtd.ext_iff] at *
  · intro hu
    apply (Zsqrtd.norm_eq_one_iff' (by norm_num) z).mp
    rcases hu with rfl | rfl | rfl | rfl <;> norm_num [gaussianI, Zsqrtd.norm]

/-- UFD factorization identifies squarefreeness with prime-square nondivisibility. -/
theorem squarefree_iff_prime_sq_not_dvd {z : GaussianInt} (hz : z ≠ 0) :
    Squarefree z ↔ ∀ p : GaussianInt, Prime p → ¬ p ^ 2 ∣ z := by
  simpa only [← UniqueFactorizationMonoid.irreducible_iff_prime, pow_two] using
    (squarefree_iff_no_irreducibles hz)

/-- Equivalence of the standard predicate with the definition in the paper. -/
theorem isSquarefreeSite_iff (z : GaussianInt) :
    IsSquarefreeSite z ↔ z ≠ 0 ∧ ∀ p : GaussianInt, Prime p → ¬ p ^ 2 ∣ z := by
  constructor
  · rintro ⟨hz, hs⟩
    exact ⟨hz, (squarefree_iff_prime_sq_not_dvd hz).mp hs⟩
  · rintro ⟨hz, hs⟩
    exact ⟨hz, (squarefree_iff_prime_sq_not_dvd hz).mpr hs⟩

@[simp] theorem isSquarefreeSite_one : IsSquarefreeSite 1 :=
  ⟨one_ne_zero, squarefree_one⟩

/-- A nonzero nonsquarefree Gaussian integer has a prime-square divisor. -/
theorem exists_prime_sq_dvd {z : GaussianInt} (hz : z ≠ 0) (hs : ¬ Squarefree z) :
    ∃ p : GaussianInt, Prime p ∧ p ^ 2 ∣ z := by
  classical
  have h : ∃ p : GaussianInt, ∃ (_ : Prime p), p ^ 2 ∣ z := by
    simpa only [squarefree_iff_prime_sq_not_dvd hz, not_forall, not_imp, not_not] using hs
  obtain ⟨p, hp, hd⟩ := h
  exact ⟨p, hp, hd⟩

/-- The factor left after extracting a prime square remains nonzero. -/
theorem exists_prime_sq_mul {z : GaussianInt} (hz : z ≠ 0) (hs : ¬ Squarefree z) :
    ∃ p w : GaussianInt, Prime p ∧ w ≠ 0 ∧ z = p ^ 2 * w := by
  obtain ⟨p, hp, w, hw⟩ := exists_prime_sq_dvd hz hs
  refine ⟨p, w, hp, ?_, hw⟩
  intro hw0
  exact hz (by simpa [hw0] using hw)

/-- The witness cutoff: a nonzero multiple of a Gaussian square has modulus at least its norm. -/
theorem q_le_complex_norm_of_sq_dvd {p z : GaussianInt}
    (hz : z ≠ 0) (hd : p ^ 2 ∣ z) : (q p : ℝ) ≤ ‖(z : ℂ)‖ := by
  obtain ⟨w, hw⟩ := hd
  have hw0 : w ≠ 0 := by
    intro h
    exact hz (by simpa [h] using hw)
  calc
    (q p : ℝ) = ‖((p ^ 2 : GaussianInt) : ℂ)‖ := (complex_norm_sq p).symm
    _ ≤ ‖((p ^ 2 : GaussianInt) : ℂ)‖ * ‖(w : ℂ)‖ :=
      le_mul_of_one_le_right (norm_nonneg _) (one_le_complex_norm hw0)
    _ = ‖(z : ℂ)‖ := by rw [hw, map_mul, norm_mul]

/-- Distinct points of a prime-square lattice are separated by at least its norm.
The inequality is valid for every Gaussian square, including nonprime squares. -/
theorem q_le_complex_dist_of_sq_dvd {p z w : GaussianInt}
    (hz : p ^ 2 ∣ z) (hw : p ^ 2 ∣ w) (hzw : z ≠ w) :
    (q p : ℝ) ≤ ‖(z : ℂ) - (w : ℂ)‖ := by
  simpa only [map_sub] using
    q_le_complex_norm_of_sq_dvd (sub_ne_zero.mpr hzw) (dvd_sub hz hw)

/-- A prime-square witness with precisely the cutoff used in the paper. -/
theorem exists_prime_sq_witness {z : GaussianInt} (hz : z ≠ 0) (hs : ¬ Squarefree z) :
    ∃ p w : GaussianInt, Prime p ∧ w ≠ 0 ∧ z = p ^ 2 * w ∧
      (q p : ℝ) ≤ ‖(z : ℂ)‖ := by
  obtain ⟨p, w, hp, hw, heq⟩ := exists_prime_sq_mul hz hs
  exact ⟨p, w, hp, hw, heq, q_le_complex_norm_of_sq_dvd hz ⟨w, heq⟩⟩

end FreshGaussian
