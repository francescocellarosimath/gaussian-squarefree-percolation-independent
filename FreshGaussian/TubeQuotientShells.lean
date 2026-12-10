import FreshGaussian.PrimeCountSieve

/-!
# Finite Gaussian quotient shells

The tube argument only needs finite populations. Integer coordinate boxes give
the quadratic count, and the exact `8m` square shells give the linear sum of
reciprocal Euclidean norms.
-/

open scoped BigOperators

namespace FreshGaussian

/-- The closed integer coordinate square of radius `m`. -/
def gaussianIntegerBox (m : ℕ) : Finset GaussianInt :=
  (Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ)).map latticeGaussian

@[simp] theorem mem_gaussianIntegerBox (z : GaussianInt) (m : ℕ) :
    z ∈ gaussianIntegerBox m ↔ z.re.natAbs ≤ m ∧ z.im.natAbs ≤ m := by
  constructor
  · intro hz
    obtain ⟨⟨x, y⟩, hxy, heq⟩ := Finset.mem_map.mp hz
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    have hx' := Finset.mem_Icc.mp hx
    have hy' := Finset.mem_Icc.mp hy
    cases heq
    change x.natAbs ≤ m ∧ y.natAbs ≤ m
    constructor <;> omega
  · rintro ⟨hx, hy⟩
    apply Finset.mem_map.mpr
    refine ⟨(z.re, z.im), Finset.mem_product.mpr ?_, rfl⟩
    constructor <;> apply Finset.mem_Icc.mpr <;> constructor <;> omega

@[simp] theorem card_gaussianIntegerBox (m : ℕ) :
    (gaussianIntegerBox m).card = (2 * m + 1) ^ 2 := by
  have hlen : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
  simp only [gaussianIntegerBox, Finset.card_map, Finset.card_product, Int.card_Icc, hlen, pow_two]

/-- The square shell at positive integer radius `m`. -/
def gaussianMaxShell (m : ℕ) : Finset GaussianInt :=
  gaussianIntegerBox m \ gaussianIntegerBox (m - 1)

theorem mem_gaussianMaxShell_iff {z : GaussianInt} {m : ℕ} (hm : 0 < m) :
    z ∈ gaussianMaxShell m ↔ max z.re.natAbs z.im.natAbs = m := by
  simp only [gaussianMaxShell, Finset.mem_sdiff, mem_gaussianIntegerBox]
  omega

/-- The full signed square shell has exactly `8m` lattice points. -/
theorem card_gaussianMaxShell {m : ℕ} (hm : 0 < m) :
    (gaussianMaxShell m).card = 8 * m := by
  have hsub : gaussianIntegerBox (m - 1) ⊆ gaussianIntegerBox m := by
    intro z hz
    have h := (mem_gaussianIntegerBox z (m - 1)).mp hz
    exact (mem_gaussianIntegerBox z m).mpr ⟨by omega, by omega⟩
  rw [gaussianMaxShell, Finset.card_sdiff_of_subset hsub, card_gaussianIntegerBox,
    card_gaussianIntegerBox]
  have hid : (2 * m + 1) ^ 2 = (2 * (m - 1) + 1) ^ 2 + 8 * m := by
    have : m - 1 + 1 = m := by omega
    nlinarith
  omega

/-- Absolute integer coordinates retain their usual real values. -/
theorem natAbs_cast_real (a : ℤ) : (a.natAbs : ℝ) = |(a : ℝ)| := by
  simpa only [Int.cast_natCast, Int.cast_abs] using
    congrArg (fun x : ℤ => (x : ℝ)) (Int.natCast_natAbs a)

/-- A shell point has Euclidean modulus at least its shell radius. -/
theorem shell_le_complex_norm {z : GaussianInt} {m : ℕ} (hm : 0 < m)
    (hz : z ∈ gaussianMaxShell m) : (m : ℝ) ≤ ‖(z : ℂ)‖ := by
  have hmax := (mem_gaussianMaxShell_iff hm).mp hz
  have hre : (z.re.natAbs : ℝ) ≤ ‖(z : ℂ)‖ := by
    rw [natAbs_cast_real]
    simpa only [GaussianInt.intCast_re] using Complex.abs_re_le_norm (z : ℂ)
  have him : (z.im.natAbs : ℝ) ≤ ‖(z : ℂ)‖ := by
    rw [natAbs_cast_real]
    simpa only [GaussianInt.intCast_im] using Complex.abs_im_le_norm (z : ℂ)
  have hcast : max (z.re.natAbs : ℝ) (z.im.natAbs : ℝ) = (m : ℝ) := by exact_mod_cast hmax
  exact hcast.symm.le.trans (max_le hre him)

/-- Each full signed shell costs at most eight in the reciprocal modulus sum. -/
theorem sum_gaussianMaxShell_inv_norm_le {m : ℕ} (hm : 0 < m) :
    (∑ z ∈ gaussianMaxShell m, 1 / ‖(z : ℂ)‖) ≤ 8 := by
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  calc
    (∑ z ∈ gaussianMaxShell m, 1 / ‖(z : ℂ)‖)
      ≤ ∑ _z ∈ gaussianMaxShell m, 1 / (m : ℝ) := by
        apply Finset.sum_le_sum
        intro z hz
        exact one_div_le_one_div_of_le hmr (shell_le_complex_norm hm hz)
    _ = (8 * m : ℕ) * (1 / (m : ℝ)) := by
      rw [Finset.sum_const, card_gaussianMaxShell hm, nsmul_eq_mul]
    _ = 8 := by push_cast; field_simp

/-- All nonzero Gaussian sites in the first `M` signed square shells. -/
def gaussianInitialShells (M : ℕ) : Finset GaussianInt :=
  (Finset.Icc 1 M).biUnion gaussianMaxShell

theorem sum_gaussianInitialShells_inv_norm_le (M : ℕ) :
    (∑ z ∈ gaussianInitialShells M, 1 / ‖(z : ℂ)‖) ≤ 8 * (M : ℝ) := by
  have hd : (Finset.Icc 1 M : Set ℕ).PairwiseDisjoint gaussianMaxShell := by
    intro n hn m hm hnm
    apply Finset.disjoint_left.mpr
    intro z hz hw
    have hn0 : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hm0 : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
    have hz' := (mem_gaussianMaxShell_iff hn0).mp hz
    have hw' := (mem_gaussianMaxShell_iff hm0).mp hw
    omega
  rw [gaussianInitialShells, Finset.sum_biUnion hd]
  calc
    (∑ m ∈ Finset.Icc 1 M, ∑ z ∈ gaussianMaxShell m, 1 / ‖(z : ℂ)‖)
      ≤ ∑ _m ∈ Finset.Icc 1 M, (8 : ℝ) := by
        apply Finset.sum_le_sum
        intro m hm
        exact sum_gaussianMaxShell_inv_norm_le (by have := (Finset.mem_Icc.mp hm).1; omega)
    _ = 8 * (M : ℝ) := by simp [Nat.card_Icc]; ring

/-- The quadratic finite quotient population bound. -/
theorem card_finite_gaussian_norm_le (U : Finset GaussianInt) (K : ℝ) (hK : 1 ≤ K)
    (hU : ∀ w ∈ U, w ≠ 0 ∧ ‖(w : ℂ)‖ ≤ K) :
    (U.card : ℝ) ≤ 9 * K ^ 2 := by
  apply card_finite_gaussian_q_le_real U (K ^ 2) (by nlinarith)
  intro w hw
  rw [q_cast, Complex.normSq_eq_norm_sq]
  have h := (hU w hw).2
  nlinarith [norm_nonneg (w : ℂ)]

/-- The linear finite reciprocal quotient population bound. -/
theorem sum_finite_gaussian_inv_norm_le (U : Finset GaussianInt) (K : ℝ) (hK : 1 ≤ K)
    (hU : ∀ w ∈ U, w ≠ 0 ∧ ‖(w : ℂ)‖ ≤ K) :
    (∑ w ∈ U, 1 / ‖(w : ℂ)‖) ≤ 8 * K := by
  have hK0 : 0 ≤ K := by linarith
  have hsub : U ⊆ gaussianInitialShells ⌊K⌋₊ := by
    intro w hw
    obtain ⟨hw0, hnorm⟩ := hU w hw
    have hre : (w.re.natAbs : ℝ) ≤ K := by
      rw [natAbs_cast_real]
      exact (show |(w.re : ℝ)| ≤ ‖(w : ℂ)‖ from
        by simpa only [GaussianInt.intCast_re] using Complex.abs_re_le_norm (w : ℂ)).trans hnorm
    have him : (w.im.natAbs : ℝ) ≤ K := by
      rw [natAbs_cast_real]
      exact (show |(w.im : ℝ)| ≤ ‖(w : ℂ)‖ from
        by simpa only [GaussianInt.intCast_im] using Complex.abs_im_le_norm (w : ℂ)).trans hnorm
    have hr := (Nat.le_floor_iff hK0).mpr hre
    have hi := (Nat.le_floor_iff hK0).mpr him
    have hmax0 : 0 < max w.re.natAbs w.im.natAbs := by
      by_contra hn
      have hx : w.re = 0 := Int.natAbs_eq_zero.mp (by omega)
      have hy : w.im = 0 := Int.natAbs_eq_zero.mp (by omega)
      exact hw0 (Zsqrtd.ext hx hy)
    apply Finset.mem_biUnion.mpr
    exact ⟨max w.re.natAbs w.im.natAbs, Finset.mem_Icc.mpr ⟨by omega, max_le hr hi⟩,
      (mem_gaussianMaxShell_iff hmax0).mpr rfl⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    ((sum_gaussianInitialShells_inv_norm_le ⌊K⌋₊).trans
      (by nlinarith [Nat.floor_le hK0]))

end FreshGaussian
