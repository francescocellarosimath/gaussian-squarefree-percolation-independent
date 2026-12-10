import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Finite midpoint and interpolation energy

This file independently formalizes the finite algebra in the finite interpolation
energy section of `gaussian_squarefree_qualitative.tex`.  The dyadic tree below
uses integer vertices directly and terminates at unit intervals. A recursive
deviation envelope gives a finite interpolation-energy bound from the midpoint
energy budget.
-/

namespace FreshGaussian

open scoped BigOperators
noncomputable section

/-- The parallelogram identity in the normalization used for midpoint defects. -/
theorem midpoint_parallelogram (a m b : ℂ) :
    ‖m - a‖ ^ 2 + ‖b - m‖ ^ 2 =
      ‖b - a‖ ^ 2 / 2 + 2 * ‖m - (a + b) / 2‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re,
    Complex.div_im]
  norm_num
  ring

/-- Splitting an interval of length `L` produces four times its defect energy. -/
theorem midpoint_energy_identity (a m b : ℂ) (L : ℝ) (hL : L ≠ 0) :
    ‖m - a‖ ^ 2 / (L / 2) + ‖b - m‖ ^ 2 / (L / 2) - ‖b - a‖ ^ 2 / L =
      4 * (‖m - (a + b) / 2‖ ^ 2 / L) := by
  have h := midpoint_parallelogram a m b
  have h' : 2 * (‖m - a‖ ^ 2 + ‖b - m‖ ^ 2) - ‖b - a‖ ^ 2 =
      4 * ‖m - (a + b) / 2‖ ^ 2 := by linarith
  calc
    _ = (2 * (‖m - a‖ ^ 2 + ‖b - m‖ ^ 2) - ‖b - a‖ ^ 2) / L := by
      field_simp
    _ = _ := by rw [h']; ring

/-- Endpoint energy of the integer dyadic interval `[k*2^n,(k+1)*2^n]`. -/
def dyadicEndpointEnergy (v : ℕ → ℂ) (n k : ℕ) : ℝ :=
  ‖v ((k + 1) * 2 ^ n) - v (k * 2 ^ n)‖ ^ 2 / (2 : ℝ) ^ n

/-- Defect energy at the root of an interval whose children have length `2^n`. -/
def dyadicRootDefect (v : ℕ → ℂ) (n k : ℕ) : ℝ :=
  ‖v ((2 * k + 1) * 2 ^ n) -
    (v (k * 2 ^ (n + 1)) + v ((k + 1) * 2 ^ (n + 1))) / 2‖ ^ 2 /
      (2 : ℝ) ^ (n + 1)

/-- Sum of unit-edge energies in the finite descendant tree. -/
def dyadicLeafEnergy (v : ℕ → ℂ) : ℕ → ℕ → ℝ
  | 0, k => ‖v (k + 1) - v k‖ ^ 2
  | n + 1, k => dyadicLeafEnergy v n (2 * k) + dyadicLeafEnergy v n (2 * k + 1)

/-- Sum of defect energies at all nonleaf nodes of the finite tree. -/
def dyadicDefectEnergy (v : ℕ → ℂ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, k => dyadicRootDefect v n k +
      dyadicDefectEnergy v n (2 * k) + dyadicDefectEnergy v n (2 * k + 1)

theorem dyadicEndpointEnergy_nonneg (v : ℕ → ℂ) (n k : ℕ) :
    0 ≤ dyadicEndpointEnergy v n k := by
  unfold dyadicEndpointEnergy
  positivity

theorem dyadicRootDefect_nonneg (v : ℕ → ℂ) (n k : ℕ) :
    0 ≤ dyadicRootDefect v n k := by
  unfold dyadicRootDefect
  positivity

theorem dyadicDefectEnergy_nonneg (v : ℕ → ℂ) (n k : ℕ) :
    0 ≤ dyadicDefectEnergy v n k := by
  induction n generalizing k with
  | zero => simp [dyadicDefectEnergy]
  | succ n ih =>
      exact add_nonneg (add_nonneg (dyadicRootDefect_nonneg v n k) (ih _)) (ih _)

/-- The exact one-step identity before telescoping over the finite tree. -/
theorem dyadic_energy_split (v : ℕ → ℂ) (n k : ℕ) :
    dyadicEndpointEnergy v n (2 * k) + dyadicEndpointEnergy v n (2 * k + 1) =
      dyadicEndpointEnergy v (n + 1) k + 4 * dyadicRootDefect v n k := by
  have h := midpoint_energy_identity (v (k * 2 ^ (n + 1)))
    (v ((2 * k + 1) * 2 ^ n)) (v ((k + 1) * 2 ^ (n + 1)))
    ((2 : ℝ) ^ (n + 1)) (by positivity)
  have ha : (2 * k) * 2 ^ n = k * 2 ^ (n + 1) := by
    rw [pow_succ]
    ring
  have hb : (2 * k + 1 + 1) * 2 ^ n = (k + 1) * 2 ^ (n + 1) := by
    rw [pow_succ]
    ring
  have hL : (2 : ℝ) ^ (n + 1) / 2 = (2 : ℝ) ^ n := by
    rw [pow_succ]
    ring
  unfold dyadicEndpointEnergy dyadicRootDefect
  rw [ha, hb]
  rw [hL] at h
  linarith

/-- Exact telescoping: no infinite sum or limiting operation occurs. -/
theorem dyadic_tree_energy_identity (v : ℕ → ℂ) (n k : ℕ) :
    dyadicLeafEnergy v n k =
      dyadicEndpointEnergy v n k + 4 * dyadicDefectEnergy v n k := by
  induction n generalizing k with
  | zero => simp [dyadicLeafEnergy, dyadicEndpointEnergy, dyadicDefectEnergy]
  | succ n ih =>
      simp only [dyadicLeafEnergy, dyadicDefectEnergy, ih]
      have h := dyadic_energy_split v n k
      linarith

/-- The recursively defined leaf energy is exactly a finite sum of unit edges. -/
theorem dyadic_leaf_energy_eq_sum (v : ℕ → ℂ) (n k : ℕ) :
    dyadicLeafEnergy v n k =
      ∑ i ∈ Finset.range (2 ^ n),
        ‖v (k * 2 ^ n + i + 1) - v (k * 2 ^ n + i)‖ ^ 2 := by
  induction n generalizing k with
  | zero => simp [dyadicLeafEnergy]
  | succ n ih =>
      rw [dyadicLeafEnergy, ih, ih]
      have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
      rw [hp, Finset.sum_range_add]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        have ha : 2 * k * 2 ^ n + i = k * (2 ^ n + 2 ^ n) + i := by ring
        rw [ha]
      · apply Finset.sum_congr rfl
        intro i _
        have ha : (2 * k + 1) * 2 ^ n + i = k * (2 ^ n + 2 ^ n) + (2 ^ n + i) := by
          ring
        rw [ha]

/-- The finite analogue of (E1): total midpoint energy is at most a quarter
of the energy of the unit edges. -/
theorem dyadic_defect_le_leaf_quarter (v : ℕ → ℂ) (n k : ℕ) :
    dyadicDefectEnergy v n k ≤ dyadicLeafEnergy v n k / 4 := by
  have h := dyadic_tree_energy_identity v n k
  have hn := dyadicEndpointEnergy_nonneg v n k
  linarith

/-- Unit-speed vertices give at most one unit of energy per leaf. -/
theorem dyadic_leaf_energy_le_length (v : ℕ → ℂ)
    (hv : ∀ k, ‖v (k + 1) - v k‖ ≤ 1) (n k : ℕ) :
    dyadicLeafEnergy v n k ≤ (2 : ℝ) ^ n := by
  induction n generalizing k with
  | zero =>
      simp only [dyadicLeafEnergy, pow_zero]
      have hn := norm_nonneg (v (k + 1) - v k)
      nlinarith [hv k]
  | succ n ih =>
      simp only [dyadicLeafEnergy, pow_succ]
      linarith [ih (2 * k), ih (2 * k + 1)]

theorem dyadic_defect_energy_le_length_quarter (v : ℕ → ℂ)
    (hv : ∀ k, ‖v (k + 1) - v k‖ ≤ 1) (n k : ℕ) :
    dyadicDefectEnergy v n k ≤ (2 : ℝ) ^ n / 4 := by
  have h₁ := dyadic_defect_le_leaf_quarter v n k
  have h₂ := dyadic_leaf_energy_le_length v hv n k
  linarith

/-- A unit-speed curve which stops after `N` steps has at most `N` units of
energy in any initial finite collection of unit edges. -/
theorem unit_edge_energy_sum_le_support (v : ℕ → ℂ) (N M : ℕ)
    (hv : ∀ k < N, ‖v (k + 1) - v k‖ ≤ 1)
    (hstop : ∀ k, N ≤ k → v (k + 1) = v k) :
    ∑ i ∈ Finset.range M, ‖v (i + 1) - v i‖ ^ 2 ≤ (N : ℝ) := by
  have hmin : ∀ M, (∑ i ∈ Finset.range M, ‖v (i + 1) - v i‖ ^ 2) ≤
      (min M N : ℕ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
        rw [Finset.sum_range_succ]
        by_cases hm : M < N
        · have hm' : M + 1 ≤ N := hm
          have hs : ‖v (M + 1) - v M‖ ^ 2 ≤ 1 := by
            have hn := norm_nonneg (v (M + 1) - v M)
            nlinarith [hv M hm]
          simpa only [Nat.min_eq_left hm.le, Nat.min_eq_left hm', Nat.cast_add,
            Nat.cast_one] using add_le_add ih hs
        · have hNM : N ≤ M := Nat.le_of_not_gt hm
          simpa only [hstop M hNM, sub_self, norm_zero, zero_pow (by omega : 2 ≠ 0),
            add_zero, Nat.min_eq_right hNM, Nat.min_eq_right (hNM.trans (Nat.le_succ M))]
            using ih
  exact (hmin M).trans (by exact_mod_cast Nat.min_le_right M N)

/-- The support budget applies to every finite dyadic subtree, including those
whose right endpoint lies beyond the last moving unit edge. -/
theorem dyadic_leaf_energy_le_support (v : ℕ → ℂ) (N : ℕ)
    (hv : ∀ k < N, ‖v (k + 1) - v k‖ ≤ 1)
    (hstop : ∀ k, N ≤ k → v (k + 1) = v k) (n k : ℕ) :
    dyadicLeafEnergy v n k ≤ (N : ℝ) := by
  have hsum := unit_edge_energy_sum_le_support v N (k * 2 ^ n + 2 ^ n) hv hstop
  rw [Finset.sum_range_add] at hsum
  have hp : 0 ≤ ∑ i ∈ Finset.range (k * 2 ^ n), ‖v (i + 1) - v i‖ ^ 2 := by
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [dyadic_leaf_energy_eq_sum]
  linarith

/-- The paper's `N/4` midpoint budget for a finite integer dyadic subtree. -/
theorem dyadic_defect_energy_le_support_quarter (v : ℕ → ℂ) (N : ℕ)
    (hv : ∀ k < N, ‖v (k + 1) - v k‖ ≤ 1)
    (hstop : ∀ k, N ≤ k → v (k + 1) = v k) (n k : ℕ) :
    dyadicDefectEnergy v n k ≤ (N : ℝ) / 4 := by
  have h₁ := dyadic_defect_le_leaf_quarter v n k
  have h₂ := dyadic_leaf_energy_le_support v N hv hstop n k
  linarith

/-- The chord parameter is real; no analytic limiting operation is involved. -/
def complexChord (a b : ℂ) (t : ℝ) : ℂ :=
  (1 - (t : ℂ)) * a + (t : ℂ) * b

theorem complexChord_midpoint_left (a m b : ℂ) (t : ℝ) :
    complexChord a m (2 * t) - complexChord a b t =
      ((2 * t : ℝ) : ℂ) * (m - (a + b) / 2) := by
  unfold complexChord
  push_cast
  ring

theorem complexChord_midpoint_right (a m b : ℂ) (t : ℝ) :
    complexChord m b (2 * t - 1) - complexChord a b t =
      ((2 - 2 * t : ℝ) : ℂ) * (m - (a + b) / 2) := by
  unfold complexChord
  push_cast
  ring

/-- Recursively subdividing reaches the prescribed unit-mesh chords after
exactly `n` steps. The parameter lies in `[0,1]` in applications. -/
def dyadicInterpolant (v : ℕ → ℂ) : ℕ → ℕ → ℝ → ℂ
  | 0, k, t => complexChord (v k) (v (k + 1)) t
  | n + 1, k, t =>
      if t ≤ 1 / 2 then dyadicInterpolant v n (2 * k) (2 * t)
      else dyadicInterpolant v n (2 * k + 1) (2 * t - 1)

/-- A finite envelope for every deviation from the endpoint chord. -/
def dyadicDeviationEnvelope (v : ℕ → ℂ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, k =>
      ‖v ((2 * k + 1) * 2 ^ n) -
        (v (k * 2 ^ (n + 1)) + v ((k + 1) * 2 ^ (n + 1))) / 2‖ +
      max (dyadicDeviationEnvelope v n (2 * k))
        (dyadicDeviationEnvelope v n (2 * k + 1))

theorem dyadicDeviationEnvelope_nonneg (v : ℕ → ℂ) (n k : ℕ) :
    0 ≤ dyadicDeviationEnvelope v n k := by
  induction n generalizing k with
  | zero => simp [dyadicDeviationEnvelope]
  | succ n ih =>
      exact add_nonneg (norm_nonneg _) (le_max_of_le_left (ih _))

private theorem norm_real_mul_le (z : ℂ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖(t : ℂ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  exact mul_le_of_le_one_left (norm_nonneg _) ht'

/-- The finite refinement envelope controls deviation at every real parameter. -/
theorem dyadic_interpolant_deviation_le (v : ℕ → ℂ) (n k : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖dyadicInterpolant v n k t -
      complexChord (v (k * 2 ^ n)) (v ((k + 1) * 2 ^ n)) t‖ ≤
        dyadicDeviationEnvelope v n k := by
  induction n generalizing k t with
  | zero => simp [dyadicInterpolant, dyadicDeviationEnvelope]
  | succ n ih =>
      have ha : 2 * k * 2 ^ n = k * 2 ^ (n + 1) := by rw [pow_succ]; ring
      have hb : (2 * k + 1 + 1) * 2 ^ n = (k + 1) * 2 ^ (n + 1) := by
        rw [pow_succ]
        ring
      let a := v (k * 2 ^ (n + 1))
      let m := v ((2 * k + 1) * 2 ^ n)
      let b := v ((k + 1) * 2 ^ (n + 1))
      change ‖dyadicInterpolant v (n + 1) k t - complexChord a b t‖ ≤
        ‖m - (a + b) / 2‖ +
          max (dyadicDeviationEnvelope v n (2 * k)) (dyadicDeviationEnvelope v n (2 * k + 1))
      by_cases hhalf : t ≤ 1 / 2
      · rw [dyadicInterpolant, ite_eq_left hhalf]
        have hchild := ih (2 * k) (2 * t) (by linarith) (by linarith)
        rw [ha] at hchild
        change ‖dyadicInterpolant v n (2 * k) (2 * t) - complexChord a m (2 * t)‖ ≤ _ at hchild
        have hsplit := complexChord_midpoint_left a m b t
        calc
          _ = ‖(dyadicInterpolant v n (2 * k) (2 * t) - complexChord a m (2 * t)) +
                ((2 * t : ℝ) : ℂ) * (m - (a + b) / 2)‖ := by rw [← hsplit]; congr 1; ring
          _ ≤ _ := (norm_add_le _ _).trans (by
            have hnorm := norm_real_mul_le (m - (a + b) / 2) (2 * t) (by linarith) (by linarith)
            have hmax := le_max_left (dyadicDeviationEnvelope v n (2 * k))
              (dyadicDeviationEnvelope v n (2 * k + 1))
            linarith)
      · rw [dyadicInterpolant, ite_eq_right hhalf]
        have hchild := ih (2 * k + 1) (2 * t - 1) (by linarith) (by linarith)
        rw [hb] at hchild
        change ‖dyadicInterpolant v n (2 * k + 1) (2 * t - 1) - complexChord m b (2 * t - 1)‖ ≤ _ at hchild
        have hsplit := complexChord_midpoint_right a m b t
        calc
          _ = ‖(dyadicInterpolant v n (2 * k + 1) (2 * t - 1) - complexChord m b (2 * t - 1)) +
                ((2 - 2 * t : ℝ) : ℂ) * (m - (a + b) / 2)‖ := by rw [← hsplit]; congr 1; ring
          _ ≤ _ := (norm_add_le _ _).trans (by
            have hnorm := norm_real_mul_le (m - (a + b) / 2) (2 - 2 * t) (by linarith) (by linarith)
            have hmax := le_max_right (dyadicDeviationEnvelope v n (2 * k))
              (dyadicDeviationEnvelope v n (2 * k + 1))
            linarith)

/-- The finite interpolant agrees with the original curve at every integer
vertex, including the two endpoints. -/
theorem dyadic_interpolant_at_vertex (v : ℕ → ℂ) (n k i : ℕ) (hi : i ≤ 2 ^ n) :
    dyadicInterpolant v n k ((i : ℝ) / (2 : ℝ) ^ n) = v (k * 2 ^ n + i) := by
  induction n generalizing k i with
  | zero =>
      have hi' : i = 0 ∨ i = 1 := by
        simp only [pow_zero] at hi
        omega
      rcases hi' with rfl | rfl <;> simp [dyadicInterpolant, complexChord]
  | succ n ih =>
      have hp : (0 : ℝ) < 2 ^ n := by positivity
      by_cases hleft : i ≤ 2 ^ n
      · have ht : (i : ℝ) / (2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
          rw [pow_succ, div_le_iff₀ (by positivity)]
          have hic : (i : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hleft
          nlinarith
        rw [dyadicInterpolant, ite_eq_left ht]
        have hparam : 2 * ((i : ℝ) / (2 : ℝ) ^ (n + 1)) = (i : ℝ) / (2 : ℝ) ^ n := by
          rw [pow_succ]
          ring
        rw [hparam, ih (2 * k) i hleft]
        congr 1
        rw [pow_succ]
        ring
      · have hni : 2 ^ n ≤ i := Nat.le_of_not_ge hleft
        have ht : ¬ (i : ℝ) / (2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
          rw [not_le, lt_div_iff₀ (by positivity), pow_succ]
          have hic : (2 : ℝ) ^ n < (i : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hleft
          nlinarith
        have hj : i - 2 ^ n ≤ 2 ^ n := by rw [pow_succ] at hi; omega
        rw [dyadicInterpolant, ite_eq_right ht]
        have hparam : 2 * ((i : ℝ) / (2 : ℝ) ^ (n + 1)) - 1 =
            ((i - 2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ n := by
          rw [Nat.cast_sub hni, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
          field_simp
        rw [hparam, ih (2 * k + 1) (i - 2 ^ n) hj]
        congr 1
        rw [pow_succ]
        have he : (2 * k + 1) * 2 ^ n = k * (2 ^ n * 2) + 2 ^ n := by ring
        rw [he]
        omega

/-- Maximum deviation at the finitely many integer vertices of a dyadic interval. -/
def dyadicMaxDeviation (v : ℕ → ℂ) (n k : ℕ) : ℝ :=
  (Finset.range (2 ^ n + 1)).sup' (by simp)
    (fun i => ‖v (k * 2 ^ n + i) -
      complexChord (v (k * 2 ^ n)) (v ((k + 1) * 2 ^ n))
        ((i : ℝ) / (2 : ℝ) ^ n)‖)

theorem dyadicMaxDeviation_nonneg (v : ℕ → ℂ) (n k : ℕ) :
    0 ≤ dyadicMaxDeviation v n k := by
  unfold dyadicMaxDeviation
  apply Finset.le_sup'_of_le _ (b := 0) (by simp)
  exact norm_nonneg _

theorem dyadic_max_deviation_le_envelope (v : ℕ → ℂ) (n k : ℕ) :
    dyadicMaxDeviation v n k ≤ dyadicDeviationEnvelope v n k := by
  unfold dyadicMaxDeviation
  apply Finset.sup'_le
  intro i hi
  have hin : i ≤ 2 ^ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have ht : 0 ≤ (i : ℝ) / (2 : ℝ) ^ n := by positivity
  have ht' : (i : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hin
  have h := dyadic_interpolant_deviation_le v n k ((i : ℝ) / (2 : ℝ) ^ n) ht ht'
  rwa [dyadic_interpolant_at_vertex v n k i hin] at h

/-- Sum of the squared normalized envelopes over every nonleaf interval. -/
def dyadicEnvelopeEnergy (v : ℕ → ℂ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, k =>
      dyadicDeviationEnvelope v (n + 1) k ^ 2 / (2 : ℝ) ^ (n + 1) +
        dyadicEnvelopeEnergy v n (2 * k) + dyadicEnvelopeEnergy v n (2 * k + 1)

private theorem dyadic_envelope_local_bound (v : ℕ → ℂ) (n k : ℕ) :
    3 * (dyadicDeviationEnvelope v (n + 1) k ^ 2 / (2 : ℝ) ^ (n + 1)) ≤
      12 * dyadicRootDefect v n k +
        2 * (dyadicDeviationEnvelope v n (2 * k) ^ 2 / (2 : ℝ) ^ n +
          dyadicDeviationEnvelope v n (2 * k + 1) ^ 2 / (2 : ℝ) ^ n) := by
  let d := ‖v ((2 * k + 1) * 2 ^ n) -
    (v (k * 2 ^ (n + 1)) + v ((k + 1) * 2 ^ (n + 1))) / 2‖
  let x := dyadicDeviationEnvelope v n (2 * k)
  let y := dyadicDeviationEnvelope v n (2 * k + 1)
  have hpoly : 3 * (d + max x y) ^ 2 ≤ 12 * d ^ 2 + 4 * (x ^ 2 + y ^ 2) := by
    by_cases hxy : x ≤ y
    · rw [max_eq_right hxy]
      nlinarith [sq_nonneg (3 * d - y), sq_nonneg x]
    · rw [max_eq_left (le_of_not_ge hxy)]
      nlinarith [sq_nonneg (3 * d - x), sq_nonneg y]
  change 3 * ((d + max x y) ^ 2 / (2 : ℝ) ^ (n + 1)) ≤
    12 * (d ^ 2 / (2 : ℝ) ^ (n + 1)) +
      2 * (x ^ 2 / (2 : ℝ) ^ n + y ^ 2 / (2 : ℝ) ^ n)
  calc
    _ = (3 * (d + max x y) ^ 2) / (2 : ℝ) ^ (n + 1) := by ring
    _ ≤ (12 * d ^ 2 + 4 * (x ^ 2 + y ^ 2)) / (2 : ℝ) ^ (n + 1) :=
      div_le_div_of_nonneg_right hpoly (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- The strengthened invariant absorbs the root term when the two finite
subtrees are joined. It yields a constant twelve bound on the entire tree. -/
theorem dyadic_envelope_energy_bound_strong (v : ℕ → ℂ) (n k : ℕ) :
    dyadicEnvelopeEnergy v n k +
      2 * (dyadicDeviationEnvelope v n k ^ 2 / (2 : ℝ) ^ n) ≤
        12 * dyadicDefectEnergy v n k := by
  induction n generalizing k with
  | zero => simp [dyadicEnvelopeEnergy, dyadicDeviationEnvelope, dyadicDefectEnergy]
  | succ n ih =>
      have hl := ih (2 * k)
      have hr := ih (2 * k + 1)
      have hlocal := dyadic_envelope_local_bound v n k
      simp only [dyadicEnvelopeEnergy, dyadicDefectEnergy]
      linarith

theorem dyadic_envelope_energy_le_twelve (v : ℕ → ℂ) (n k : ℕ) :
    dyadicEnvelopeEnergy v n k ≤ 12 * dyadicDefectEnergy v n k := by
  have h := dyadic_envelope_energy_bound_strong v n k
  have hn : 0 ≤ dyadicDeviationEnvelope v n k ^ 2 / (2 : ℝ) ^ n := by positivity
  linarith

/-- A complete finite-tree interpolation bound. The constant three here is a
slightly stronger bound than the paper's four, obtained from the same midpoint
energy by a recursive envelope estimate. -/
theorem dyadic_interpolation_envelope_energy_le_three_N (v : ℕ → ℂ) (N : ℕ)
    (hv : ∀ k < N, ‖v (k + 1) - v k‖ ≤ 1)
    (hstop : ∀ k, N ≤ k → v (k + 1) = v k) (n k : ℕ) :
    dyadicEnvelopeEnergy v n k ≤ 3 * (N : ℝ) := by
  have h₁ := dyadic_envelope_energy_le_twelve v n k
  have h₂ := dyadic_defect_energy_le_support_quarter v N hv hstop n k
  linarith

/-- Sum of `E_I²/|I|` for all nonleaf intervals of the finite descendant tree,
where `E_I` is the actual finite maximum over integer vertices. -/
def dyadicMaxEnergy (v : ℕ → ℂ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, k =>
      dyadicMaxDeviation v (n + 1) k ^ 2 / (2 : ℝ) ^ (n + 1) +
        dyadicMaxEnergy v n (2 * k) + dyadicMaxEnergy v n (2 * k + 1)

theorem dyadic_max_energy_le_envelope (v : ℕ → ℂ) (n k : ℕ) :
    dyadicMaxEnergy v n k ≤ dyadicEnvelopeEnergy v n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
      have hs : dyadicMaxDeviation v (n + 1) k ^ 2 ≤
          dyadicDeviationEnvelope v (n + 1) k ^ 2 :=
        (sq_le_sq₀ (dyadicMaxDeviation_nonneg v (n + 1) k)
          (dyadicDeviationEnvelope_nonneg v (n + 1) k)).2
            (dyadic_max_deviation_le_envelope v (n + 1) k)
      have hdiv := div_le_div_of_nonneg_right hs (show 0 ≤ (2 : ℝ) ^ (n + 1) by positivity)
      exact add_le_add (add_le_add hdiv (ih (2 * k))) (ih (2 * k + 1))

/-- Actual finite maximum interpolation energy is at most `3N` on every
finite dyadic descendant tree. -/
theorem dyadic_max_interpolation_energy_le_three_N (v : ℕ → ℂ) (N : ℕ)
    (hv : ∀ k < N, ‖v (k + 1) - v k‖ ≤ 1)
    (hstop : ∀ k, N ≤ k → v (k + 1) = v k) (n k : ℕ) :
    dyadicMaxEnergy v n k ≤ 3 * (N : ℝ) :=
  (dyadic_max_energy_le_envelope v n k).trans
    (dyadic_interpolation_envelope_energy_le_three_N v N hv hstop n k)

/-- In particular the finite descendant-tree version of the paper's `4N` bound. -/
theorem dyadic_max_interpolation_energy_le_four_N (v : ℕ → ℂ) (N : ℕ)
    (hv : ∀ k < N, ‖v (k + 1) - v k‖ ≤ 1)
    (hstop : ∀ k, N ≤ k → v (k + 1) = v k) (n k : ℕ) :
    dyadicMaxEnergy v n k ≤ 4 * (N : ℝ) := by
  have h := dyadic_max_interpolation_energy_le_three_N v N hv hstop n k
  linarith [h]

end
end FreshGaussian
