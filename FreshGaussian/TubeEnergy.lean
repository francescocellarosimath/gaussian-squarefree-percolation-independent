import FreshGaussian.TubeSummation

namespace FreshGaussian

open scoped BigOperators

/-- A uniform active-length bound at each dyadic level also controls the
total number of cells, by the convergent geometric series. -/
theorem finite_dyadic_cell_card_le {ι : Type*} (F : Finset ι)
    (level : ι → ℕ) (length : ι → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hlength : ∀ i ∈ F, length i = (2 : ℝ) ^ level i)
    (hlevel : ∀ n, ∑ i ∈ F.filter (fun i => level i = n), length i ≤ L) :
    (F.card : ℝ) ≤ 2 * L := by
  have hgeo : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h := level_weighted_sum_le_tsum F level length L hL hlevel
    (fun n => (1 / 2 : ℝ) ^ n) (fun _ => by positivity) hgeo
  have hsum : (∑ i ∈ F, length i * (1 / 2 : ℝ) ^ level i) = (F.card : ℝ) := by
    calc
      _ = ∑ _i ∈ F, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hlength i hi, ← mul_pow]
        norm_num
      _ = _ := by simp
  rw [hsum, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
  norm_num at h
  linarith

/-- Adding a tube width to the chord flatness costs a uniform linear energy
budget. Only `W²≤length` is needed; the prime cutoff supplies this. -/
theorem finite_tube_flatness_energy_le {ι : Type*} (F : Finset ι)
    (level : ι → ℕ) (length beta : ι → ℝ) (W N A B : ℝ)
    (hN : 0 ≤ N) (hB : 0 ≤ B)
    (hlength : ∀ i ∈ F, length i = (2 : ℝ) ^ level i)
    (hwidth : ∀ i ∈ F, W ^ 2 ≤ length i)
    (hbeta : (∑ i ∈ F, length i * beta i ^ 2) ≤ A * N)
    (hlevel : ∀ n, ∑ i ∈ F.filter (fun i => level i = n), length i ≤ B * N) :
    (∑ i ∈ F, length i * (beta i + W / length i) ^ 2) ≤ (2 * A + 4 * B) * N := by
  have hcard := finite_dyadic_cell_card_le F level length (B * N)
    (mul_nonneg hB hN) hlength hlevel
  have hpoint : (∑ i ∈ F, length i * (beta i + W / length i) ^ 2) ≤
      2 * (∑ i ∈ F, length i * beta i ^ 2) + 2 * (F.card : ℝ) := by
    calc
      _ ≤ ∑ i ∈ F, (2 * (length i * beta i ^ 2) + 2) := by
        apply Finset.sum_le_sum
        intro i hi
        have hl : 0 < length i := by rw [hlength i hi]; positivity
        have hpoly : (beta i + W / length i) ^ 2 ≤
            2 * beta i ^ 2 + 2 * (W / length i) ^ 2 := by
          nlinarith [sq_nonneg (beta i - W / length i)]
        have hmul := mul_le_mul_of_nonneg_left hpoly hl.le
        have hsmall : length i * (W / length i) ^ 2 ≤ 1 := by
          have heq : length i * (W / length i) ^ 2 = W ^ 2 / length i := by
            field_simp
          rw [heq]
          exact (div_le_one hl).mpr (hwidth i hi)
        nlinarith
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]; simp [mul_comm]
  nlinarith

end FreshGaussian
