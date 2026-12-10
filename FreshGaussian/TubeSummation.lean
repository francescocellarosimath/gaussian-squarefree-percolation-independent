import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

namespace FreshGaussian

open scoped BigOperators

/-- Grouping a finite cell family by its level converts any nonnegative
summable level weight into a uniform bound. -/
theorem level_weighted_sum_le_tsum {ι : Type*} (F : Finset ι)
    (level : ι → ℕ) (length : ι → ℝ) (L : ℝ)
    (hL : 0 ≤ L) (hlevel : ∀ n, ∑ i ∈ F.filter (fun i => level i = n), length i ≤ L)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hsum : Summable w) :
    (∑ i ∈ F, length i * w (level i)) ≤ L * ∑' n, w n := by
  classical
  have hf : F.filter (fun i => level i ∈ F.image level) = F := by
    apply Finset.filter_eq_self.mpr
    intro i hi
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have hgroup := Finset.sum_fiberwise_eq_sum_filter F (F.image level) level
    (fun i => length i * w (level i))
  rw [hf] at hgroup
  calc
    _ = ∑ n ∈ F.image level, (∑ i ∈ F.filter (fun i => level i = n), length i) * w n := by
      rw [← hgroup]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ ≤ ∑ n ∈ F.image level, L * w n := by
      apply Finset.sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_right (hlevel n) (hw n)
    _ = L * ∑ n ∈ F.image level, w n := by rw [Finset.mul_sum]
    _ ≤ L * ∑' n, w n :=
      mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun n _ => hw n)) hL

/-- Young's inequality in the exact exponents used for the tube cells. -/
theorem sqrt_div_level_young (e : ℝ) (he : 0 ≤ e) (n : ℕ) :
    Real.sqrt e / (n : ℝ) ≤ e ^ 2 / 4 +
      (3 / 4 : ℝ) * (n : ℝ) ^ (-(4 / 3 : ℝ)) := by
  have hconj : (4 : ℝ).HolderConjugate (4 / 3) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hY := Real.young_inequality_of_nonneg (Real.sqrt_nonneg e)
    (show 0 ≤ 1 / (n : ℝ) by positivity) hconj
  have hfour : (Real.sqrt e) ^ (4 : ℝ) = e ^ 2 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    nlinarith [Real.sq_sqrt he]
  have hfrac : (1 / (n : ℝ)) ^ (4 / 3 : ℝ) =
      (n : ℝ) ^ (-(4 / 3 : ℝ)) := by
    rw [one_div, Real.rpow_neg_eq_inv_rpow]
  rw [hfour, hfrac] at hY
  convert hY using 1 <;> ring

noncomputable def tubeLevelSeries : ℝ :=
  ∑' n : ℕ, (n : ℝ) ^ (-(4 / 3 : ℝ))

theorem tubeLevelSeries_nonneg : 0 ≤ tubeLevelSeries := by
  exact tsum_nonneg (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem tube_level_weight_summable :
    Summable (fun n : ℕ => (n : ℝ) ^ (-(4 / 3 : ℝ))) := by
  exact Real.summable_nat_rpow.mpr (by norm_num)

/-- The main-term sum over every active cell is linear in the curve duration,
from its finite energy and the total active length at each level. -/
theorem finite_cell_sqrt_sum_le {ι : Type*} (F : Finset ι)
    (level : ι → ℕ) (length e : ι → ℝ) (N A B : ℝ)
    (hN : 0 ≤ N) (hB : 0 ≤ B)
    (hlength : ∀ i ∈ F, 0 ≤ length i) (he : ∀ i ∈ F, 0 ≤ e i)
    (henergy : (∑ i ∈ F, length i * e i ^ 2) ≤ A * N)
    (hlevel : ∀ n, ∑ i ∈ F.filter (fun i => level i = n), length i ≤ B * N) :
    (∑ i ∈ F, length i * (Real.sqrt (e i) / (level i : ℝ))) ≤
      (A / 4 + (3 / 4) * B * tubeLevelSeries) * N := by
  have hweight := level_weighted_sum_le_tsum F level length (B * N)
    (mul_nonneg hB hN) hlevel
    (fun n : ℕ => (n : ℝ) ^ (-(4 / 3 : ℝ)))
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _) tube_level_weight_summable
  have hpoint : (∑ i ∈ F, length i * (Real.sqrt (e i) / (level i : ℝ))) ≤
      (∑ i ∈ F, length i * e i ^ 2) / 4 +
        (3 / 4) * ∑ i ∈ F, length i * (level i : ℝ) ^ (-(4 / 3 : ℝ)) := by
    calc
      _ ≤ ∑ i ∈ F, length i * (e i ^ 2 / 4 +
          (3 / 4) * (level i : ℝ) ^ (-(4 / 3 : ℝ))) := by
        exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
          (sqrt_div_level_young (e i) (he i hi) (level i)) (hlength i hi))
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
        apply congrArg₂ (· + ·)
        · apply Finset.sum_congr rfl
          intro i _
          ring
        · apply Finset.sum_congr rfl
          intro i _
          ring
  dsimp only [tubeLevelSeries] at *
  nlinarith

noncomputable def tubeDecaySeries (a : ℝ) : ℝ :=
  ∑' n : ℕ, (2 : ℝ) ^ (-(n : ℝ) / a)

theorem tube_decay_weight_summable (a : ℝ) (ha : 0 < a) :
    Summable (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ) / a)) := by
  have hr : (2 : ℝ) ^ (-1 / a) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) ha)
  have hgeo := summable_geometric_of_lt_one
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-1 / a)) hr
  have heq : (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ) / a)) =
      fun n : ℕ => ((2 : ℝ) ^ (-1 / a)) ^ n := by
    funext n
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [heq]
  exact hgeo

theorem tubeDecaySeries_nonneg (a : ℝ) : 0 ≤ tubeDecaySeries a :=
  tsum_nonneg (fun _ => Real.rpow_nonneg (by norm_num) _)

noncomputable def tubeAggregationConstant (A B : ℝ) : ℝ :=
  A / 4 + (3 / 4) * B * tubeLevelSeries +
    B * tubeDecaySeries 8 + B * tubeDecaySeries 10

/-- Summing the local incidence estimates is uniform in the active family,
its levels, and its duration. The constants depend only on its two budgets. -/
theorem finite_cell_local_sum_le {ι : Type*} (F : Finset ι)
    (level : ι → ℕ) (length e count : ι → ℝ) (N A B C : ℝ) (J : ℕ)
    (hN : 0 ≤ N) (hB : 0 ≤ B) (hC : 0 ≤ C) (hJ : 1 ≤ J)
    (hlength : ∀ i ∈ F, 0 ≤ length i) (he : ∀ i ∈ F, 0 ≤ e i)
    (henergy : (∑ i ∈ F, length i * e i ^ 2) ≤ A * N)
    (hlevel : ∀ n, ∑ i ∈ F.filter (fun i => level i = n), length i ≤ B * N)
    (hlocal : ∀ i ∈ F, count i ≤ C *
      (length i * (Real.sqrt (e i) / (level i : ℝ)) +
        length i * (2 : ℝ) ^ (-(level i : ℝ) / 8) +
        (length i / (J : ℝ)) * (2 : ℝ) ^ (-(level i : ℝ) / 10))) :
    (∑ i ∈ F, count i) ≤ C * tubeAggregationConstant A B * N := by
  have hmain := finite_cell_sqrt_sum_le F level length e N A B hN hB
    hlength he henergy hlevel
  have hdecay8 := level_weighted_sum_le_tsum F level length (B * N)
    (mul_nonneg hB hN) hlevel (fun n => (2 : ℝ) ^ (-(n : ℝ) / 8))
    (fun _ => Real.rpow_nonneg (by norm_num) _) (tube_decay_weight_summable 8 (by norm_num))
  have hdecay10 := level_weighted_sum_le_tsum F level length (B * N)
    (mul_nonneg hB hN) hlevel (fun n => (2 : ℝ) ^ (-(n : ℝ) / 10))
    (fun _ => Real.rpow_nonneg (by norm_num) _) (tube_decay_weight_summable 10 (by norm_num))
  have hJr : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hsum : (∑ i ∈ F, count i) ≤ C *
      ((∑ i ∈ F, length i * (Real.sqrt (e i) / (level i : ℝ))) +
        (∑ i ∈ F, length i * (2 : ℝ) ^ (-(level i : ℝ) / 8)) +
        ∑ i ∈ F, length i * (2 : ℝ) ^ (-(level i : ℝ) / 10)) := by
    calc
      _ ≤ ∑ i ∈ F, C *
          (length i * (Real.sqrt (e i) / (level i : ℝ)) +
            length i * (2 : ℝ) ^ (-(level i : ℝ) / 8) +
            (length i / (J : ℝ)) * (2 : ℝ) ^ (-(level i : ℝ) / 10)) :=
        Finset.sum_le_sum hlocal
      _ ≤ ∑ i ∈ F, C *
          (length i * (Real.sqrt (e i) / (level i : ℝ)) +
            length i * (2 : ℝ) ^ (-(level i : ℝ) / 8) +
            length i * (2 : ℝ) ^ (-(level i : ℝ) / 10)) := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ hC
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (div_le_self (hlength i hi) hJr) (Real.rpow_nonneg (by norm_num) _))
      _ = _ := by simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  apply hsum.trans
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hmain hdecay8) hdecay10) hC)
  apply le_of_eq
  unfold tubeAggregationConstant tubeDecaySeries
  ring

end FreshGaussian
