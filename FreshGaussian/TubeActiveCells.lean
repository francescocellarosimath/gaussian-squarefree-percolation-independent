import FreshGaussian.TubeIncidence
import Mathlib.Data.Int.Interval

/-! # Finite counts of active cells in the two integer grids -/

open scoped BigOperators

namespace FreshGaussian

/-- A fixed mesh has at most `N/L+2` cells whose interiors meet `[0,N]`.
This proof only compares the smallest and largest integer cell indices. -/
theorem card_integer_cells_overlap_le
    (S : Finset ℤ) (a L N : ℝ) (hL : 0 < L) (hN : 0 ≤ N)
    (hS : ∀ i ∈ S, a + (i : ℝ) * L < N ∧ 0 < a + ((i : ℝ) + 1) * L) :
    (S.card : ℝ) ≤ N / L + 2 := by
  classical
  by_cases hne : S.Nonempty
  · let lo := S.min' hne
    let hi := S.max' hne
    have hlo : lo ∈ S := Finset.min'_mem S hne
    have hhi : hi ∈ S := Finset.max'_mem S hne
    have hlohi : lo ≤ hi := Finset.min'_le _ _ hhi
    have hsub : S ⊆ Finset.Icc lo hi := by
      intro i hiS
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hiS, Finset.le_max' _ _ hiS⟩
    have hcard : (S.card : ℤ) ≤ hi + 1 - lo := by
      calc
        _ ≤ ((Finset.Icc lo hi).card : ℤ) := by exact_mod_cast Finset.card_le_card hsub
        _ = _ := Int.card_Icc_of_le lo hi (by omega)
    have hcardR : (S.card : ℝ) ≤ (hi : ℝ) + 1 - (lo : ℝ) := by exact_mod_cast hcard
    have hmul := mul_le_mul_of_nonneg_right hcardR hL.le
    have hleft := (hS hi hhi).1
    have hright := (hS lo hlo).2
    have hbound : (S.card : ℝ) * L ≤ N + 2 * L := by nlinarith
    calc
      _ ≤ (N + 2 * L) / L := (le_div_iff₀ hL).mpr hbound
      _ = _ := by field_simp
  · have hzero : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp only [hzero, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Active cells at a fixed level and grid label. -/
def tubeCellsLevelLabel (C : Finset TubeCell) (n : ℕ) (j : Fin 2) : Finset TubeCell :=
  C.filter (fun c => c.level = n ∧ c.label = j)

/-- The paper's active-cell count, uniformly in both integer offsets. -/
theorem tubeCell_card_level_label_le
    (C : Finset TubeCell) (N : ℝ) (n : ℕ) (j : Fin 2) (hN : 0 ≤ N)
    (hsupport : ∀ c ∈ C, c.left < N ∧ 0 < c.right) :
    ((tubeCellsLevelLabel C n j).card : ℝ) ≤ N / (2 : ℝ) ^ n + 2 := by
  classical
  let A := tubeCellsLevelLabel C n j
  let S := A.image TubeCell.index
  have hinj : Set.InjOn TubeCell.index (A : Set TubeCell) := by
    intro c hc d hd hidx
    have hc' := (Finset.mem_filter.mp hc).2
    have hd' := (Finset.mem_filter.mp hd).2
    cases c
    cases d
    simp_all
  have hcard : S.card = A.card := Finset.card_image_iff.mpr hinj
  rw [← hcard]
  apply card_integer_cells_overlap_le S (gridOffset n j : ℝ) ((2 : ℝ) ^ n) N
    (pow_pos (by norm_num) _) hN
  intro i hi
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hi
  have hcmem := (Finset.mem_filter.mp hc).1
  have hc' := (Finset.mem_filter.mp hc).2
  have hs := hsupport c hcmem
  simpa only [TubeCell.left, TubeCell.right, gridEndpoint, hc'.1, hc'.2, Int.cast_add,
    Int.cast_mul, dyadicScale, Int.cast_pow, Int.cast_ofNat, Int.cast_one] using hs

/-- Cells of one level, with both grid labels retained. -/
def tubeCellsLevel (C : Finset TubeCell) (n : ℕ) : Finset TubeCell :=
  C.filter (fun c => c.level = n)

/-- The two labelled grids together have total active length at most
`2N+4*2^n` at one level. -/
theorem sum_tubeCell_length_level_le_explicit
    (C : Finset TubeCell) (N : ℝ) (n : ℕ) (hN : 0 ≤ N)
    (hsupport : ∀ c ∈ C, c.left < N ∧ 0 < c.right) :
    (∑ c ∈ tubeCellsLevel C n, c.length) ≤ 2 * N + 4 * (2 : ℝ) ^ n := by
  classical
  let A := tubeCellsLevel C n
  have hcard : A.card = ∑ j : Fin 2, (tubeCellsLevelLabel C n j).card := by
    have hf := Finset.card_eq_sum_card_fiberwise
      (s := A) (t := (Finset.univ : Finset (Fin 2))) (f := TubeCell.label)
      (fun _ _ => Finset.mem_univ _)
    rw [hf]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ext c
    simp only [A, tubeCellsLevel, tubeCellsLevelLabel, Finset.mem_filter, and_assoc]
  have hcount : (A.card : ℝ) ≤ 2 * (N / (2 : ℝ) ^ n + 2) := by
    rw [hcard, Nat.cast_sum]
    calc
      _ ≤ ∑ _j : Fin 2, (N / (2 : ℝ) ^ n + 2) := by
        exact Finset.sum_le_sum (fun j _ => tubeCell_card_level_label_le C N n j hN hsupport)
      _ = _ := by simp; ring
  have hsum : (∑ c ∈ tubeCellsLevel C n, c.length) = (A.card : ℝ) * (2 : ℝ) ^ n := by
    calc
      _ = ∑ _c ∈ A, (2 : ℝ) ^ n := by
        apply Finset.sum_congr rfl
        intro c hc
        have hc' := (Finset.mem_filter.mp hc).2
        simp only [TubeCell.length, hc']
      _ = _ := by simp
  rw [hsum]
  have hL : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_right hcount hL.le
  have hdiv : N / (2 : ℝ) ^ n * (2 : ℝ) ^ n = N := div_mul_cancel₀ N hL.ne'
  nlinarith

/-- The uniform `66N` length bound used when summing the local tube counts.
All cells of an active family have length less than `16N`. -/
theorem sum_tubeCell_length_level_le
    (C : Finset TubeCell) (N : ℝ) (n : ℕ) (hN : 0 ≤ N)
    (hsupport : ∀ c ∈ C, c.left < N ∧ 0 < c.right)
    (hscale : ∀ c ∈ C, c.length < 16 * N) :
    (∑ c ∈ tubeCellsLevel C n, c.length) ≤ 66 * N := by
  classical
  by_cases hne : (tubeCellsLevel C n).Nonempty
  · obtain ⟨c, hc⟩ := hne
    have hc' := (Finset.mem_filter.mp hc).2
    have hL : (2 : ℝ) ^ n < 16 * N := by
      simpa only [TubeCell.length, hc'] using hscale c (Finset.mem_filter.mp hc).1
    exact (sum_tubeCell_length_level_le_explicit C N n hN hsupport).trans (by linarith)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    positivity

end FreshGaussian
