import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Finite scalar summation of the two local prime-band bounds. -/
namespace FreshGaussian

open scoped BigOperators
noncomputable section

/-- Finite geometric tails, including arbitrary omitted indices. -/
theorem finite_geometric_tail_le (S : Finset ℕ) (r : ℝ) (m : ℕ)
    (hr : 0 ≤ r) (hr1 : r < 1) (hm : ∀ s ∈ S, m ≤ s) :
    ∑ s ∈ S, r ^ s ≤ r ^ m / (1 - r) := by
  classical
  let M := max (S.sup id + 1) m
  have hsub : S ⊆ Finset.Ico m M := by
    intro s hs
    exact Finset.mem_Ico.mpr ⟨hm s hs,
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hs)).trans_le (Nat.le_max_left _ _)⟩
  have hsum : (∑ s ∈ S, r ^ s) ≤ ∑ s ∈ Finset.Ico m M, r ^ s :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => pow_nonneg hr s)
  have hg := geom_sum_Ico_mul_neg r (Nat.le_max_right (S.sup id + 1) m)
  apply (le_div_iff₀ (by linarith : 0 < 1 - r)).mpr
  have hh := mul_le_mul_of_nonneg_right hsum (by linarith : 0 ≤ 1 - r)
  rw [hg] at hh
  linarith [pow_nonneg hr M]

/-- Increasing dyadic prefixes are controlled by their last scale. -/
theorem finite_two_pow_prefix_le (S : Finset ℕ) (m : ℕ)
    (hm : ∀ s ∈ S, s ≤ m) :
    ∑ s ∈ S, (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (m + 1) := by
  have hsub : S ⊆ Finset.range (m + 1) := by
    intro s hs
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hm s hs))
  have hsum : (∑ s ∈ S, (2 : ℝ) ^ s) ≤ ∑ s ∈ Finset.range (m + 1), (2 : ℝ) ^ s :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => by positivity)
  have hg := geom_sum_mul (2 : ℝ) (m + 1)
  norm_num at hg
  linarith

/-- The geometric minimum is summable uniformly in the location of its
crossing point.  All indices and sums are finite. -/
theorem finite_dyadic_min_le_four_sqrt (S : Finset ℕ) (ell e : ℝ)
    (hell : 0 < ell) (he : 0 ≤ e) :
    ∑ s ∈ S, min ((2 : ℝ) ^ s / ell) (e * ell / (2 : ℝ) ^ s) ≤
      4 * Real.sqrt e := by
  classical
  have hsqrt : 0 ≤ Real.sqrt e := Real.sqrt_nonneg e
  have hsq : Real.sqrt e ^ 2 = e := Real.sq_sqrt he
  by_cases he0 : e = 0
  · subst e
    simp only [zero_mul, zero_div, Real.sqrt_zero, mul_zero]
    exact Finset.sum_nonpos (fun s _ => min_le_right _ _)
  have hsqrtpos : 0 < Real.sqrt e := Real.sqrt_pos.2 (lt_of_le_of_ne he (Ne.symm he0))
  let a := ell * Real.sqrt e
  have ha : 0 < a := mul_pos hell hsqrtpos
  by_cases ha1 : 1 ≤ a
  · obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near ha1 (by norm_num : (1 : ℝ) < 2)
    let L := S.filter (fun s => s ≤ j)
    let H := S.filter (fun s => j < s)
    have hsplit : (∑ s ∈ S, min ((2 : ℝ) ^ s / ell) (e * ell / (2 : ℝ) ^ s)) =
        (∑ s ∈ L, min ((2 : ℝ) ^ s / ell) (e * ell / (2 : ℝ) ^ s)) +
        ∑ s ∈ H, min ((2 : ℝ) ^ s / ell) (e * ell / (2 : ℝ) ^ s) := by
      simpa only [L, H, not_le] using (Finset.sum_filter_add_sum_filter_not S
        (fun s => s ≤ j) (fun s => min ((2 : ℝ) ^ s / ell) (e * ell / (2 : ℝ) ^ s))).symm
    have hL : (∑ s ∈ L, min ((2 : ℝ) ^ s / ell) (e * ell / (2 : ℝ) ^ s)) ≤
        2 * Real.sqrt e := by
      calc
        _ ≤ ∑ s ∈ L, (2 : ℝ) ^ s / ell := Finset.sum_le_sum (fun _ _ => min_le_left _ _)
        _ = (∑ s ∈ L, (2 : ℝ) ^ s) / ell := by rw [Finset.sum_div]
        _ ≤ (2 : ℝ) ^ (j + 1) / ell :=
          div_le_div_of_nonneg_right (finite_two_pow_prefix_le L j
            (fun s hs => (Finset.mem_filter.mp hs).2)) hell.le
        _ ≤ 2 * Real.sqrt e := by
          apply (div_le_iff₀ hell).mpr
          rw [pow_succ]
          dsimp [a] at hj
          nlinarith
    have hH : (∑ s ∈ H, min ((2 : ℝ) ^ s / ell) (e * ell / (2 : ℝ) ^ s)) ≤
        2 * Real.sqrt e := by
      have ht := finite_geometric_tail_le H (1 / 2 : ℝ) (j + 1) (by norm_num)
        (by norm_num) (fun s hs => by have := (Finset.mem_filter.mp hs).2; omega)
      calc
        _ ≤ ∑ s ∈ H, e * ell / (2 : ℝ) ^ s := Finset.sum_le_sum (fun _ _ => min_le_right _ _)
        _ = e * ell * ∑ s ∈ H, (1 / 2 : ℝ) ^ s := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          rw [div_pow, one_pow]
          ring
        _ ≤ e * ell * ((1 / 2 : ℝ) ^ (j + 1) / (1 - 1 / 2)) :=
          mul_le_mul_of_nonneg_left ht (mul_nonneg he hell.le)
        _ ≤ 2 * Real.sqrt e := by
          rw [div_pow, one_pow, pow_succ]
          have hp : 0 < (2 : ℝ) ^ j := by positivity
          have hjr : a < (2 : ℝ) ^ j * 2 := by simpa only [pow_succ] using hj'
          have haexpr : e * ell = Real.sqrt e * a := by dsimp [a]; nlinarith [hsq]
          rw [haexpr]
          have hexpr : Real.sqrt e * a * (1 / ((2 : ℝ) ^ j * 2) / (1 - 1 / 2)) =
              Real.sqrt e * a / (2 : ℝ) ^ j := by field_simp; norm_num
          rw [hexpr]
          apply (div_le_iff₀ hp).mpr
          nlinarith
    rw [hsplit]
    linarith
  · have ht := finite_geometric_tail_le S (1 / 2 : ℝ) 0 (by norm_num) (by norm_num)
      (fun s _ => Nat.zero_le s)
    calc
      _ ≤ ∑ s ∈ S, e * ell / (2 : ℝ) ^ s := Finset.sum_le_sum (fun _ _ => min_le_right _ _)
      _ = e * ell * ∑ s ∈ S, (1 / 2 : ℝ) ^ s := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        rw [div_pow, one_pow]
        ring
      _ ≤ e * ell * ((1 / 2 : ℝ) ^ 0 / (1 - 1 / 2)) :=
        mul_le_mul_of_nonneg_left ht (mul_nonneg he hell.le)
      _ ≤ 4 * Real.sqrt e := by
        norm_num
        have haexpr : e * ell = Real.sqrt e * a := by dsimp [a]; nlinarith [hsq]
        rw [haexpr]
        nlinarith

/-- The high-band sieve error has the paper's `2^(-n/8)` decay. -/
theorem finite_high_band_error_le (S : Finset ℕ) (n : ℕ)
    (hhigh : ∀ s ∈ S, 9 * n ≤ 10 * s) :
    ∑ s ∈ S, ((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ s) ^ (-(5 / 4 : ℝ)) ≤
      ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) / 8)) /
        (1 - (2 : ℝ) ^ (-(5 / 4 : ℝ))) := by
  let r : ℝ := (2 : ℝ) ^ (-(5 / 4 : ℝ))
  let m : ℕ := (9 * n + 9) / 10
  have hr : 0 ≤ r := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hm : ∀ s ∈ S, m ≤ s := by intro s hs; have := hhigh s hs; dsimp [m]; omega
  have ht := finite_geometric_tail_le S r m hr hr1 hm
  have hmreal : 9 * (n : ℝ) ≤ 10 * (m : ℝ) := by
    have hh : 9 * n ≤ 10 * m := by dsimp [m]; omega
    exact_mod_cast hh
  have heq : ∀ s : ℕ, ((2 : ℝ) ^ s) ^ (-(5 / 4 : ℝ)) = r ^ s := by
    intro s
    dsimp [r]
    rw [← Real.rpow_natCast_mul (by norm_num),
      ← Real.rpow_mul_natCast (by norm_num)]
    congr 1
    ring
  have hscale : ((2 : ℝ) ^ n) ^ 2 * r ^ m ≤
      (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) / 8) := by
    have hp : ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ ((n : ℝ) * 2) := by
      simpa only [Nat.cast_ofNat, Real.rpow_natCast] using
        (Real.rpow_mul_natCast (x := (2 : ℝ)) (by norm_num) (n : ℝ) 2).symm
    have hq : r ^ m = (2 : ℝ) ^ (-(5 / 4 : ℝ) * (m : ℝ)) :=
      (Real.rpow_mul_natCast (by norm_num) _ m).symm
    rw [hp, hq, ← Real.rpow_add (by norm_num), ← Real.rpow_natCast (2 : ℝ) n,
      ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc
    _ = ((2 : ℝ) ^ n) ^ 2 * ∑ s ∈ S, r ^ s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun s _ => by rw [heq s])
    _ ≤ ((2 : ℝ) ^ n) ^ 2 * (r ^ m / (1 - r)) :=
      mul_le_mul_of_nonneg_left ht (sq_nonneg _)
    _ = (((2 : ℝ) ^ n) ^ 2 * r ^ m) / (1 - r) := by ring
    _ ≤ ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) / 8)) / (1 - r) :=
      div_le_div_of_nonneg_right hscale (by linarith)

/-- Below the high-band cutoff, the band bound alone gives geometric decay. -/
theorem finite_low_band_le (S : Finset ℕ) (n J : ℕ) (hJ : 0 < J)
    (hlow : ∀ s ∈ S, 10 * s < 9 * n) (hband : ∀ s ∈ S, J ≤ s) :
    ∑ s ∈ S, (2 : ℝ) ^ s / (s : ℝ) ≤
      2 * ((2 : ℝ) ^ n / (J : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) / 10) := by
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  let m := (9 * n) / 10
  have hm : ∀ s ∈ S, s ≤ m := by intro s hs; have := hlow s hs; dsimp [m]; omega
  have hmreal : (m : ℝ) ≤ 9 * (n : ℝ) / 10 := by
    have hh : 10 * m ≤ 9 * n := by dsimp [m]; omega
    have hh' : 10 * (m : ℝ) ≤ 9 * (n : ℝ) := by exact_mod_cast hh
    linarith
  have hpower : (2 : ℝ) ^ (m + 1) ≤
      2 * (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) / 10) := by
    rw [← Real.rpow_natCast (2 : ℝ) (m + 1), ← Real.rpow_natCast (2 : ℝ) n]
    have he : 2 * (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 10) =
        (2 : ℝ) ^ (1 + (n : ℝ) - (n : ℝ) / 10) := by
      have h1 := Real.rpow_add (x := (2 : ℝ)) (by norm_num) (1 : ℝ) (n : ℝ)
      rw [Real.rpow_one] at h1
      rw [← h1, ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    rw [he]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  calc
    _ ≤ ∑ s ∈ S, (2 : ℝ) ^ s / (J : ℝ) := by
      apply Finset.sum_le_sum
      intro s hs
      apply div_le_div_of_nonneg_left (by positivity) hJr
      exact_mod_cast hband s hs
    _ = (∑ s ∈ S, (2 : ℝ) ^ s) / (J : ℝ) := by rw [Finset.sum_div]
    _ ≤ (2 : ℝ) ^ (m + 1) / (J : ℝ) :=
      div_le_div_of_nonneg_right (finite_two_pow_prefix_le S m hm) hJr.le
    _ ≤ (2 * (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) / 10)) / (J : ℝ) :=
      div_le_div_of_nonneg_right hpower hJr.le
    _ = _ := by ring

/-- High-band main terms use the geometric minimum and retain the `1/n`. -/
theorem finite_high_band_main_le (S : Finset ℕ) (n J : ℕ) (e : ℝ)
    (hn : 0 < n) (hJ : 0 < J) (he : 0 ≤ e)
    (hhigh : ∀ s ∈ S, 9 * n ≤ 10 * s) (hband : ∀ s ∈ S, J ≤ s) :
    ∑ s ∈ S, min ((2 : ℝ) ^ s / (s : ℝ))
      (e * ((2 : ℝ) ^ n) ^ 2 / ((2 : ℝ) ^ s * (s : ℝ))) ≤
      8 * (2 : ℝ) ^ n * Real.sqrt e / (n : ℝ) := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hell : 0 < (2 : ℝ) ^ n := by positivity
  have hpoint : ∀ s ∈ S,
      min ((2 : ℝ) ^ s / (s : ℝ))
        (e * ((2 : ℝ) ^ n) ^ 2 / ((2 : ℝ) ^ s * (s : ℝ))) ≤
      (2 * (2 : ℝ) ^ n / (n : ℝ)) *
        min ((2 : ℝ) ^ s / (2 : ℝ) ^ n) (e * (2 : ℝ) ^ n / (2 : ℝ) ^ s) := by
    intro s hs
    have hsr : 0 < (s : ℝ) := by exact_mod_cast hJ.trans_le (hband s hs)
    have heq : min ((2 : ℝ) ^ s / (s : ℝ))
        (e * ((2 : ℝ) ^ n) ^ 2 / ((2 : ℝ) ^ s * (s : ℝ))) =
        ((2 : ℝ) ^ n / (s : ℝ)) *
          min ((2 : ℝ) ^ s / (2 : ℝ) ^ n) (e * (2 : ℝ) ^ n / (2 : ℝ) ^ s) := by
      rw [mul_min_of_nonneg _ _ (div_nonneg hell.le hsr.le)]
      congr 1 <;> field_simp
    rw [heq]
    apply mul_le_mul_of_nonneg_right _ (le_min (by positivity) (by positivity))
    apply (div_le_div_iff₀ hsr hnr).mpr
    have hh : 9 * (n : ℝ) ≤ 10 * (s : ℝ) := by exact_mod_cast hhigh s hs
    nlinarith
  calc
    _ ≤ ∑ s ∈ S, (2 * (2 : ℝ) ^ n / (n : ℝ)) *
        min ((2 : ℝ) ^ s / (2 : ℝ) ^ n) (e * (2 : ℝ) ^ n / (2 : ℝ) ^ s) :=
      Finset.sum_le_sum hpoint
    _ = (2 * (2 : ℝ) ^ n / (n : ℝ)) *
        ∑ s ∈ S, min ((2 : ℝ) ^ s / (2 : ℝ) ^ n) (e * (2 : ℝ) ^ n / (2 : ℝ) ^ s) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * (2 : ℝ) ^ n / (n : ℝ)) * (4 * Real.sqrt e) :=
      mul_le_mul_of_nonneg_left (finite_dyadic_min_le_four_sqrt S _ e hell he) (by positivity)
    _ = _ := by ring

/-- One absolute constant absorbs the three independently summed terms. -/
def tubeBandConstant : ℝ := 10 + 1 / (1 - (2 : ℝ) ^ (-(5 / 4 : ℝ)))

theorem tubeBandConstant_pos : 0 < tubeBandConstant := by
  have hr : (2 : ℝ) ^ (-(5 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  unfold tubeBandConstant
  positivity

/-- The local band estimate and the local sector estimate are separate
hypotheses.  The first is used by itself on low bands, while their minimum is
used on high bands.  No final per-cell estimate is assumed. -/
theorem finite_tube_band_summation (S : Finset ℕ) (n J : ℕ) (e C : ℝ)
    (a : ℕ → ℝ) (hJ : 4 ≤ J) (hnJ : J ≤ n) (he : 0 ≤ e) (hC : 0 ≤ C)
    (hsupport : ∀ s ∈ S, J ≤ s ∧ s ≤ n)
    (hBand : ∀ s ∈ S, a s ≤ C * ((2 : ℝ) ^ s / (s : ℝ)))
    (hSector : ∀ s ∈ S, a s ≤ C *
      (e * ((2 : ℝ) ^ n) ^ 2 / ((2 : ℝ) ^ s * (s : ℝ)) +
        ((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ s) ^ (-(5 / 4 : ℝ)))) :
    ∑ s ∈ S, a s ≤ C * tubeBandConstant *
      ((2 : ℝ) ^ n * Real.sqrt e / (n : ℝ) +
        (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) / 8) +
        ((2 : ℝ) ^ n / (J : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) / 10)) := by
  classical
  have hJn : 0 < J := by omega
  have hnn : 0 < n := by omega
  let H := S.filter (fun s => 9 * n ≤ 10 * s)
  let L := S.filter (fun s => 10 * s < 9 * n)
  let A : ℝ := (2 : ℝ) ^ n * Real.sqrt e / (n : ℝ)
  let B : ℝ := (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) / 8)
  let D : ℝ := ((2 : ℝ) ^ n / (J : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) / 10)
  let r : ℝ := (2 : ℝ) ^ (-(5 / 4 : ℝ))
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hHmain := finite_high_band_main_le H n J e hnn hJn he
    (fun s hs => (Finset.mem_filter.mp hs).2)
    (fun s hs => (hsupport s (Finset.mem_filter.mp hs).1).1)
  have hHerr := finite_high_band_error_le H n (fun s hs => (Finset.mem_filter.mp hs).2)
  have hLmain := finite_low_band_le L n J hJn
    (fun s hs => (Finset.mem_filter.mp hs).2)
    (fun s hs => (hsupport s (Finset.mem_filter.mp hs).1).1)
  have hH : (∑ s ∈ H, a s) ≤ C * (8 * A + B / (1 - r)) := by
    have hlocal : ∀ s ∈ H, a s ≤ C *
        min ((2 : ℝ) ^ s / (s : ℝ))
          (e * ((2 : ℝ) ^ n) ^ 2 / ((2 : ℝ) ^ s * (s : ℝ))) +
          C * (((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ s) ^ (-(5 / 4 : ℝ))) := by
      intro s hs
      have hsS := (Finset.mem_filter.mp hs).1
      have herr : 0 ≤ ((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ s) ^ (-(5 / 4 : ℝ)) := by positivity
      by_cases hm : (2 : ℝ) ^ s / (s : ℝ) ≤
          e * ((2 : ℝ) ^ n) ^ 2 / ((2 : ℝ) ^ s * (s : ℝ))
      · rw [min_eq_left hm]
        exact (hBand s hsS).trans (le_add_of_nonneg_right (mul_nonneg hC herr))
      · rw [min_eq_right (le_of_not_ge hm)]
        simpa only [mul_add] using hSector s hsS
    calc
      _ ≤ ∑ s ∈ H, (C * min ((2 : ℝ) ^ s / (s : ℝ))
          (e * ((2 : ℝ) ^ n) ^ 2 / ((2 : ℝ) ^ s * (s : ℝ))) +
          C * (((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ s) ^ (-(5 / 4 : ℝ)))) :=
        Finset.sum_le_sum hlocal
      _ = C * ((∑ s ∈ H, min ((2 : ℝ) ^ s / (s : ℝ))
          (e * ((2 : ℝ) ^ n) ^ 2 / ((2 : ℝ) ^ s * (s : ℝ)))) +
          ∑ s ∈ H, ((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ s) ^ (-(5 / 4 : ℝ))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
      _ ≤ C * (8 * A + B / (1 - r)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply add_le_add
        · convert hHmain using 1; dsimp [A]; ring
        · exact hHerr
  have hL : (∑ s ∈ L, a s) ≤ C * (2 * D) := by
    calc
      _ ≤ ∑ s ∈ L, C * ((2 : ℝ) ^ s / (s : ℝ)) :=
        Finset.sum_le_sum (fun s hs => hBand s (Finset.mem_filter.mp hs).1)
      _ = C * ∑ s ∈ L, (2 : ℝ) ^ s / (s : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ C * (2 * D) := by
        apply mul_le_mul_of_nonneg_left _ hC
        convert hLmain using 1; dsimp [D]; ring
  have hsplit : (∑ s ∈ S, a s) = (∑ s ∈ H, a s) + ∑ s ∈ L, a s := by
    simpa only [H, L, not_le] using
      (Finset.sum_filter_add_sum_filter_not S (fun s => 9 * n ≤ 10 * s) a).symm
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hInv : 0 ≤ 1 / (1 - r) := by positivity
  have hK8 : 8 ≤ tubeBandConstant := by change 8 ≤ 10 + 1 / (1 - r); linarith
  have hK2 : 2 ≤ tubeBandConstant := by change 2 ≤ 10 + 1 / (1 - r); linarith
  have hKI : 1 / (1 - r) ≤ tubeBandConstant := by
    change 1 / (1 - r) ≤ 10 + 1 / (1 - r)
    linarith
  have hcoeff : 8 * A + B / (1 - r) + 2 * D ≤ tubeBandConstant * (A + B + D) := by
    have h1 := mul_le_mul_of_nonneg_right hK8 hA0
    have h2 := mul_le_mul_of_nonneg_right hKI hB0
    have h3 := mul_le_mul_of_nonneg_right hK2 hD0
    calc
      _ = 8 * A + (1 / (1 - r)) * B + 2 * D := by ring
      _ ≤ tubeBandConstant * A + tubeBandConstant * B + tubeBandConstant * D :=
        add_le_add (add_le_add h1 h2) h3
      _ = _ := by ring
  change (∑ s ∈ S, a s) ≤ C * tubeBandConstant * (A + B + D)
  calc
    _ = (∑ s ∈ H, a s) + ∑ s ∈ L, a s := hsplit
    _ ≤ C * (8 * A + B / (1 - r)) + C * (2 * D) := add_le_add hH hL
    _ = C * (8 * A + B / (1 - r) + 2 * D) := by ring
    _ ≤ C * (tubeBandConstant * (A + B + D)) := mul_le_mul_of_nonneg_left hcoeff hC
    _ = _ := by ring

end
end FreshGaussian
