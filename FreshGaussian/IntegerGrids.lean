import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Parity
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Tactic

/-!
# The paper's two integer dyadic grids

Only nonnegative levels occur.  A recursive integer offset avoids introducing
rational endpoints; `three_mul_gridOffset` identifies it with the formula in
the paper.  Grid labels `0` and `1` give the two grids used there.
-/

namespace FreshGaussian

/-- The integer length of a cell at nonnegative level `n`. -/
def dyadicScale (n : ℕ) : ℤ := 2 ^ n

/-- Integer version of `j * (((-2)^n - 1) / 3)`. -/
def gridOffset : ℕ → ℤ → ℤ
  | 0, _ => 0
  | n + 1, j => gridOffset n j - j * (-2) ^ n

/-- The `m`th endpoint of the level `n` grid labelled by `j`. -/
def gridEndpoint (n : ℕ) (j m : ℤ) : ℤ :=
  gridOffset n j + m * dyadicScale n

/-- A closed cell of an integer dyadic grid. -/
def gridCell (n : ℕ) (j m : ℤ) : Set ℝ :=
  Set.Icc (gridEndpoint n j m : ℝ) (gridEndpoint n j (m + 1) : ℝ)

@[simp] theorem dyadicScale_zero : dyadicScale 0 = 1 := rfl

@[simp] theorem dyadicScale_succ (n : ℕ) :
    dyadicScale (n + 1) = 2 * dyadicScale n := by
  simp [dyadicScale, pow_succ, mul_comm]

theorem dyadicScale_pos (n : ℕ) : 0 < dyadicScale n := by
  exact pow_pos (by norm_num) n

@[simp] theorem gridOffset_zero (j : ℤ) : gridOffset 0 j = 0 := rfl

@[simp] theorem gridOffset_succ (n : ℕ) (j : ℤ) :
    gridOffset (n + 1) j - gridOffset n j = -j * (-2) ^ n := by
  simp only [gridOffset]
  ring

@[simp] theorem gridOffset_label_zero (n : ℕ) : gridOffset n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [gridOffset, ih]

/-- This identity proves both the explicit paper formula and its integrality. -/
theorem three_mul_gridOffset (n : ℕ) (j : ℤ) :
    3 * gridOffset n j = j * ((-2) ^ n - 1) := by
  induction n with
  | zero => simp [gridOffset]
  | succ n ih =>
    simp only [gridOffset, mul_sub, ih, pow_succ]
    ring

/-- The quotient formula is exact because the numerator is divisible by three. -/
theorem gridOffset_eq_div (n : ℕ) (j : ℤ) :
    gridOffset n j = (j * ((-2) ^ n - 1)) / 3 := by
  rw [← three_mul_gridOffset]
  omega

theorem three_dvd_offset_numerator (n : ℕ) :
    (3 : ℤ) ∣ (-2) ^ n - 1 := by
  exact ⟨gridOffset n 1, by simpa [mul_comm] using (three_mul_gridOffset n 1).symm⟩

@[simp] theorem gridEndpoint_zero_level (j m : ℤ) :
    gridEndpoint 0 j m = m := by
  simp [gridEndpoint]

@[simp] theorem gridEndpoint_label_zero (n : ℕ) (m : ℤ) :
    gridEndpoint n 0 m = m * dyadicScale n := by
  simp [gridEndpoint]

theorem gridEndpoint_step (n : ℕ) (j m : ℤ) :
    gridEndpoint n j (m + 1) - gridEndpoint n j m = dyadicScale n := by
  dsimp [gridEndpoint]
  ring

theorem gridEndpoint_strictMono (n : ℕ) (j : ℤ) :
    StrictMono (gridEndpoint n j) := by
  intro m k hmk
  dsimp [gridEndpoint]
  have h := mul_lt_mul_of_pos_right hmk (dyadicScale_pos n)
  linarith

theorem neg_two_pow (n : ℕ) :
    (-2 : ℤ) ^ n = (-1) ^ n * dyadicScale n := by
  simp [dyadicScale, ← mul_pow]

/-- Successive offsets are congruent modulo the finer cell length. -/
theorem dyadicScale_dvd_offset_step (n : ℕ) (j : ℤ) :
    dyadicScale n ∣ gridOffset (n + 1) j - gridOffset n j := by
  refine ⟨-j * (-1) ^ n, ?_⟩
  rw [gridOffset_succ, neg_two_pow]
  ring

/-- Index of the first child in the finer level. -/
def firstChildIndex (n : ℕ) (j m : ℤ) : ℤ :=
  2 * m - j * (-1) ^ n

/-- Every coarse endpoint is an endpoint of the preceding level. -/
theorem gridEndpoint_succ (n : ℕ) (j m : ℤ) :
    gridEndpoint (n + 1) j m =
      gridEndpoint n j (firstChildIndex n j m) := by
  simp only [gridEndpoint, gridOffset, dyadicScale_succ, firstChildIndex]
  rw [neg_two_pow]
  ring

theorem gridEndpoint_succ_right (n : ℕ) (j m : ℤ) :
    gridEndpoint (n + 1) j (m + 1) =
      gridEndpoint n j (firstChildIndex n j m + 2) := by
  rw [gridEndpoint_succ]
  congr 1
  simp [firstChildIndex]
  ring

/-- A level `n+1` cell is precisely the union of its two level `n` children. -/
theorem gridCell_eq_children (n : ℕ) (j m : ℤ) :
    gridCell (n + 1) j m =
      gridCell n j (firstChildIndex n j m) ∪
      gridCell n j (firstChildIndex n j m + 1) := by
  have hmid : (gridEndpoint n j (firstChildIndex n j m) : ℝ) ≤
      (gridEndpoint n j (firstChildIndex n j m + 1) : ℝ) := by
    exact_mod_cast (gridEndpoint_strictMono n j (by omega :
      firstChildIndex n j m < firstChildIndex n j m + 1)).le
  have hright : (gridEndpoint n j (firstChildIndex n j m + 1) : ℝ) ≤
      (gridEndpoint n j (firstChildIndex n j m + 2) : ℝ) := by
    exact_mod_cast (gridEndpoint_strictMono n j (by omega :
      firstChildIndex n j m + 1 < firstChildIndex n j m + 2)).le
  simp only [gridCell, gridEndpoint_succ]
  have hidx : firstChildIndex n j (m + 1) = firstChildIndex n j m + 2 := by
    simp [firstChildIndex]
    ring
  rw [hidx]
  simpa only [add_assoc, one_add_one_eq_two] using
    (Set.Icc_union_Icc_eq_Icc hmid hright).symm


/-- The second grid's representative residue in one period. -/
def secondGridResidue (n : ℕ) : ℤ :=
  if Even n then gridOffset n 1 else gridOffset n 1 + dyadicScale n

theorem three_mul_secondGridResidue_even {n : ℕ} (hn : Even n) :
    3 * secondGridResidue n = dyadicScale n - 1 := by
  simp only [secondGridResidue, ite_eq_left hn]
  rw [three_mul_gridOffset]
  simpa [dyadicScale] using congrArg (fun z : ℤ => z - 1) (hn.neg_pow (2 : ℤ))

theorem three_mul_secondGridResidue_odd {n : ℕ} (hn : Odd n) :
    3 * secondGridResidue n = 2 * dyadicScale n - 1 := by
  have hne : ¬Even n := Nat.not_even_iff_odd.mpr hn
  simp only [secondGridResidue, ite_eq_right hne, mul_add, three_mul_gridOffset, one_mul]
  have hp : (-2 : ℤ) ^ n = -dyadicScale n := by
    simpa [dyadicScale] using hn.neg_pow (2 : ℤ)
  rw [hp]
  ring

theorem secondGridResidue_even_eq {n : ℕ} (hn : Even n) :
    secondGridResidue n = (dyadicScale n - 1) / 3 := by
  have h := three_mul_secondGridResidue_even hn
  omega

theorem secondGridResidue_odd_eq {n : ℕ} (hn : Odd n) :
    secondGridResidue n = (2 * dyadicScale n - 1) / 3 := by
  have h := three_mul_secondGridResidue_odd hn
  omega

/-- The explicit even and odd residues lie between one quarter and three quarters. -/
theorem secondGridResidue_bounds {n : ℕ} (hn : 4 ≤ dyadicScale n) :
    dyadicScale n ≤ 4 * secondGridResidue n ∧
      4 * secondGridResidue n ≤ 3 * dyadicScale n := by
  rcases Nat.even_or_odd n with he | ho
  · have h := three_mul_secondGridResidue_even he
    omega
  · have h := three_mul_secondGridResidue_odd ho
    omega

/-- The chosen residue differs from the explicit offset by one period at odd levels. -/
theorem gridEndpoint_second_residue (n : ℕ) (m : ℤ) :
    ∃ k : ℤ, gridEndpoint n 1 m = secondGridResidue n + k * dyadicScale n := by
  by_cases hn : Even n
  · exact ⟨m, by simp [gridEndpoint, secondGridResidue, hn]⟩
  · refine ⟨m - 1, ?_⟩
    simp only [gridEndpoint, secondGridResidue, ite_eq_right hn]
    ring

/-- Endpoints belonging to different grids are separated by at least a quarter period. -/
theorem cross_grid_endpoint_separation {n : ℕ} (hn : 4 ≤ dyadicScale n)
    (m k : ℤ) :
    dyadicScale n ≤ 4 * |gridEndpoint n 1 k - gridEndpoint n 0 m| := by
  obtain ⟨r, hr⟩ := gridEndpoint_second_residue n k
  obtain ⟨hlo, hhi⟩ := secondGridResidue_bounds hn
  have hp := dyadicScale_pos n
  rw [hr, gridEndpoint_label_zero]
  have heq : secondGridResidue n + r * dyadicScale n - m * dyadicScale n =
      secondGridResidue n + (r - m) * dyadicScale n := by ring
  rw [heq]
  by_cases h : 0 ≤ r - m
  · have hprod : 0 ≤ (r - m) * dyadicScale n := mul_nonneg h hp.le
    have hnonneg : 0 ≤ secondGridResidue n + (r - m) * dyadicScale n := by omega
    rw [abs_of_nonneg hnonneg]
    omega
  · have hneg : r - m ≤ -1 := by omega
    have hprod : (r - m) * dyadicScale n ≤ -dyadicScale n := by
      nlinarith only [hneg, hp]
    have hnonpos : secondGridResidue n + (r - m) * dyadicScale n ≤ 0 := by omega
    rw [abs_of_nonpos hnonpos]
    omega


/-- An interval with no lattice endpoint lies strictly inside one lattice cell. -/
theorem lattice_capture_of_no_endpoint {a l x y : ℝ} (hl : 0 < l) (hxy : x ≤ y)
    (hfree : ∀ m : ℤ, a + m * l ∉ Set.Icc x y) :
    ∃ m : ℤ, a + m * l < x ∧ y < a + (m + 1) * l := by
  let m : ℤ := ⌊(x - a) / l⌋
  have hfloor : (m : ℝ) ≤ (x - a) / l := Int.floor_le _
  have hceil : (x - a) / l < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hleft : a + (m : ℝ) * l ≤ x := by
    have := (le_div_iff₀ hl).mp hfloor
    linarith
  have hright : x < a + ((m : ℝ) + 1) * l := by
    have := (div_lt_iff₀ hl).mp hceil
    nlinarith
  refine ⟨m, ?_, ?_⟩
  · by_contra hn
    have heq : a + (m : ℝ) * l = x := by linarith
    exact hfree m (by rw [heq]; exact ⟨le_rfl, hxy⟩)
  · by_contra hn
    have hle : a + ((m : ℝ) + 1) * l ≤ y := by linarith
    exact hfree (m + 1) (by push_cast; exact ⟨hright.le, hle⟩)

/-- Endpoint-free intervals are captured by a single cell of either integer grid. -/
theorem grid_capture_of_no_endpoint {n : ℕ} {j : ℤ} {x y : ℝ} (hxy : x ≤ y)
    (hfree : ∀ m : ℤ, (gridEndpoint n j m : ℝ) ∉ Set.Icc x y) :
    ∃ m : ℤ, (gridEndpoint n j m : ℝ) < x ∧
      y < (gridEndpoint n j (m + 1) : ℝ) := by
  have hl : 0 < (dyadicScale n : ℝ) := by exact_mod_cast dyadicScale_pos n
  have hfree' : ∀ m : ℤ,
      (gridOffset n j : ℝ) + (m : ℝ) * (dyadicScale n : ℝ) ∉ Set.Icc x y := by
    intro m
    simpa only [gridEndpoint, Int.cast_add, Int.cast_mul] using hfree m
  obtain ⟨m, hm⟩ := lattice_capture_of_no_endpoint hl hxy hfree'
  exact ⟨m, by simpa only [gridEndpoint, Int.cast_add, Int.cast_mul, Int.cast_one] using hm⟩

/--
The deterministic two-grid rule of the paper.  The lower scale bound alone
suffices for capture; the additional upper bound in the paper selects its scale.
-/
theorem two_grid_capture {n : ℕ} {x y d : ℝ} (hd : 2 ≤ d)
    (hlen : y - x = d) (hscale : 8 * d ≤ (dyadicScale n : ℝ)) :
    ∃ j : ℤ, (j = 0 ∨ j = 1) ∧ ∃ m : ℤ,
      (gridEndpoint n j m : ℝ) < x ∧ y < (gridEndpoint n j (m + 1) : ℝ) := by
  have hxy : x ≤ y := by linarith
  have hn : 4 ≤ dyadicScale n := by
    have hreal : (4 : ℝ) ≤ (dyadicScale n : ℝ) := by linarith
    exact_mod_cast hreal
  by_cases hzero : ∀ m : ℤ, (gridEndpoint n 0 m : ℝ) ∉ Set.Icc x y
  · exact ⟨0, Or.inl rfl, grid_capture_of_no_endpoint hxy hzero⟩
  · push Not at hzero
    obtain ⟨m, hm⟩ := hzero
    have hone : ∀ k : ℤ, (gridEndpoint n 1 k : ℝ) ∉ Set.Icc x y := by
      intro k hk
      have hsep : (dyadicScale n : ℝ) ≤
          4 * |(gridEndpoint n 1 k : ℝ) - (gridEndpoint n 0 m : ℝ)| := by
        exact_mod_cast cross_grid_endpoint_separation hn m k
      have hdist : |(gridEndpoint n 1 k : ℝ) - (gridEndpoint n 0 m : ℝ)| ≤ d := by
        apply abs_le.mpr
        constructor <;> linarith [hm.1, hm.2, hk.1, hk.2]
      linarith
    exact ⟨1, Or.inr rfl, grid_capture_of_no_endpoint hxy hone⟩


/-- Set-theoretic form of strict containment in the two-grid rule. -/
theorem two_grid_capture_set {n : ℕ} {x y d : ℝ} (hd : 2 ≤ d)
    (hlen : y - x = d) (hscale : 8 * d ≤ (dyadicScale n : ℝ)) :
    ∃ j : ℤ, (j = 0 ∨ j = 1) ∧ ∃ m : ℤ,
      Set.Icc x y ⊆ Set.Ioo (gridEndpoint n j m : ℝ)
        (gridEndpoint n j (m + 1) : ℝ) := by
  obtain ⟨j, hj, m, hl, hr⟩ := two_grid_capture hd hlen hscale
  refine ⟨j, hj, m, ?_⟩
  intro t ht
  exact ⟨lt_of_lt_of_le hl ht.1, lt_of_le_of_lt ht.2 hr⟩


/-- A nonnegative dyadic level with the scale prescribed by the paper always exists. -/
theorem exists_capture_scale {d : ℝ} (hd : 2 ≤ d) :
    ∃ n : ℕ, 8 * d ≤ (dyadicScale n : ℝ) ∧ (dyadicScale n : ℝ) < 16 * d := by
  have hcast (n : ℕ) : (dyadicScale n : ℝ) = (2 : ℝ) ^ n := by
    simp [dyadicScale]
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (by linarith : (1 : ℝ) ≤ 8 * d)
    (by norm_num : (1 : ℝ) < 2)
  by_cases heq : (2 : ℝ) ^ n = 8 * d
  · refine ⟨n, ?_, ?_⟩ <;> rw [hcast n] <;> linarith
  · refine ⟨n + 1, ?_, ?_⟩
    · rw [hcast]
      exact hn'.le
    · rw [hcast, pow_succ]
      have hlt : (2 : ℝ) ^ n < 8 * d := lt_of_le_of_ne hn heq
      nlinarith

/-- The covering rule with the level, grid, and cell all supplied existentially. -/
theorem exists_two_grid_capture {x y d : ℝ} (hd : 2 ≤ d) (hlen : y - x = d) :
    ∃ n : ℕ, 8 * d ≤ (dyadicScale n : ℝ) ∧ (dyadicScale n : ℝ) < 16 * d ∧
      ∃ j : ℤ, (j = 0 ∨ j = 1) ∧ ∃ m : ℤ,
        Set.Icc x y ⊆ Set.Ioo (gridEndpoint n j m : ℝ)
          (gridEndpoint n j (m + 1) : ℝ) := by
  obtain ⟨n, hn, hn'⟩ := exists_capture_scale hd
  exact ⟨n, hn, hn', two_grid_capture_set hd hlen hn⟩

end FreshGaussian
