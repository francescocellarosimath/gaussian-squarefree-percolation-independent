import FreshGaussian.Representatives
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The finite reciprocal budget

The shell argument is developed for natural-coordinate pairs first, and then
transported to Gaussian integers in the canonical quadrant. No prime counting
or classification of Gaussian primes is used.
-/

open scoped BigOperators

namespace FreshGaussian

/-- The canonical first-quadrant shell of maximum coordinate `m`. -/
def canonicalNatShell (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 m ×ˢ {m}) ∪ ({m} ×ˢ Finset.range m)

@[simp] theorem mem_canonicalNatShell (p : ℕ × ℕ) (m : ℕ) :
    p ∈ canonicalNatShell m ↔ 0 < p.1 ∧ max p.1 p.2 = m := by
  simp only [canonicalNatShell, Finset.mem_union, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_singleton, Finset.mem_range]
  constructor
  · rintro (⟨⟨hx, hxm⟩, hy⟩ | ⟨hx, hy⟩)
    · subst hy
      exact ⟨hx, max_eq_right hxm⟩
    · subst hx
      exact ⟨by omega, max_eq_left (by omega)⟩
  · rintro ⟨hx, hm⟩
    by_cases hy : p.2 = m
    · exact Or.inl ⟨⟨hx, (le_max_left p.1 p.2).trans hm.le⟩, hy⟩
    · right
      have hyl : p.2 < m := by
        have := (le_max_right p.1 p.2).trans hm.le
        omega
      have hxm : p.1 = m := by omega
      exact ⟨hxm, hyl⟩

/-- The two sides of a canonical shell have exactly `m` points each. -/
theorem card_canonicalNatShell (m : ℕ) : (canonicalNatShell m).card = 2 * m := by
  have hd : Disjoint (Finset.Icc 1 m ×ˢ ({m} : Finset ℕ))
      (({m} : Finset ℕ) ×ˢ Finset.range m) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_range] at hp hq
    omega
  rw [canonicalNatShell, Finset.card_union_of_disjoint hd]
  simp [Nat.card_Icc]
  omega

/-- The summand in natural coordinates. -/
noncomputable def natPairReciprocal (p : ℕ × ℕ) : ℝ :=
  1 / (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2)

theorem natPairReciprocal_nonneg (p : ℕ × ℕ) : 0 ≤ natPairReciprocal p := by
  unfold natPairReciprocal
  positivity

/-- Each point on shell `m` has squared norm at least `m²`. -/
theorem shell_sq_le_norm {p : ℕ × ℕ} {m : ℕ}
    (hp : p ∈ canonicalNatShell m) :
    (m : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
  have hm := (mem_canonicalNatShell p m).mp hp
  rcases le_total p.1 p.2 with h | h
  · rw [max_eq_right h] at hm
    rw [← hm.2]
    nlinarith [sq_nonneg (p.1 : ℝ)]
  · rw [max_eq_left h] at hm
    rw [← hm.2]
    nlinarith [sq_nonneg (p.2 : ℝ)]

/-- Exact shell cardinality gives the reciprocal-cube shell majorant. -/
theorem sum_canonicalNatShell_le {m : ℕ} (hm : 0 < m) :
    (∑ p ∈ canonicalNatShell m, natPairReciprocal p) ≤ 2 / (m : ℝ) ^ 3 := by
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpoint : ∀ p ∈ canonicalNatShell m,
      natPairReciprocal p ≤ 1 / (m : ℝ) ^ 4 := by
    intro p hp
    have hn := shell_sq_le_norm hp
    unfold natPairReciprocal
    apply one_div_le_one_div_of_le (pow_pos hmr 4)
    nlinarith [sq_nonneg ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 - (m : ℝ) ^ 2)]
  calc
    (∑ p ∈ canonicalNatShell m, natPairReciprocal p)
      ≤ ∑ _p ∈ canonicalNatShell m, 1 / (m : ℝ) ^ 4 := Finset.sum_le_sum hpoint
    _ = (2 * m : ℕ) * (1 / (m : ℝ) ^ 4) := by
      rw [Finset.sum_const, card_canonicalNatShell, nsmul_eq_mul]
    _ = 2 / (m : ℝ) ^ 3 := by
      push_cast
      field_simp [ne_of_gt hmr]

/-- The elementary telescoping majorant, with indices beginning at two. -/
theorem reciprocal_cube_telescope (n : ℕ) :
    2 / ((n : ℝ) + 2) ^ 3 ≤
      1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) -
        1 / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  have hid : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) -
      1 / (((n : ℝ) + 2) * ((n : ℝ) + 3)) =
      2 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
    field_simp
    ring
  rw [hid]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  nlinarith only [Nat.cast_nonneg (α := ℝ) n]

/-- Every finite initial segment of the shell tail has mass at most one half. -/
theorem sum_reciprocal_cube_tail_le (N : ℕ) :
    (∑ n ∈ Finset.range N, 2 / ((n : ℝ) + 2) ^ 3) ≤ (1 / 2 : ℝ) := by
  have hstrong : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, 2 / ((n : ℝ) + 2) ^ 3) ≤
        (1 / 2 : ℝ) - 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have ht := reciprocal_cube_telescope N
      convert add_le_add ih ht using 1
      push_cast
      ring
  have hden : 0 ≤ 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by positivity
  linarith [hstrong N]

/-- The finite union of the first `N` shells beginning at shell two. -/
def canonicalNatTail (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range N).biUnion fun n => canonicalNatShell (n + 2)

theorem sum_canonicalNatTail_le (N : ℕ) :
    (∑ p ∈ canonicalNatTail N, natPairReciprocal p) ≤ (1 / 2 : ℝ) := by
  have hd : (Finset.range N : Set ℕ).PairwiseDisjoint
      (fun n => canonicalNatShell (n + 2)) := by
    intro n _ m _ hnm
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hp' := (mem_canonicalNatShell p (n + 2)).mp hp
    have hq' := (mem_canonicalNatShell p (m + 2)).mp hq
    omega
  unfold canonicalNatTail
  rw [Finset.sum_biUnion hd]
  calc
    (∑ n ∈ Finset.range N, ∑ p ∈ canonicalNatShell (n + 2), natPairReciprocal p)
      ≤ ∑ n ∈ Finset.range N, 2 / ((n : ℝ) + 2) ^ 3 := by
        apply Finset.sum_le_sum
        intro n _
        simpa using sum_canonicalNatShell_le (m := n + 2) (by omega)
    _ ≤ (1 / 2 : ℝ) := sum_reciprocal_cube_tail_le N

/-- The exceptional first-shell point has exactly the mass one quarter. -/
@[simp] theorem natPairReciprocal_one_one :
    natPairReciprocal (1, 1) = (1 / 4 : ℝ) := by
  norm_num [natPairReciprocal]

/-- The finite three-quarters budget in natural coordinates. -/
theorem finite_natPair_reciprocal_budget (F : Finset (ℕ × ℕ))
    (hpos : ∀ p ∈ F, 0 < p.1)
    (hnonunit : (1, 0) ∉ F) :
    (∑ p ∈ F, natPairReciprocal p) ≤ (3 / 4 : ℝ) := by
  let N := F.sup fun p => max p.1 p.2
  have hsub : F ⊆ insert (1, 1) (canonicalNatTail N) := by
    intro p hp
    have hx := hpos p hp
    have hmax : max p.1 p.2 ≤ N :=
      Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hp
    have hnot : p ≠ (1, 0) := by intro heq; subst p; exact hnonunit hp
    by_cases hm : max p.1 p.2 ≤ 1
    · have heq : p = (1, 1) := by
        apply Prod.ext <;> simp only
        · omega
        · have : p.2 ≤ 1 := (le_max_right p.1 p.2).trans hm
          have hzero : p.2 ≠ 0 := by
            intro hy
            apply hnot
            apply Prod.ext <;> simp only
            · omega
            · exact hy
          omega
      simp [heq]
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.mpr
      refine ⟨max p.1 p.2 - 2, Finset.mem_range.mpr (by omega), ?_⟩
      apply (mem_canonicalNatShell _ _).mpr
      exact ⟨hx, by omega⟩
  have hfirst : (1, 1) ∉ canonicalNatTail N := by
    intro hp
    obtain ⟨n, _, hp⟩ := Finset.mem_biUnion.mp hp
    have := (mem_canonicalNatShell (1, 1) (n + 2)).mp hp
    simp only [max_self] at this
    omega
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => natPairReciprocal_nonneg p)
  rw [Finset.sum_insert hfirst, natPairReciprocal_one_one] at hsum
  linarith [sum_canonicalNatTail_le N]

/-- Natural coordinates of a Gaussian integer in the canonical quadrant. -/
def canonicalNatCoordinates (z : GaussianInt) : ℕ × ℕ := (z.re.toNat, z.im.toNat)

/-- The integer norm is the coordinate sum of squares. -/
theorem q_cast_re_im (z : GaussianInt) :
    (q z : ℝ) = (z.re : ℝ) ^ 2 + (z.im : ℝ) ^ 2 := by
  rw [q_cast, Complex.normSq]
  simp [pow_two]

theorem q_cast_canonicalNatCoordinates {z : GaussianInt} (hz : Canonical z) :
    (q z : ℝ) = ((canonicalNatCoordinates z).1 : ℝ) ^ 2 +
      ((canonicalNatCoordinates z).2 : ℝ) ^ 2 := by
  have hx : (z.re.toNat : ℝ) = (z.re : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hz.1.le
  have hy : (z.im.toNat : ℝ) = (z.im : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hz.2
  simpa [canonicalNatCoordinates, hx, hy] using q_cast_re_im z

/-- Passing to natural coordinates loses no canonical representatives. -/
theorem canonicalNatCoordinates_injective {z w : GaussianInt}
    (hz : Canonical z) (hw : Canonical w)
    (h : canonicalNatCoordinates z = canonicalNatCoordinates w) : z = w := by
  have hx : z.re.toNat = w.re.toNat := congrArg Prod.fst h
  have hy : z.im.toNat = w.im.toNat := congrArg Prod.snd h
  apply Zsqrtd.ext
  · have hx' : (z.re.toNat : ℤ) = (w.re.toNat : ℤ) := by exact_mod_cast hx
    simpa [Int.toNat_of_nonneg hz.1.le, Int.toNat_of_nonneg hw.1.le] using hx'
  · have hy' : (z.im.toNat : ℤ) = (w.im.toNat : ℤ) := by exact_mod_cast hy
    simpa [Int.toNat_of_nonneg hz.2, Int.toNat_of_nonneg hw.2] using hy'

/-- The finite three-quarters reciprocal-square budget for canonical nonunit Gaussian
integers. It is stronger than its specialization to prime representatives. -/
theorem finite_canonical_nonunit_reciprocal_budget (F : Finset GaussianInt)
    (hcanonical : ∀ z ∈ F, Canonical z)
    (hnonunit : ∀ z ∈ F, ¬ IsUnit z) :
    (∑ z ∈ F, 1 / (q z : ℝ) ^ 2) ≤ (3 / 4 : ℝ) := by
  have hpos : ∀ p ∈ F.image canonicalNatCoordinates, 0 < p.1 := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    have hcan := (hcanonical z hz).1
    change 0 < z.re.toNat
    omega
  have hnot : (1, 0) ∉ F.image canonicalNatCoordinates := by
    intro hp
    obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hp
    have hz1 : z = 1 := canonicalNatCoordinates_injective (hcanonical z hz)
      canonical_one (by simpa [canonicalNatCoordinates] using heq)
    exact hnonunit z hz (by simp [hz1])
  have hinj : Set.InjOn canonicalNatCoordinates (F : Set GaussianInt) := by
    intro z hz w hw hzw
    exact canonicalNatCoordinates_injective (hcanonical z hz) (hcanonical w hw) hzw
  have hsum : (∑ z ∈ F, 1 / (q z : ℝ) ^ 2) =
      ∑ p ∈ F.image canonicalNatCoordinates, natPairReciprocal p := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro z hz
    unfold natPairReciprocal
    rw [← q_cast_canonicalNatCoordinates (hcanonical z hz)]
  rw [hsum]
  exact finite_natPair_reciprocal_budget (F.image canonicalNatCoordinates) hpos hnot

/-- The finite reciprocal budget for canonical Gaussian prime representatives. -/
theorem finite_canonical_prime_reciprocal_budget (F : Finset GaussianInt)
    (hcanonical : ∀ z ∈ F, Canonical z) (hprime : ∀ z ∈ F, Prime z) :
    (∑ z ∈ F, 1 / (q z : ℝ) ^ 2) ≤ (3 / 4 : ℝ) :=
  finite_canonical_nonunit_reciprocal_budget F hcanonical
    (fun z hz => (hprime z hz).not_isUnit)

end FreshGaussian
