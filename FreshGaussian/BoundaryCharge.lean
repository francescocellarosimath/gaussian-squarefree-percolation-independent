import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Finite crossing charges

This module formalizes the additive crossing-count part of the paper's finite
boundary argument. It does not assume a Jordan curve theorem or a winding number.
The extraction of a boundary cycle from a finite block component remains separate.
-/

namespace FreshGaussian

abbrev LatticeVertex := ℤ × ℤ

def positiveIndicator (a : ℤ) : ℤ := if 0 < a then 1 else 0

def axisCharge (u v : LatticeVertex) : ℤ :=
  positiveIndicator v.2 - positiveIndicator u.2

def positiveAxisCharge (u v : LatticeVertex) : ℤ :=
  if 0 < u.1 then axisCharge u v else 0

def nonpositiveAxisCharge (u v : LatticeVertex) : ℤ :=
  if 0 < u.1 then 0 else axisCharge u v

theorem axisCharge_reverse (u v : LatticeVertex) :
    axisCharge v u = -axisCharge u v := by
  simp [axisCharge]

theorem horizontal_axisCharge (u v : LatticeVertex) (h : u.2 = v.2) :
    axisCharge u v = 0 := by
  simp [axisCharge, h]

theorem split_axisCharge (u v : LatticeVertex) :
    positiveAxisCharge u v + nonpositiveAxisCharge u v = axisCharge u v := by
  by_cases h : 0 < u.1 <;> simp [positiveAxisCharge, nonpositiveAxisCharge, h]

theorem finite_difference_sum {A : Type*} [AddCommGroup A] (f : ℕ → A) (n : ℕ) :
    (∑ k ∈ Finset.range n, (f (k + 1) - f k)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      abel

theorem closed_walk_axisCharge (v : ℕ → LatticeVertex) (n : ℕ)
    (hclosed : v n = v 0) :
    (∑ k ∈ Finset.range n, axisCharge (v k) (v (k + 1))) = 0 := by
  change (∑ k ∈ Finset.range n,
    (positiveIndicator (v (k + 1)).2 - positiveIndicator (v k).2)) = 0
  have ht := finite_difference_sum (fun k => positiveIndicator (v k).2) n
  simpa only [hclosed, sub_self] using ht

theorem closed_walk_split_charge (v : ℕ → LatticeVertex) (n : ℕ)
    (hclosed : v n = v 0) :
    (∑ k ∈ Finset.range n, positiveAxisCharge (v k) (v (k + 1))) +
      (∑ k ∈ Finset.range n, nonpositiveAxisCharge (v k) (v (k + 1))) = 0 := by
  rw [← Finset.sum_add_distrib]
  simpa only [split_axisCharge] using closed_walk_axisCharge v n hclosed

theorem exists_nonzero_term {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (h : (∑ i ∈ s, f i) ≠ 0) : ∃ i ∈ s, f i ≠ 0 := by
  classical
  by_contra hnone
  apply h
  apply Finset.sum_eq_zero
  intro i hi
  by_contra hne
  exact hnone ⟨i, hi, hne⟩

theorem positiveAxisCharge_ne_zero (u v : LatticeVertex)
    (h : positiveAxisCharge u v ≠ 0) : 0 < u.1 ∧ axisCharge u v ≠ 0 := by
  by_cases hx : 0 < u.1
  · exact ⟨hx, by simpa [positiveAxisCharge, hx] using h⟩
  · simp [positiveAxisCharge, hx] at h

theorem nonpositiveAxisCharge_ne_zero (u v : LatticeVertex)
    (h : nonpositiveAxisCharge u v ≠ 0) : u.1 ≤ 0 ∧ axisCharge u v ≠ 0 := by
  by_cases hx : 0 < u.1
  · simp [nonpositiveAxisCharge, hx] at h
  · exact ⟨by omega, by simpa [nonpositiveAxisCharge, hx] using h⟩

theorem closed_walk_has_charges_on_both_sides (v : ℕ → LatticeVertex) (n : ℕ)
    (hclosed : v n = v 0)
    (hpositive : (∑ k ∈ Finset.range n,
      positiveAxisCharge (v k) (v (k + 1))) ≠ 0) :
    (∃ k ∈ Finset.range n, 0 < (v k).1 ∧ axisCharge (v k) (v (k + 1)) ≠ 0) ∧
      (∃ k ∈ Finset.range n, (v k).1 ≤ 0 ∧ axisCharge (v k) (v (k + 1)) ≠ 0) := by
  have hbalance := closed_walk_split_charge v n hclosed
  have hnonpositive : (∑ k ∈ Finset.range n,
      nonpositiveAxisCharge (v k) (v (k + 1))) ≠ 0 := by
    intro hz
    rw [hz, add_zero] at hbalance
    exact hpositive hbalance
  obtain ⟨i, hi, hicharge⟩ := exists_nonzero_term _ _ hpositive
  obtain ⟨j, hj, hjcharge⟩ := exists_nonzero_term _ _ hnonpositive
  exact ⟨⟨i, hi, positiveAxisCharge_ne_zero _ _ hicharge⟩,
    ⟨j, hj, nonpositiveAxisCharge_ne_zero _ _ hjcharge⟩⟩

theorem nonzero_axisCharge_crosses (u v : LatticeVertex)
    (hu : u.2 ≠ 0) (hv : v.2 ≠ 0) (h : axisCharge u v ≠ 0) :
    (u.2 < 0 ∧ 0 < v.2) ∨ (v.2 < 0 ∧ 0 < u.2) := by
  by_cases hyu : 0 < u.2 <;> by_cases hyv : 0 < v.2
  · simp [axisCharge, positiveIndicator, hyu, hyv] at h
  · exact Or.inr ⟨by omega, hyu⟩
  · exact Or.inl ⟨by omega, hyv⟩
  · simp [axisCharge, positiveIndicator, hyu, hyv] at h

def rectanglePositiveCharge (left right bottom top : ℤ) : ℤ :=
  positiveAxisCharge (left, bottom) (right, bottom) +
    positiveAxisCharge (right, bottom) (right, top) +
    positiveAxisCharge (right, top) (left, top) +
    positiveAxisCharge (left, top) (left, bottom)

theorem rectanglePositiveCharge_eq (left right bottom top : ℤ) :
    rectanglePositiveCharge left right bottom top =
      (positiveIndicator right - positiveIndicator left) *
        (positiveIndicator top - positiveIndicator bottom) := by
  by_cases hl : 0 < left <;> by_cases hr : 0 < right <;>
    simp [rectanglePositiveCharge, positiveAxisCharge, axisCharge,
      positiveIndicator, hl, hr]

theorem centered_jump (a : ℤ) :
    positiveIndicator (2 * a + 1) - positiveIndicator (2 * a - 1) =
      if a = 0 then 1 else 0 := by
  by_cases ha : a = 0
  · subst a
    norm_num [positiveIndicator]
  · by_cases hp : 0 < a
    · have h₁ : 0 < 2 * a + 1 := by omega
      have h₂ : 0 < 2 * a - 1 := by omega
      simp only [positiveIndicator, ite_eq_left h₁, ite_eq_left h₂,
        ite_eq_right ha, sub_self]
    · have h₁ : ¬0 < 2 * a + 1 := by omega
      have h₂ : ¬0 < 2 * a - 1 := by omega
      simp only [positiveIndicator, ite_eq_right h₁, ite_eq_right h₂,
        ite_eq_right ha, sub_self]

/-- The integer crossing count of the doubled unit block is one exactly at the root. -/
theorem centered_block_charge (a : LatticeVertex) :
    rectanglePositiveCharge (2 * a.1 - 1) (2 * a.1 + 1)
      (2 * a.2 - 1) (2 * a.2 + 1) = if a = (0, 0) then 1 else 0 := by
  rw [rectanglePositiveCharge_eq, centered_jump, centered_jump]
  by_cases hx : a.1 = 0 <;> by_cases hy : a.2 = 0
  · have ha : a = (0, 0) := Prod.ext hx hy
    simp [ha]
  · have ha : a ≠ (0, 0) := by intro h; exact hy (congrArg Prod.snd h)
    simp [hx, hy, ha]
  · have ha : a ≠ (0, 0) := by intro h; exact hx (congrArg Prod.fst h)
    simp [hx, hy, ha]
  · have ha : a ≠ (0, 0) := by intro h; exact hx (congrArg Prod.fst h)
    simp [hx, hy, ha]

end FreshGaussian
