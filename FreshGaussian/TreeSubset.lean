import FreshGaussian.FiniteEnergy

namespace FreshGaussian

open scoped BigOperators

noncomputable def dyadicNodeTerm (v : ℕ → ℂ) (p : ℕ × ℕ) : ℝ :=
  dyadicMaxDeviation v p.1 p.2 ^ 2 / (2 : ℝ) ^ p.1

theorem dyadicNodeTerm_nonneg (v : ℕ → ℂ) (p : ℕ × ℕ) :
    0 ≤ dyadicNodeTerm v p := by unfold dyadicNodeTerm; positivity

theorem dyadicNodeTerm_zero (v : ℕ → ℂ) (k : ℕ) : dyadicNodeTerm v (0, k) = 0 := by
  have h := dyadic_max_deviation_le_envelope v 0 k
  have hn := dyadicMaxDeviation_nonneg v 0 k
  simp only [dyadicDeviationEnvelope] at h
  have hz : dyadicMaxDeviation v 0 k = 0 := by linarith
  simp [dyadicNodeTerm, hz]

def DyadicNodeInTree (T k : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1 ≤ T ∧ k * 2 ^ T ≤ p.2 * 2 ^ p.1 ∧
    (p.2 + 1) * 2 ^ p.1 ≤ (k + 1) * 2 ^ T

theorem dyadic_node_no_straddle (T k : ℕ) (p : ℕ × ℕ) (hn : p.1 ≤ T) :
    (p.2 + 1) * 2 ^ p.1 ≤ (2 * k + 1) * 2 ^ T ∨
      (2 * k + 1) * 2 ^ T ≤ p.2 * 2 ^ p.1 := by
  have he : 2 ^ T = 2 ^ (T - p.1) * 2 ^ p.1 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  rw [he]
  by_cases hj : p.2 < (2 * k + 1) * 2 ^ (T - p.1)
  · left
    have h : p.2 + 1 ≤ (2 * k + 1) * 2 ^ (T - p.1) := by omega
    simpa only [mul_assoc] using Nat.mul_le_mul_right (2 ^ p.1) h
  · right
    have h : (2 * k + 1) * 2 ^ (T - p.1) ≤ p.2 := by omega
    simpa only [mul_assoc] using Nat.mul_le_mul_right (2 ^ p.1) h

/-- Every finite set of dyadic descendants is charged at most the complete
finite-tree maximum-deviation energy. Artificial coarser roots are allowed. -/
theorem dyadic_finite_subset_energy_le_tree (v : ℕ → ℂ) (T k : ℕ)
    (F : Finset (ℕ × ℕ)) (hF : ∀ p ∈ F, DyadicNodeInTree T k p) :
    (∑ p ∈ F, dyadicNodeTerm v p) ≤ dyadicMaxEnergy v T k := by
  classical
  induction T generalizing k F with
  | zero =>
      simp only [dyadicMaxEnergy]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro p hp
      have hn : p.1 = 0 := by have := (hF p hp).1; omega
      have he : p = (0, p.2) := Prod.ext hn rfl
      rw [he, dyadicNodeTerm_zero]
  | succ T ih =>
      let R := F.filter (fun p => p.1 = T + 1)
      let U := F.filter (fun p => p.1 ≠ T + 1)
      let L := U.filter (fun p => (p.2 + 1) * 2 ^ p.1 ≤ (2 * k + 1) * 2 ^ T)
      let B := U.filter (fun p => ¬(p.2 + 1) * 2 ^ p.1 ≤ (2 * k + 1) * 2 ^ T)
      have hR : R ⊆ {(T + 1, k)} := by
        intro p hp
        obtain ⟨hpF, hn⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hlo, hhi⟩ := hF p hpF
        rw [hn] at hlo hhi
        have hpow : 0 < (2 : ℕ) ^ (T + 1) := by positivity
        have h₁ := Nat.le_of_mul_le_mul_right hlo hpow
        have h₂ := Nat.le_of_mul_le_mul_right hhi hpow
        apply Finset.mem_singleton.mpr
        exact Prod.ext hn (by omega)
      have hroot : (∑ p ∈ R, dyadicNodeTerm v p) ≤ dyadicNodeTerm v (T + 1, k) := by
        calc
          _ ≤ ∑ p ∈ {(T + 1, k)}, dyadicNodeTerm v p :=
            Finset.sum_le_sum_of_subset_of_nonneg hR
              (fun p _ _ => dyadicNodeTerm_nonneg v p)
          _ = _ := by simp
      have hL : ∀ p ∈ L, DyadicNodeInTree T (2 * k) p := by
        intro p hp
        obtain ⟨hpU, hupper⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpF, hne⟩ := Finset.mem_filter.mp hpU
        obtain ⟨hn, hlo, _⟩ := hF p hpF
        refine ⟨by omega, ?_, hupper⟩
        have he : (2 * k) * 2 ^ T = k * 2 ^ (T + 1) := by rw [pow_succ]; ring
        rwa [he]
      have hB : ∀ p ∈ B, DyadicNodeInTree T (2 * k + 1) p := by
        intro p hp
        obtain ⟨hpU, hnotleft⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpF, hne⟩ := Finset.mem_filter.mp hpU
        obtain ⟨hn, _, hhi⟩ := hF p hpF
        have hn' : p.1 ≤ T := by omega
        refine ⟨hn', (dyadic_node_no_straddle T k p hn').resolve_left hnotleft, ?_⟩
        have he : (2 * k + 1 + 1) * 2 ^ T = (k + 1) * 2 ^ (T + 1) := by
          rw [pow_succ]
          ring
        rwa [he]
      have hleft := ih (2 * k) L hL
      have hright := ih (2 * k + 1) B hB
      have hsplit₁ : (∑ p ∈ R, dyadicNodeTerm v p) +
          (∑ p ∈ U, dyadicNodeTerm v p) = ∑ p ∈ F, dyadicNodeTerm v p :=
        Finset.sum_filter_add_sum_filter_not F (fun p => p.1 = T + 1) _
      have hsplit₂ : (∑ p ∈ L, dyadicNodeTerm v p) +
          (∑ p ∈ B, dyadicNodeTerm v p) = ∑ p ∈ U, dyadicNodeTerm v p :=
        Finset.sum_filter_add_sum_filter_not U
          (fun p => (p.2 + 1) * 2 ^ p.1 ≤ (2 * k + 1) * 2 ^ T) _
      simp only [dyadicMaxEnergy]
      change (∑ p ∈ F, dyadicNodeTerm v p) ≤
        dyadicNodeTerm v (T + 1, k) + dyadicMaxEnergy v T (2 * k) +
          dyadicMaxEnergy v T (2 * k + 1)
      linarith

theorem dyadic_finite_subset_energy_le_root (v : ℕ → ℂ) (T : ℕ)
    (F : Finset (ℕ × ℕ))
    (hF : ∀ p ∈ F, p.1 ≤ T ∧ (p.2 + 1) * 2 ^ p.1 ≤ 2 ^ T) :
    (∑ p ∈ F, dyadicMaxDeviation v p.1 p.2 ^ 2 / (2 : ℝ) ^ p.1) ≤
      dyadicMaxEnergy v T 0 := by
  apply dyadic_finite_subset_energy_le_tree v T 0 F
  intro p hp
  exact ⟨(hF p hp).1, by simp, by simpa using (hF p hp).2⟩

end FreshGaussian
