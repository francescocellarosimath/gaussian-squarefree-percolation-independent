import FreshGaussian.SieveAlgebra

namespace FreshGaussian

open scoped BigOperators

section Weights

variable {π : Type*} [DecidableEq π]

/-- Reciprocal Euler mass above a fixed squarefree support. -/
noncomputable def upperSupportMass (N : π → ℝ)
    (D : Finset (Finset π)) (r : Finset π) : ℝ :=
  ∑ u ∈ D.filter (fun u => r ⊆ u), (supportPhi N u)⁻¹

theorem upperSupportMass_nonneg (N : π → ℝ) (D : Finset (Finset π))
    (hN : ∀ u ∈ D, ∀ p ∈ u, 1 < N p) (r : Finset π) :
    0 ≤ upperSupportMass N D r := by
  apply Finset.sum_nonneg
  intro u hu
  exact inv_nonneg.mpr (support_phi_pos N u (hN u (Finset.mem_filter.mp hu).1)).le

/-- Deleting one required prime from a downward-closed family increases its
reciprocal mass by at least that prime's norm. -/
theorem upperSupportMass_insert_le (N : π → ℝ) (D : Finset (Finset π))
    (hclosed : ∀ u ∈ D, ∀ d, d ⊆ u → d ∈ D)
    (hN : ∀ u ∈ D, ∀ p ∈ u, 1 < N p)
    (r : Finset π) (p : π) (hpr : p ∉ r) :
    N p * upperSupportMass N D (insert p r) ≤ upperSupportMass N D r := by
  classical
  let U := D.filter (fun u => r ⊆ u)
  let A := U.filter (fun u => p ∈ u)
  let B := U.filter (fun u => p ∉ u)
  let w := fun u => (supportPhi N u)⁻¹
  have hA : A = D.filter (fun u => insert p r ⊆ u) := by
    ext u
    simp only [A, U, Finset.mem_filter, Finset.insert_subset_iff]
    tauto
  have hAD : ∀ u ∈ A, u ∈ D := by
    intro u hu
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
  have herase : ∀ u ∈ A, u.erase p ∈ B := by
    intro u hu
    obtain ⟨huU, _⟩ := Finset.mem_filter.mp hu
    obtain ⟨huD, hru⟩ := Finset.mem_filter.mp huU
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨hclosed u huD _ (Finset.erase_subset _ _), ?_⟩,
      Finset.notMem_erase _ _⟩
    intro a ha
    exact Finset.mem_erase.mpr ⟨fun hap => hpr (hap ▸ ha), hru ha⟩
  have hinj : Set.InjOn (fun u : Finset π => u.erase p) A := by
    intro u hu v hv huv
    have hpU := (Finset.mem_filter.mp hu).2
    have hpV := (Finset.mem_filter.mp hv).2
    calc
      u = insert p (u.erase p) := (Finset.insert_erase hpU).symm
      _ = insert p (v.erase p) := congrArg (fun s => insert p s) huv
      _ = v := Finset.insert_erase hpV
  have hsubset : A.image (fun u => u.erase p) ⊆ B := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact herase v hv
  have hweight : ∀ u ∈ A, w (u.erase p) = (N p - 1) * w u := by
    intro u hu
    have hpU := (Finset.mem_filter.mp hu).2
    have hprod : supportPhi N (u.erase p) * (N p - 1) = supportPhi N u :=
      Finset.prod_erase_mul _ _ hpU
    have hu0 := (support_phi_pos N u (hN u (hAD u hu))).ne'
    have he0 := (support_phi_pos N (u.erase p)
      (fun a ha => hN u (hAD u hu) a ((Finset.mem_erase.mp ha).2))).ne'
    dsimp only [w]
    field_simp
    exact hprod.symm
  have hmass : (N p - 1) * (∑ u ∈ A, w u) ≤ ∑ u ∈ B, w u := by
    calc
      _ = ∑ u ∈ A, w (u.erase p) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun u hu => (hweight u hu).symm)
      _ = ∑ u ∈ A.image (fun u => u.erase p), w u := by
        symm
        exact Finset.sum_image hinj
      _ ≤ ∑ u ∈ B, w u := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
        intro u hu _
        obtain ⟨huU, _⟩ := Finset.mem_filter.mp hu
        have huD := (Finset.mem_filter.mp huU).1
        exact inv_nonneg.mpr (support_phi_pos N u (hN u huD)).le
  have hsplit : (∑ u ∈ A, w u) + (∑ u ∈ B, w u) = upperSupportMass N D r := by
    change (∑ u ∈ U.filter (fun u => p ∈ u), w u) +
      (∑ u ∈ U.filter (fun u => p ∉ u), w u) = ∑ u ∈ U, w u
    have hsplit_generic (s : Finset (Finset π)) :
        (∑ u ∈ s.filter (fun u => p ∈ u), w u) +
          (∑ u ∈ s.filter (fun u => p ∉ u), w u) = ∑ u ∈ s, w u := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hp : p ∈ u <;> simp [hp]
    exact hsplit_generic U
  have hmA : (∑ u ∈ A, w u) = upperSupportMass N D (insert p r) := by
    rw [hA]
    rfl
  rw [← hmA, ← hsplit]
  nlinarith

/-- Iterating prime deletion gives the mass inequality behind the bound on
the Selberg coefficients. This is valid for every downward-closed family. -/
theorem support_norm_mul_upperMass_le (N : π → ℝ) (D : Finset (Finset π))
    (hclosed : ∀ u ∈ D, ∀ d, d ⊆ u → d ∈ D)
    (hN : ∀ u ∈ D, ∀ p ∈ u, 1 < N p) (d : Finset π)
    (hd : d ∈ D) :
    supportNorm N d * upperSupportMass N D d ≤ ∑ u ∈ D, (supportPhi N u)⁻¹ := by
  classical
  induction d using Finset.induction_on with
  | empty => simp [supportNorm, upperSupportMass]
  | @insert p d hp ih =>
      have hdD := hclosed _ hd d (Finset.subset_insert _ _)
      have hnorm := (support_norm_pos N d
        (fun a ha => lt_trans zero_lt_one (hN d hdD a ha))).le
      have hstep := mul_le_mul_of_nonneg_left
        (upperSupportMass_insert_le N D hclosed hN d p hp) hnorm
      have hih := ih hdD
      change (∏ a ∈ insert p d, N a) * upperSupportMass N D (insert p d) ≤ _
      rw [Finset.prod_insert hp]
      dsimp only [supportNorm] at hstep hih
      nlinarith

theorem supportMobius_abs (d u : Finset π) :
    |supportMobius d u| = if d ⊆ u then 1 else 0 := by
  by_cases h : d ⊆ u <;> simp [supportMobius, h, abs_pow]

/-- The normalized finite Selberg coefficients are bounded by one. This
discharges the weight hypothesis in the finite counting error estimate. -/
theorem support_optimal_weight_abs_le_one (N : π → ℝ) (D : Finset (Finset π))
    (hclosed : ∀ u ∈ D, ∀ d, d ⊆ u → d ∈ D)
    (hN : ∀ u ∈ D, ∀ p ∈ u, 1 < N p) {d : Finset π} (hd : d ∈ D) :
    let G := ∑ u ∈ D, (supportPhi N u)⁻¹
    let y := fun u => (-1 : ℝ) ^ u.card / (supportPhi N u * G)
    |supportSelbergWeight N D y d| ≤ 1 := by
  classical
  let G := ∑ u ∈ D, (supportPhi N u)⁻¹
  let y := fun u : Finset π => (-1 : ℝ) ^ u.card / (supportPhi N u * G)
  have hG : 0 < G := support_normalizing_sum_pos N D ⟨d, hd⟩ hN
  have hnorm : 0 ≤ supportNorm N d :=
    (support_norm_pos N d (fun p hp => lt_trans zero_lt_one (hN d hd p hp))).le
  change |supportSelbergWeight N D y d| ≤ 1
  have hsum : |∑ u ∈ D, supportMobius d u * y u| ≤ upperSupportMass N D d / G := by
    calc
      _ ≤ ∑ u ∈ D, |supportMobius d u * y u| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u ∈ D, if d ⊆ u then (supportPhi N u)⁻¹ / G else 0 := by
        apply Finset.sum_congr rfl
        intro u hu
        have hphi : 0 < supportPhi N u := support_phi_pos N u (hN u hu)
        rw [abs_mul, supportMobius_abs]
        by_cases hdu : d ⊆ u
        · simp only [hdu, ite_true, one_mul, y, abs_div, abs_pow, abs_neg,
            abs_one, one_pow, abs_mul, abs_of_pos hphi, abs_of_pos hG]
          field_simp
        · simp [hdu]
      _ = upperSupportMass N D d / G := by
        rw [upperSupportMass, Finset.sum_div, Finset.sum_filter]
  calc
    |supportSelbergWeight N D y d| =
        supportNorm N d * |∑ u ∈ D, supportMobius d u * y u| := by
      rw [supportSelbergWeight, abs_mul, abs_of_nonneg hnorm]
    _ ≤ supportNorm N d * (upperSupportMass N D d / G) :=
      mul_le_mul_of_nonneg_left hsum hnorm
    _ = (supportNorm N d * upperSupportMass N D d) / G := by ring
    _ ≤ G / G := div_le_div_of_nonneg_right
      (support_norm_mul_upperMass_le N D hclosed hN d hd) hG.le
    _ = 1 := div_self hG.ne'

end Weights

end FreshGaussian
