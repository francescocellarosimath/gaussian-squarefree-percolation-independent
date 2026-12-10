import FreshGaussian.BlockCertificate
import FreshGaussian.ParameterChoice

namespace FreshGaussian

open scoped BigOperators

/-- The precise finite tube estimate needed by the covering argument. -/
def LargePrimeTubeBound (CT : ℝ) (J₀ : ℕ) : Prop :=
  ∀ J : ℕ, J₀ ≤ J → ∀ N : ℕ, 1 ≤ N → ∀ f : UnitMeshCurve N,
    ∀ W : ℝ, 0 ≤ W → W ≤ Real.sqrt ((2 : ℝ) ^ J) / 4 →
    ∀ F : Finset GaussianInt, ∀ X : GaussianInt → Finset GaussianInt,
    (∀ p ∈ F, Canonical p ∧ Prime p ∧ (2 : ℝ) ^ J ≤ (q p : ℝ)) →
    (∀ p ∈ F, ∀ z ∈ X p, p ^ 2 ∣ z) →
    (∀ p ∈ F, ∀ z ∈ X p, (z : ℂ) ∈ curveTube f W) →
    (∑ p ∈ F, (((X p).card - 1 : ℕ) : ℝ)) ≤ CT * (N : ℝ)

/-- All geometric and arithmetic ingredients are actual theorems here.
The single explicit input is the finite tube estimate, supplied separately. -/
theorem main_of_largePrimeTubeBound (CT : ℝ) (hCT : 0 < CT) (J₀ : ℕ)
    (htube : LargePrimeTubeBound CT J₀) : MainStatement := by
  classical
  obtain ⟨k, hk, hJ, hparam⟩ := exists_smallPrimeBudget_dyadic_scale CT J₀
  let H : ℕ := 2 ^ k
  have hH : 4 ≤ H := by
    dsimp [H]
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have heven : Even H := dyadic_scale_even (k := k) (by omega)
  have hQNat : smallPrimeCutoff H = 2 ^ (2 * k + 4) := by
    simpa only [smallPrimeCutoff, H] using dyadic_cutoff_identity k
  have hQreal : (2 : ℝ) ^ (2 * k + 4) = (smallPrimeCutoff H : ℝ) := by
    exact_mod_cast hQNat.symm
  have hwidth : (H : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ (2 * k + 4)) / 4 := by
    rw [hQreal]
    have heq : (smallPrimeCutoff H : ℝ) = (4 * (H : ℝ)) ^ 2 := by
      simp only [smallPrimeCutoff, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      ring
    rw [heq, Real.sqrt_sq (by positivity)]
    norm_num
  have hInfinite : (goodBlockComponent H).Infinite := by
    intro hfinite
    obtain ⟨L, f, B, hB, _hbad, hsize, hLlower, hLupper, hUtube, hUbad⟩ :=
      finite_goodBlockComponent_boundary_certificate H hH heven hfinite
    let U := B.biUnion (blockSites H)
    let Q := smallPrimeCutoff H
    let P := (canonicalPrimesLE L).filter (fun p => Q ≤ q p)
    let X := fun p : GaussianInt => U.filter (fun z => p ^ 2 ∣ z)
    let S := primeSquareCover U (canonicalPrimesLE Q)
    have hL : 1 ≤ L := by omega
    have hP : ∀ p ∈ P, Canonical p ∧ Prime p ∧
        (2 : ℝ) ^ (2 * k + 4) ≤ (q p : ℝ) := by
      intro p hp
      obtain ⟨hpL, hpQ⟩ := Finset.mem_filter.mp hp
      have hp' := mem_canonicalPrimesLE.mp hpL
      refine ⟨hp'.2.1, hp'.2.2, ?_⟩
      rw [hQreal]
      exact_mod_cast hpQ
    have hlattice : ∀ p ∈ P, ∀ z ∈ X p, p ^ 2 ∣ z := by
      intro p _ z hz
      exact (Finset.mem_filter.mp hz).2
    have htubex : ∀ p ∈ P, ∀ z ∈ X p, (z : ℂ) ∈ curveTube f H := by
      intro p _ z hz
      exact hUtube z (Finset.mem_filter.mp hz).1
    have hrepeats := htube (2 * k + 4) hJ L hL f H (by positivity)
      hwidth P X hP hlattice htubex
    have hindices : (P.card : ℝ) ≤ 9 * (L : ℝ) := by
      have hc : P.card ≤ (canonicalPrimesLE L).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      exact_mod_cast hc.trans (card_canonicalPrimesLE_le L hL)
    have hcover : U ⊆ S ∪ P.biUnion X := by
      intro z hz
      have hzb := hUbad z hz
      obtain ⟨p, hpL, hpdvd⟩ := exists_mem_canonicalPrimesLE_sq_dvd hzb.1 hzb.2.1 hzb.2.2.2
      by_cases hpQ : q p ≤ Q
      · apply Finset.mem_union.mpr
        left
        apply mem_primeSquareCover.mpr
        refine ⟨hz, p, ?_, hpdvd⟩
        have hp' := mem_canonicalPrimesLE.mp hpL
        exact mem_canonicalPrimesLE.mpr ⟨hpQ, hp'.2.1, hp'.2.2⟩
      · apply Finset.mem_union.mpr
        right
        apply Finset.mem_biUnion.mpr
        exact ⟨p, Finset.mem_filter.mpr ⟨hpL, by omega⟩,
          Finset.mem_filter.mpr ⟨hz, hpdvd⟩⟩
    have hsmall : (S.card : ℝ) ≤ (B.card : ℝ) * smallPrimeBudget H := by
      exact card_blocks_small_prime_sq_cover_le H Q B
    have hLupper' : (L : ℝ) ≤ 4 * (H : ℝ) * (B.card : ℝ) := by
      exact_mod_cast hLupper
    have hscale : smallPrimeBudget H + 4 * (9 + CT) * (H : ℝ) < (H : ℝ) ^ 2 := by
      simpa only [H, add_comm CT 9] using hparam
    exact finite_cover_impossible U S P X B.card H (smallPrimeBudget H) 9 CT L
      (Finset.card_pos.mpr hB) (by linarith) hsize hcover hsmall hindices hrepeats hLupper' hscale
  refine ⟨3 * H, by omega, ?_⟩
  exact percolates_of_infinite_goodBlockComponent H hH hInfinite

end FreshGaussian
