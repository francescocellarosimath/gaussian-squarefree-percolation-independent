import FreshGaussian.BlockCurve
import FreshGaussian.BlockTubeGeometry

/-! The finite boundary certificate for the actual centered Gaussian blocks. -/
namespace FreshGaussian

noncomputable section

/-- The union of the selected right-hand blocks lies in the actual curve tube of width `H`. -/
theorem boundaryTrailSites_subset_curveTube (H : ℕ) (hH : 0 < H) (heven : Even H)
    {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) :
    ∀ z ∈ boundaryTrailSites H t,
      (z : ℂ) ∈ curveTube (boundaryTrailCurve H hH t) H := by
  intro z hz
  obtain ⟨a,ha,hza⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨u,hu,hd⟩ := blockSite_near_side H hH heven (t.edge k).val.1 (t.edge k).val.2 hza
  have hk' := Finset.mem_range.mp hk
  refine ⟨(H : ℝ)*(k+u),longVertices_side_time_mem t.length H hk' hu.1 hu.2,?_⟩
  have hc : t.vertex (k+1) = blockSideDst (t.edge k).val.1 (t.edge k).val.2 :=
    t.consecutive k hk'
  rw [boundaryTrailCurve_side H hH t hk' hu.1 hu.2, hc]
  exact hd

/-- Every selected bad site has norm at most the full duration. -/
theorem boundaryTrailSites_norm_le_duration (H : ℕ) (hH : 0 < H) (heven : Even H)
    {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A))
    (hcross : BoundaryTrailCrosses t) {z : GaussianInt} (hz : z ∈ boundaryTrailSites H t) :
    ‖(z : ℂ)‖ ≤ (t.length * H : ℕ) := by
  have hr := boundaryTrailSites_norm_le H hH heven t hcross hz
  have hp := boundaryTrail_four_le_length t hcross
  have hl : 4 * H ≤ t.length * H := Nat.mul_le_mul_right H hp
  have hl' : 4 * (H : ℝ) ≤ (t.length * H : ℕ) := by exact_mod_cast hl
  linarith

/-- The complete finite boundary certificate: an actual stopped unit-mesh curve,
actual bad blocks, exact site count, the length bounds, tube inclusion and radius.
The curve is constructed from the distinct-edge crossing trail of the canceled boundary. -/
theorem finite_goodBlockComponent_boundary_certificate (H : ℕ) (hH : 4 ≤ H)
    (heven : Even H) (hfinite : (goodBlockComponent H).Finite) :
    ∃ L : ℕ, ∃ f : UnitMeshCurve L, ∃ F : Finset LatticeVertex,
      F.Nonempty ∧ (∀ a ∈ F, ¬ GoodBlock H a) ∧
      (F.biUnion (blockSites H)).card = F.card * H ^ 2 ∧
      4 * H ≤ L ∧ L ≤ 4 * H * F.card ∧
      (∀ z ∈ F.biUnion (blockSites H), (z : ℂ) ∈ curveTube f H) ∧
      (∀ z ∈ F.biUnion (blockSites H), z ≠ 0 ∧ ¬ Squarefree z ∧
        ‖(z : ℂ)‖ ≤ (L : ℝ)/2 + H ∧ ‖(z : ℂ)‖ ≤ L) := by
  have hpos : 0 < H := by omega
  obtain ⟨A,hA,t,hcross⟩ := finite_goodBlockComponent_crossing_trail H hfinite
  change BoundaryTrailCrosses t at hcross
  refine ⟨t.length*H,boundaryTrailCurve H hpos t,boundaryTrailRightBlocks t,
    boundaryTrailRightBlocks_nonempty t,boundaryTrailRightBlocks_bad H hH A hA t,
    boundaryTrailSites_card H hpos t,?_,?_,boundaryTrailSites_subset_curveTube H hpos heven t,?_⟩
  · exact Nat.mul_le_mul_right H (boundaryTrail_four_le_length t hcross)
  · have ht := Nat.mul_le_mul_right H (boundaryTrail_length_le_four_card_right t)
    nlinarith
  · intro z hz
    obtain ⟨hz0,hzs⟩ := boundaryTrailSites_not_squarefree H hH A hA t z hz
    exact ⟨hz0,hzs,boundaryTrailSites_norm_le H hpos heven t hcross hz,
      boundaryTrailSites_norm_le_duration H hpos heven t hcross hz⟩

end
end FreshGaussian
