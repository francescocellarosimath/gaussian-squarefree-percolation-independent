import FreshGaussian.BlockCoordinates
import FreshGaussian.BlockWalkBounds

/-! Every site of a right-hand block is within `H` of its adjacent side. -/
namespace FreshGaussian

noncomputable section

def blockSideSegmentPoint (H : ℕ) (a : LatticeVertex) (s : BlockSide) (u : ℝ) : ℂ :=
  (1-u) • physicalBlockVertex H (blockSideSrc a s) +
    u • physicalBlockVertex H (blockSideDst a s)

private theorem norm_sub_horizontal_projection_le (z : GaussianInt) (y H : ℝ)
    (hy : |(z.im : ℝ)-y| ≤ H) : ‖(z : ℂ) - ⟨(z.re : ℝ),y⟩‖ ≤ H := by
  have h := Complex.norm_le_abs_re_add_abs_im ((z : ℂ) - ⟨(z.re : ℝ),y⟩)
  simp only [Complex.sub_re, Complex.sub_im, ← GaussianInt.intCast_re,
    ← GaussianInt.intCast_im, sub_self, abs_zero, zero_add] at h
  exact h.trans hy

private theorem norm_sub_vertical_projection_le (z : GaussianInt) (x H : ℝ)
    (hx : |(z.re : ℝ)-x| ≤ H) : ‖(z : ℂ) - ⟨x,(z.im : ℝ)⟩‖ ≤ H := by
  have h := Complex.norm_le_abs_re_add_abs_im ((z : ℂ) - ⟨x,(z.im : ℝ)⟩)
  simp only [Complex.sub_re, Complex.sub_im, ← GaussianInt.intCast_re,
    ← GaussianInt.intCast_im, sub_self, abs_zero, add_zero] at h
  exact h.trans hx

/-- A point of the closed right-hand square projects onto the selected side at distance at most `H`.
The actual half-open block satisfies the required closed coordinate bounds. -/
theorem blockSite_near_side (H : ℕ) (hH : 0 < H) (heven : Even H)
    (a : LatticeVertex) (s : BlockSide) {z : GaussianInt}
    (hz : z ∈ blockSites H (blockSideRight a s)) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, ‖(z : ℂ) - blockSideSegmentPoint H a s u‖ ≤ H := by
  have hp : (0 : ℝ) < H := by exact_mod_cast hH
  have hn : (H : ℝ) ≠ 0 := hp.ne'
  have hb := mem_blockSites_centered_bounds H heven (blockSideRight a s) hz
  fin_cases s
  · simp only [blockSideRight] at hb
    push_cast at hb
    let u : ℝ := ((z.re : ℝ) - ((H : ℝ)*a.1 - H/2))/H
    have hu₀ : 0 ≤ u := div_nonneg (by linarith [hb.1]) hp.le
    have hu₁ : u ≤ 1 := (div_le_one hp).mpr (by linarith [hb.2.1])
    refine ⟨u,⟨hu₀,hu₁⟩,?_⟩
    have heq : blockSideSegmentPoint H a 0 u = ⟨(z.re : ℝ),(H : ℝ)*a.2-H/2⟩ := by
      apply Complex.ext <;> simp [blockSideSegmentPoint, physicalBlockVertex,
        blockSideSrc, blockSideDst, u] <;> field_simp <;> ring
    change ‖(z : ℂ) - blockSideSegmentPoint H a 0 u‖ ≤ H
    rw [heq]
    apply norm_sub_horizontal_projection_le
    rw [abs_le]
    constructor <;> linarith [hb.2.2.1,hb.2.2.2]
  · simp only [blockSideRight] at hb
    push_cast at hb
    let u : ℝ := ((z.im : ℝ) - ((H : ℝ)*a.2 - H/2))/H
    have hu₀ : 0 ≤ u := div_nonneg (by linarith [hb.2.2.1]) hp.le
    have hu₁ : u ≤ 1 := (div_le_one hp).mpr (by linarith [hb.2.2.2])
    refine ⟨u,⟨hu₀,hu₁⟩,?_⟩
    have heq : blockSideSegmentPoint H a 1 u = ⟨(H : ℝ)*a.1+H/2,(z.im : ℝ)⟩ := by
      apply Complex.ext <;> simp [blockSideSegmentPoint, physicalBlockVertex,
        blockSideSrc, blockSideDst, u] <;> field_simp <;> ring
    change ‖(z : ℂ) - blockSideSegmentPoint H a 1 u‖ ≤ H
    rw [heq]
    apply norm_sub_vertical_projection_le
    rw [abs_le]
    constructor <;> linarith [hb.1,hb.2.1]
  · simp only [blockSideRight] at hb
    push_cast at hb
    let u : ℝ := (((H : ℝ)*a.1 + H/2) - (z.re : ℝ))/H
    have hu₀ : 0 ≤ u := div_nonneg (by linarith [hb.2.1]) hp.le
    have hu₁ : u ≤ 1 := (div_le_one hp).mpr (by linarith [hb.1])
    refine ⟨u,⟨hu₀,hu₁⟩,?_⟩
    have heq : blockSideSegmentPoint H a 2 u = ⟨(z.re : ℝ),(H : ℝ)*a.2+H/2⟩ := by
      apply Complex.ext <;> simp [blockSideSegmentPoint, physicalBlockVertex,
        blockSideSrc, blockSideDst, u] <;> field_simp <;> ring
    change ‖(z : ℂ) - blockSideSegmentPoint H a 2 u‖ ≤ H
    rw [heq]
    apply norm_sub_horizontal_projection_le
    rw [abs_le]
    constructor <;> linarith [hb.2.2.1,hb.2.2.2]
  · simp only [blockSideRight] at hb
    push_cast at hb
    let u : ℝ := (((H : ℝ)*a.2 + H/2) - (z.im : ℝ))/H
    have hu₀ : 0 ≤ u := div_nonneg (by linarith [hb.2.2.2]) hp.le
    have hu₁ : u ≤ 1 := (div_le_one hp).mpr (by linarith [hb.2.2.1])
    refine ⟨u,⟨hu₀,hu₁⟩,?_⟩
    have heq : blockSideSegmentPoint H a 3 u = ⟨(H : ℝ)*a.1-H/2,(z.im : ℝ)⟩ := by
      apply Complex.ext <;> simp [blockSideSegmentPoint, physicalBlockVertex,
        blockSideSrc, blockSideDst, u] <;> field_simp <;> ring
    change ‖(z : ℂ) - blockSideSegmentPoint H a 3 u‖ ≤ H
    rw [heq]
    apply norm_sub_vertical_projection_le
    rw [abs_le]
    constructor <;> linarith [hb.1,hb.2.1]

/-- Scaling the normalized `l¹` bound bounds the physical Euclidean norm. -/
theorem physicalBlockVertex_norm_le (H : ℕ) {v : LatticeVertex} {R : ℝ}
    (hv : |(v.1 : ℝ)| + |(v.2 : ℝ)| ≤ R) :
    ‖physicalBlockVertex H v‖ ≤ (H : ℝ)/2 * R := by
  have hp : (0 : ℝ) ≤ (H : ℝ)/2 := by positivity
  calc
    ‖physicalBlockVertex H v‖ ≤
        |(H : ℝ)/2 * v.1| + |(H : ℝ)/2 * v.2| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = (H : ℝ)/2 * (|(v.1 : ℝ)| + |(v.2 : ℝ)|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hp]
      ring
    _ ≤ (H : ℝ)/2 * R := mul_le_mul_of_nonneg_left hv hp

/-- Every point of a selected side has the radius bound from coordinate variation. -/
theorem boundaryTrail_side_norm_le {A : Finset LatticeVertex}
    (H : ℕ) (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A))
    (hcross : BoundaryTrailCrosses t) {k : ℕ} (hk : k < t.length)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖blockSideSegmentPoint H (t.edge k).val.1 (t.edge k).val.2 u‖ ≤
      (t.length * H : ℕ) / (2:ℝ) := by
  have hv₁ := physicalBlockVertex_norm_le H (boundaryTrail_vertex_l1_le_length t hcross hk.le)
  have hv₂ := physicalBlockVertex_norm_le H
    (boundaryTrail_vertex_l1_le_length t hcross (Nat.succ_le_of_lt hk))
  have hc : t.vertex (k+1) = blockSideDst (t.edge k).val.1 (t.edge k).val.2 :=
    t.consecutive k hk
  rw [hc] at hv₂
  change ‖physicalBlockVertex H (blockSideSrc (t.edge k).val.1 (t.edge k).val.2)‖ ≤ _ at hv₁
  have hu₀ : 0 ≤ 1-u := by linarith [hu.2]
  unfold blockSideSegmentPoint
  calc
    ‖(1-u) • physicalBlockVertex H (blockSideSrc (t.edge k).val.1 (t.edge k).val.2) +
        u • physicalBlockVertex H (blockSideDst (t.edge k).val.1 (t.edge k).val.2)‖ ≤
      ‖(1-u) • physicalBlockVertex H (blockSideSrc (t.edge k).val.1 (t.edge k).val.2)‖ +
        ‖u • physicalBlockVertex H (blockSideDst (t.edge k).val.1 (t.edge k).val.2)‖ := norm_add_le _ _
    _ ≤ (1-u) * ((H : ℝ)/2*t.length) + u * ((H : ℝ)/2*t.length) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hu₀, abs_of_nonneg hu.1]
      exact add_le_add (mul_le_mul_of_nonneg_left hv₁ hu₀)
        (mul_le_mul_of_nonneg_left hv₂ hu.1)
    _ = (t.length * H : ℕ) / (2:ℝ) := by push_cast; ring

/-- The sites on the right of a crossing boundary have the paper's radius estimate. -/
theorem boundaryTrailSites_norm_le (H : ℕ) (hH : 0 < H) (heven : Even H)
    {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A))
    (hcross : BoundaryTrailCrosses t) {z : GaussianInt} (hz : z ∈ boundaryTrailSites H t) :
    ‖(z : ℂ)‖ ≤ (t.length * H : ℕ) / (2:ℝ) + H := by
  obtain ⟨a,ha,hza⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨u,hu,hd⟩ := blockSite_near_side H hH heven (t.edge k).val.1 (t.edge k).val.2 hza
  have hside := boundaryTrail_side_norm_le H t hcross (Finset.mem_range.mp hk) hu
  calc
    ‖(z : ℂ)‖ ≤ ‖(z : ℂ)-blockSideSegmentPoint H (t.edge k).val.1 (t.edge k).val.2 u‖ +
        ‖blockSideSegmentPoint H (t.edge k).val.1 (t.edge k).val.2 u‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        ((z : ℂ)-blockSideSegmentPoint H (t.edge k).val.1 (t.edge k).val.2 u)
        (blockSideSegmentPoint H (t.edge k).val.1 (t.edge k).val.2 u)
    _ ≤ (t.length * H : ℕ) / (2:ℝ) + H := by linarith

end
end FreshGaussian
