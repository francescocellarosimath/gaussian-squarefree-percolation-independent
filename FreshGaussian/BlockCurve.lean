import FreshGaussian.BlockCoordinates
import FreshGaussian.Curve

/-! Unit-mesh parametrization of the actual square-block boundary trail. -/

namespace FreshGaussian

noncomputable section

/-- Stretching time and space by the same positive integer preserves unit speed. -/
def UnitMeshCurve.integerStretch {p : ℕ} (g : UnitMeshCurve p) (H : ℕ) (hH : 0 < H) :
    UnitMeshCurve (p * H) where
  toFun := fun t => (H : ℝ) • g (t / H)
  one_lipschitz := by
    have hHr : (0 : ℝ) < H := by exact_mod_cast hH
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul]
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hHr]
    calc
      (H : ℝ) * dist (g (x / H)) (g (y / H)) ≤ (H : ℝ) * dist (x / H) (y / H) := by
        gcongr
        simpa using g.one_lipschitz.dist_le_mul (x / H) (y / H)
      _ = dist x y := by
        rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hHr]
        field_simp
  affine_unit := by
    intro k hk t hlo hhi
    have hHr : (0 : ℝ) < H := by exact_mod_cast hH
    let j := k / H
    have hj : j < p := (Nat.div_lt_iff_lt_mul hH).mpr hk
    have hjlo : (j : ℝ) * H ≤ (k : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self k H
    have hjhi : (k : ℝ) + 1 ≤ ((j : ℝ) + 1) * H := by
      have hh := Nat.succ_le_iff.mpr (Nat.lt_mul_div_succ k hH)
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, mul_comm] using
        (show ((k + 1 : ℕ) : ℝ) ≤ ((H * (k / H + 1) : ℕ) : ℝ) by exact_mod_cast hh)
    have hat := g.affine_unit j hj (t / H)
      ((le_div_iff₀ hHr).mpr (hjlo.trans hlo))
      ((div_le_iff₀ hHr).mpr (hhi.trans hjhi))
    have hak := g.affine_unit j hj ((k : ℝ) / H)
      ((le_div_iff₀ hHr).mpr hjlo)
      ((div_le_iff₀ hHr).mpr (by linarith))
    have hak1 := g.affine_unit j hj (((k : ℝ) + 1) / H)
      ((le_div_iff₀ hHr).mpr (by linarith))
      ((div_le_iff₀ hHr).mpr hjhi)
    rw [hat, hak, hak1]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero, zero_mul, add_zero] <;>
      field_simp <;> ring
  left_const := by
    intro t ht
    have hHr : (0 : ℝ) < H := by exact_mod_cast hH
    rw [g.left_const (t / H) (div_nonpos_of_nonpos_of_nonneg ht hHr.le)]
    simp
  right_const := by
    intro t ht
    have hHr : (0 : ℝ) < H := by exact_mod_cast hH
    have hp : (p : ℝ) ≤ t / H := by
      apply (le_div_iff₀ hHr).mpr
      exact_mod_cast ht
    rw [g.right_const (t / H) hp]
    have hdiv : ((p * H : ℕ) : ℝ) / H = p := by
      push_cast
      field_simp
    rw [hdiv, g.right_const p le_rfl]

@[simp] theorem UnitMeshCurve.integerStretch_apply {p : ℕ} (g : UnitMeshCurve p)
    (H : ℕ) (hH : 0 < H) (t : ℝ) :
    g.integerStretch H hH t = (H : ℝ) • g (t / H) := rfl

/-- Every coarse affine side is retained under the unit-mesh time subdivision. -/
theorem UnitMeshCurve.integerStretch_side {p : ℕ} (g : UnitMeshCurve p)
    (H : ℕ) (hH : 0 < H) {j : ℕ} (hj : j < p) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    g.integerStretch H hH ((H : ℝ) * (j + u)) =
      (1 - u) • ((H : ℝ) • g j) + u • ((H : ℝ) • g (j + 1)) := by
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  rw [UnitMeshCurve.integerStretch_apply, mul_div_cancel_left₀ _ (ne_of_gt hHr),
    g.affine_unit j hj (j + u) (by linarith) (by linarith)]
  simp only [add_sub_cancel_left]
  module

/-- Normalization turns edges of length at most `H` into unit-bounded edges. -/
theorem longVertices_normalized_step (p H : ℕ) (hH : 0 < H) (v : ℕ → ℂ)
    (hv : ∀ j < p, ‖v (j + 1) - v j‖ ≤ (H : ℝ)) :
    ∀ j < p, ‖(H : ℝ)⁻¹ • v (j + 1) - (H : ℝ)⁻¹ • v j‖ ≤ 1 := by
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  intro j hj
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hHr)]
  calc
    (H : ℝ)⁻¹ * ‖v (j + 1) - v j‖ ≤ (H : ℝ)⁻¹ * H :=
      mul_le_mul_of_nonneg_left (hv j hj) (inv_nonneg.mpr hHr.le)
    _ = 1 := inv_mul_cancel₀ (ne_of_gt hHr)

/-- Subdivide bounded coarse edges into an actual unit-mesh curve. -/
def UnitMeshCurve.ofLongVertices (p H : ℕ) (hH : 0 < H) (v : ℕ → ℂ)
    (hv : ∀ j < p, ‖v (j + 1) - v j‖ ≤ (H : ℝ)) : UnitMeshCurve (p * H) :=
  (UnitMeshCurve.ofVertices p (fun j => (H : ℝ)⁻¹ • v j)
    (longVertices_normalized_step p H hH v hv)).integerStretch H hH

/-- The long-edge construction retains every original vertex at its proper time. -/
theorem UnitMeshCurve.ofLongVertices_vertex (p H : ℕ) (hH : 0 < H) (v : ℕ → ℂ)
    (hv : ∀ j < p, ‖v (j + 1) - v j‖ ≤ (H : ℝ)) {j : ℕ} (hj : j ≤ p) :
    UnitMeshCurve.ofLongVertices p H hH v hv ((H : ℝ) * j) = v j := by
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  unfold UnitMeshCurve.ofLongVertices
  rw [UnitMeshCurve.integerStretch_apply, mul_div_cancel_left₀ _ (ne_of_gt hHr),
    UnitMeshCurve.ofVertices_vertex _ _ _ hj, smul_smul, mul_inv_cancel₀ (ne_of_gt hHr), one_smul]

/-- The whole of every original side occurs in the unit-mesh subdivision. -/
theorem UnitMeshCurve.ofLongVertices_side (p H : ℕ) (hH : 0 < H) (v : ℕ → ℂ)
    (hv : ∀ j < p, ‖v (j + 1) - v j‖ ≤ (H : ℝ))
    {j : ℕ} (hj : j < p) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    UnitMeshCurve.ofLongVertices p H hH v hv ((H : ℝ) * (j + u)) =
      (1 - u) • v j + u • v (j + 1) := by
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  unfold UnitMeshCurve.ofLongVertices
  rw [UnitMeshCurve.integerStretch_side _ H hH hj hu0 hu1,
    UnitMeshCurve.ofVertices_vertex _ _ _ hj.le]
  have hj1 : j + 1 ≤ p := by omega
  have he : UnitMeshCurve.ofVertices p (fun j => (H : ℝ)⁻¹ • v j)
      (longVertices_normalized_step p H hH v hv) ((j : ℝ) + 1) =
      (H : ℝ)⁻¹ • v (j + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      UnitMeshCurve.ofVertices_vertex p (fun j => (H : ℝ)⁻¹ • v j)
        (longVertices_normalized_step p H hH v hv) hj1
  rw [he]
  simp only [smul_smul, mul_inv_cancel₀ (ne_of_gt hHr), one_smul]

/-- The side parameter is always within the actual finite curve time interval. -/
theorem longVertices_side_time_mem (p H : ℕ) {j : ℕ} (hj : j < p)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (H : ℝ) * (j + u) ∈ Set.Icc (0 : ℝ) (p * H : ℕ) := by
  constructor
  · positivity
  · have hjp : (j : ℝ) + 1 ≤ p := by exact_mod_cast hj
    have h := mul_le_mul_of_nonneg_left (show (j : ℝ) + u ≤ p by linarith)
      (show (0 : ℝ) ≤ H by positivity)
    simpa [Nat.cast_mul, mul_comm] using h

/-- A physical block side has length at most its side length. -/
theorem physicalBlockSide_step_norm_le (H : ℕ) (a : LatticeVertex) (s : BlockSide) :
    ‖physicalBlockVertex H (blockSideDst a s) - physicalBlockVertex H (blockSideSrc a s)‖ ≤
      (H : ℝ) := by
  calc
    _ ≤ |(physicalBlockVertex H (blockSideDst a s) -
        physicalBlockVertex H (blockSideSrc a s)).re| +
        |(physicalBlockVertex H (blockSideDst a s) -
        physicalBlockVertex H (blockSideSrc a s)).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = _ := by
      fin_cases s <;> dsimp [physicalBlockVertex, blockSideDst, blockSideSrc] <;>
        push_cast <;> ring_nf <;> simp

/-- The actual coarse boundary has physical edge lengths bounded by `H`. -/
theorem boundaryTrail_physical_step_le (H : ℕ) {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) :
    ∀ j < t.length, ‖physicalBlockVertex H (t.vertex (j + 1)) -
      physicalBlockVertex H (t.vertex j)‖ ≤ (H : ℝ) := by
  intro j hj
  have hc := t.consecutive j hj
  change t.vertex (j + 1) = boundaryBlockDst A (t.edge j) at hc
  rw [hc]
  exact physicalBlockSide_step_norm_le H (t.edge j).val.1 (t.edge j).val.2

/-- The actual closed boundary, traversed with unit-mesh speed. -/
def boundaryTrailCurve (H : ℕ) (hH : 0 < H) {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) :
    UnitMeshCurve (t.length * H) :=
  UnitMeshCurve.ofLongVertices t.length H hH (fun j => physicalBlockVertex H (t.vertex j))
    (boundaryTrail_physical_step_le H t)

/-- Every physical side of the actual trail is in the constructed curve trace. -/
theorem boundaryTrailCurve_side (H : ℕ) (hH : 0 < H) {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A))
    {j : ℕ} (hj : j < t.length) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    boundaryTrailCurve H hH t ((H : ℝ) * (j + u)) =
      (1 - u) • physicalBlockVertex H (t.vertex j) +
        u • physicalBlockVertex H (t.vertex (j + 1)) := by
  exact UnitMeshCurve.ofLongVertices_side t.length H hH _ _ hj hu0 hu1

/-- The physical boundary curve retains the closed trail's endpoints. -/
theorem boundaryTrailCurve_closed (H : ℕ) (hH : 0 < H) {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) :
    boundaryTrailCurve H hH t (t.length * H : ℕ) = boundaryTrailCurve H hH t 0 := by
  have hp := UnitMeshCurve.ofLongVertices_vertex t.length H hH
    (fun j => physicalBlockVertex H (t.vertex j)) (boundaryTrail_physical_step_le H t) (le_refl t.length)
  have h0 := UnitMeshCurve.ofLongVertices_vertex t.length H hH
    (fun j => physicalBlockVertex H (t.vertex j)) (boundaryTrail_physical_step_le H t) (Nat.zero_le t.length)
  change boundaryTrailCurve H hH t ((H : ℝ) * t.length) =
    physicalBlockVertex H (t.vertex t.length) at hp
  change boundaryTrailCurve H hH t ((H : ℝ) * (0 : ℕ)) =
    physicalBlockVertex H (t.vertex 0) at h0
  rw [t.vertex_closed] at hp
  simpa [Nat.cast_mul, mul_comm] using hp.trans h0.symm

/-- Every original physical side is contained in the finite boundary trace. -/
theorem boundaryTrailCurve_side_mem (H : ℕ) (hH : 0 < H) {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A))
    {j : ℕ} (hj : j < t.length) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∃ time ∈ Set.Icc (0 : ℝ) (t.length * H : ℕ),
      boundaryTrailCurve H hH t time =
        (1 - u) • physicalBlockVertex H (t.vertex j) +
          u • physicalBlockVertex H (t.vertex (j + 1)) := by
  exact ⟨(H : ℝ) * (j + u), longVertices_side_time_mem t.length H hj hu0 hu1,
    boundaryTrailCurve_side H hH t hj hu0 hu1⟩

end

end FreshGaussian
