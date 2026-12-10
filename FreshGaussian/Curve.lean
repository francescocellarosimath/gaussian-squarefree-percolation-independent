import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! The finite unit-mesh curves used in the tube and interpolation estimates. -/
namespace FreshGaussian

noncomputable section

/-- A stopped, affine unit-mesh curve, with its geometric Lipschitz property. -/
structure UnitMeshCurve (N : ℕ) where
  toFun : ℝ → ℂ
  one_lipschitz : LipschitzWith 1 toFun
  affine_unit : ∀ k : ℕ, k < N → ∀ t : ℝ, (k : ℝ) ≤ t → t ≤ k + 1 →
    toFun t = toFun k + (t - k) • (toFun (k + 1) - toFun k)
  left_const : ∀ t : ℝ, t ≤ 0 → toFun t = toFun 0
  right_const : ∀ t : ℝ, (N : ℝ) ≤ t → toFun t = toFun N

instance (N : ℕ) : CoeFun (UnitMeshCurve N) (fun _ => ℝ → ℂ) := ⟨UnitMeshCurve.toFun⟩

/-- The closed radius-`W` tube over the actual finite time interval. -/
def curveTube {N : ℕ} (f : UnitMeshCurve N) (W : ℝ) : Set ℂ :=
  {z | ∃ t ∈ Set.Icc (0 : ℝ) N, ‖z - f t‖ ≤ W}

/-- Clipping a real parameter to the unit interval. -/
def unitClamp (t : ℝ) : ℝ := max 0 (min 1 t)

theorem unitClamp_lipschitz : LipschitzWith 1 unitClamp := by
  change LipschitzWith 1 (fun x : ℝ => max 0 (min 1 x))
  simpa only [id_eq, min_comm] using (LipschitzWith.id.min_const 1).const_max 0

@[simp] theorem unitClamp_of_nonpos {t : ℝ} (ht : t ≤ 0) : unitClamp t = 0 := by
  simp [unitClamp, min_eq_right (by linarith : t ≤ 1), max_eq_left ht]

@[simp] theorem unitClamp_of_one_le {t : ℝ} (ht : 1 ≤ t) : unitClamp t = 1 := by
  simp [unitClamp, min_eq_left ht]

@[simp] theorem unitClamp_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : unitClamp t = t := by
  simp [unitClamp, min_eq_right h1, max_eq_right h0]

/-- The straight segment from `a` to `b`, stopped before time `n` and after `n+1`. -/
def stoppedSegment (a b : ℂ) (n t : ℝ) : ℂ := a + unitClamp (t - n) • (b - a)

theorem stoppedSegment_lipschitz {a b : ℂ} (hab : ‖b - a‖ ≤ 1) (n : ℝ) :
    LipschitzWith 1 (stoppedSegment a b n) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hc := unitClamp_lipschitz.dist_le_mul (x - n) (y - n)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hc ⊢
  have hd : (x - n) - (y - n) = x - y := by ring
  rw [hd] at hc
  rw [dist_eq_norm]
  have heq : stoppedSegment a b n x - stoppedSegment a b n y =
      (unitClamp (x - n) - unitClamp (y - n)) • (b - a) := by
    simp [stoppedSegment, sub_smul]
  rw [heq, norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) hab).trans hc

/-- Gluing two unit-Lipschitz functions at a common value preserves the constant. -/
theorem one_lipschitz_glue {g h : ℝ → ℂ} (hg : LipschitzWith 1 g)
    (hh : LipschitzWith 1 h) (a : ℝ) (ha : g a = h a) :
    LipschitzWith 1 (fun t => if t ≤ a then g t else h t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  by_cases hx : x ≤ a <;> by_cases hy : y ≤ a
  · simpa only [ite_eq_left hx, ite_eq_left hy, NNReal.coe_one, one_mul] using hg.dist_le_mul x y
  · simp only [ite_eq_left hx, ite_eq_right hy]
    have h1 := hg.dist_le_mul x a
    have h2 := hh.dist_le_mul a y
    simp only [NNReal.coe_one, one_mul] at h1 h2
    calc
      dist (g x) (h y) ≤ dist (g x) (g a) + dist (h a) (h y) := by
        rw [ha]; exact dist_triangle _ _ _
      _ ≤ dist x a + dist a y := add_le_add h1 h2
      _ = dist x y := by
        rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
          abs_of_nonpos (by linarith : x - a ≤ 0),
          abs_of_nonpos (by linarith : a - y ≤ 0),
          abs_of_nonpos (by linarith : x - y ≤ 0)]
        ring
  · simp only [ite_eq_right hx, ite_eq_left hy]
    have h1 := hh.dist_le_mul x a
    have h2 := hg.dist_le_mul a y
    simp only [NNReal.coe_one, one_mul] at h1 h2
    calc
      dist (h x) (g y) ≤ dist (h x) (h a) + dist (g a) (g y) := by
        rw [ha]; exact dist_triangle _ _ _
      _ ≤ dist x a + dist a y := add_le_add h1 h2
      _ = dist x y := by
        rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
          abs_of_nonneg (by linarith : 0 ≤ x - a),
          abs_of_nonneg (by linarith : 0 ≤ a - y),
          abs_of_nonneg (by linarith : 0 ≤ x - y)]
        ring
  · simpa only [ite_eq_right hx, ite_eq_right hy, NNReal.coe_one, one_mul] using hh.dist_le_mul x y

/-- Recursive linear interpolation of a finite initial vertex sequence. -/
def meshInterpolant (v : ℕ → ℂ) : ℕ → ℝ → ℂ
  | 0, _ => v 0
  | n + 1, t => if t ≤ n then meshInterpolant v n t
      else stoppedSegment (v n) (v (n + 1)) n t

@[simp] theorem meshInterpolant_right (v : ℕ → ℂ) (n : ℕ) {t : ℝ}
    (ht : (n : ℝ) ≤ t) : meshInterpolant v n t = v n := by
  induction n with
  | zero => rfl
  | succ n _ =>
    have hn : ¬t ≤ (n : ℝ) := by push_cast at ht; linarith
    have h1 : 1 ≤ t - (n : ℝ) := by push_cast at ht; linarith
    simp [meshInterpolant, hn, stoppedSegment, unitClamp_of_one_le h1]

@[simp] theorem meshInterpolant_left (v : ℕ → ℂ) (n : ℕ) {t : ℝ}
    (ht : t ≤ 0) : meshInterpolant v n t = v 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : t ≤ (n : ℝ) := ht.trans (Nat.cast_nonneg n)
    simp [meshInterpolant, hn, ih]

theorem meshInterpolant_vertex (v : ℕ → ℂ) {n k : ℕ} (hk : k ≤ n) :
    meshInterpolant v n (k : ℝ) = v k := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    by_cases hkn : k ≤ n
    · simp [meshInterpolant, Nat.cast_le.mpr hkn, ih hkn]
    · have : k = n + 1 := by omega
      subst k
      exact meshInterpolant_right v (n + 1) le_rfl

theorem meshInterpolant_lipschitz (v : ℕ → ℂ) (n : ℕ)
    (hv : ∀ k < n, ‖v (k + 1) - v k‖ ≤ 1) :
    LipschitzWith 1 (meshInterpolant v n) := by
  induction n with
  | zero =>
    change LipschitzWith 1 (fun _ : ℝ => v 0)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp
  | succ n ih =>
    apply one_lipschitz_glue (ih (fun k hk => hv k (by omega)))
      (stoppedSegment_lipschitz (hv n (by omega)) n) n
    simp [stoppedSegment]

theorem meshInterpolant_affine (v : ℕ → ℂ) {n k : ℕ} (hk : k < n)
    {t : ℝ} (hlo : (k : ℝ) ≤ t) (hhi : t ≤ k + 1) :
    meshInterpolant v n t = v k + (t - k) • (v (k + 1) - v k) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hkn : k < n
    · have htn : t ≤ (n : ℝ) := by
        have : (k + 1 : ℝ) ≤ n := by exact_mod_cast hkn
        exact hhi.trans this
      simp only [meshInterpolant, ite_eq_left htn]
      exact ih hkn
    · have hke : k = n := by omega
      subst k
      by_cases htn : t ≤ (n : ℝ)
      · have ht : t = (n : ℝ) := le_antisymm htn hlo
        subst t
        simp [meshInterpolant]
      · have h0 : 0 ≤ t - (n : ℝ) := by linarith
        have h1 : t - (n : ℝ) ≤ 1 := by linarith
        simp [meshInterpolant, htn, stoppedSegment, unitClamp_of_mem h0 h1]

/-- Every finite sequence with unit-bounded steps supplies an actual curve. -/
def UnitMeshCurve.ofVertices (N : ℕ) (v : ℕ → ℂ)
    (hv : ∀ k < N, ‖v (k + 1) - v k‖ ≤ 1) : UnitMeshCurve N where
  toFun := meshInterpolant v N
  one_lipschitz := meshInterpolant_lipschitz v N hv
  affine_unit := by
    intro k hk t hlo hhi
    rw [meshInterpolant_vertex v (Nat.le_of_lt hk)]
    have he : meshInterpolant v N ((k : ℝ) + 1) = v (k + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        meshInterpolant_vertex v (by omega : k + 1 ≤ N)
    rw [he]
    exact meshInterpolant_affine v hk hlo hhi
  left_const := by intro t ht; simp [meshInterpolant_left v N ht]
  right_const := by intro t ht; simp [meshInterpolant_right v N ht]

@[simp] theorem UnitMeshCurve.ofVertices_vertex (N : ℕ) (v : ℕ → ℂ)
    (hv : ∀ k < N, ‖v (k + 1) - v k‖ ≤ 1) {k : ℕ} (hk : k ≤ N) :
    UnitMeshCurve.ofVertices N v hv (k : ℝ) = v k :=
  meshInterpolant_vertex v hk

end
end FreshGaussian
