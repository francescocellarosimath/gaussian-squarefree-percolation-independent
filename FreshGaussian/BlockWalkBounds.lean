import FreshGaussian.BlockBoundary

/-! Coordinate variation bounds for closed square-grid trails. -/
namespace FreshGaussian

/-- Total variation of a finite real coordinate sequence. -/
def coordinateVariation (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, |x (k+1)-x k|

private theorem max_difference (d : ℝ) : max d 0 - max (-d) 0 = d := by
  by_cases h : 0 ≤ d
  · rw [max_eq_left h, max_eq_right (by linarith : -d ≤ 0)]; ring
  · rw [max_eq_right (by linarith : d ≤ 0), max_eq_left (by linarith : 0 ≤ -d)]; ring

private theorem max_sum (d : ℝ) : max d 0 + max (-d) 0 = |d| := by
  by_cases h : 0 ≤ d
  · rw [max_eq_left h, max_eq_right (by linarith : -d ≤ 0), abs_of_nonneg h]; ring
  · rw [max_eq_right (by linarith : d ≤ 0), max_eq_left (by linarith : 0 ≤ -d),
      abs_of_nonpos (by linarith : d ≤ 0)]; ring

private theorem closed_positive_variation (x : ℕ → ℝ) (n : ℕ) (hc : x n = x 0) :
    2 * (∑ k ∈ Finset.range n, max (x (k+1)-x k) 0) = coordinateVariation x n ∧
    2 * (∑ k ∈ Finset.range n, max (-(x (k+1)-x k)) 0) = coordinateVariation x n := by
  have hd : (∑ k ∈ Finset.range n, max (x (k+1)-x k) 0) -
      (∑ k ∈ Finset.range n, max (-(x (k+1)-x k)) 0) = 0 := by
    rw [← Finset.sum_sub_distrib]
    simp only [max_difference]
    simpa only [hc, sub_self] using finite_difference_sum x n
  have ha : (∑ k ∈ Finset.range n, max (x (k+1)-x k) 0) +
      (∑ k ∈ Finset.range n, max (-(x (k+1)-x k)) 0) = coordinateVariation x n := by
    rw [← Finset.sum_add_distrib]
    simp only [max_sum, coordinateVariation]
  constructor <;> linarith

private theorem coordinate_difference_le_positive (x : ℕ → ℝ) (n : ℕ)
    {i j : ℕ} (hij : j ≤ i) (hi : i ≤ n) :
    x i - x j ≤ ∑ k ∈ Finset.range n, max (x (k+1)-x k) 0 := by
  calc
    x i - x j = ∑ k ∈ Finset.Ico j i, (x (k+1)-x k) := by
      rw [Finset.sum_Ico_eq_sub _ hij, finite_difference_sum x i, finite_difference_sum x j]
      ring
    _ ≤ ∑ k ∈ Finset.Ico j i, max (x (k+1)-x k) 0 :=
      Finset.sum_le_sum fun k _ => le_max_left _ _
    _ ≤ ∑ k ∈ Finset.range n, max (x (k+1)-x k) 0 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans_le hi)
      · intro k _ _; exact le_max_right _ _

/-- A closed coordinate walk must traverse every difference in both directions. -/
theorem twice_coordinate_difference_le_variation (x : ℕ → ℝ) (n : ℕ)
    (hc : x n = x 0) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    2 * (x i - x j) ≤ coordinateVariation x n := by
  rcases le_total j i with h | h
  · have hp := coordinate_difference_le_positive x n h hi
    have he := (closed_positive_variation x n hc).1
    linarith
  · have hp := coordinate_difference_le_positive (fun k => -x k) n h hj
    have he := (closed_positive_variation x n hc).2
    have heq : (∑ k ∈ Finset.range n, max (-x (k+1) - -x k) 0) =
        ∑ k ∈ Finset.range n, max (-(x (k+1)-x k)) 0 := by
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      ring
    rw [heq] at hp
    linarith

/-- If zero lies between two vertices, every vertex is bounded by half the variation. -/
theorem twice_abs_coordinate_le_variation (x : ℕ → ℝ) (n : ℕ)
    (hc : x n = x 0) (hlo : ∃ j ≤ n, x j ≤ 0) (hhi : ∃ j ≤ n, 0 ≤ x j)
    {i : ℕ} (hi : i ≤ n) : 2 * |x i| ≤ coordinateVariation x n := by
  obtain ⟨j,hj,hj0⟩ := hlo
  obtain ⟨k,hk,hk0⟩ := hhi
  have h₁ := twice_coordinate_difference_le_variation x n hc hi hj
  have h₂ := twice_coordinate_difference_le_variation x n hc hk hi
  rcases le_total 0 (x i) with h | h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_nonpos h]; linarith

/-- Normalized square vertices avoid both coordinate axes. -/
theorem blockSideSrc_axes_ne_zero (a : LatticeVertex) (s : BlockSide) :
    (blockSideSrc a s).1 ≠ 0 ∧ (blockSideSrc a s).2 ≠ 0 := by
  fin_cases s <;> simp only [blockSideSrc] <;> constructor <;> omega

private theorem blockSide_step_variation (a : LatticeVertex) (s : BlockSide) :
    |((blockSideDst a s).1 : ℝ) - (blockSideSrc a s).1| +
      |((blockSideDst a s).2 : ℝ) - (blockSideSrc a s).2| = 2 := by
  fin_cases s <;> simp only [blockSideSrc, blockSideDst] <;> push_cast <;>
    ring_nf <;> norm_num

/-- Total coordinate variation is twice the number of normalized square sides. -/
theorem boundaryTrail_coordinateVariation {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) :
    coordinateVariation (fun k => ((t.vertex k).1 : ℝ)) t.length +
      coordinateVariation (fun k => ((t.vertex k).2 : ℝ)) t.length = 2 * t.length := by
  unfold coordinateVariation
  rw [← Finset.sum_add_distrib]
  calc
    (∑ k ∈ Finset.range t.length,
      (|((t.vertex (k+1)).1 : ℝ) - (t.vertex k).1| +
        |((t.vertex (k+1)).2 : ℝ) - (t.vertex k).2|)) =
        ∑ _k ∈ Finset.range t.length, (2 : ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hc := t.consecutive k (Finset.mem_range.mp hk)
      change t.vertex (k+1) = boundaryBlockDst A (t.edge k) at hc
      rw [hc]
      exact blockSide_step_variation (t.edge k).val.1 (t.edge k).val.2
    _ = 2 * t.length := by simp [mul_comm]

/-- The two half-axis crossing witnesses used to select the boundary trail. -/
def BoundaryTrailCrosses {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) : Prop :=
  (∃ k ∈ Finset.range t.length, 0 < (t.vertex k).1 ∧
    axisCharge (t.vertex k) (t.vertex (k+1)) ≠ 0) ∧
  (∃ k ∈ Finset.range t.length, (t.vertex k).1 ≤ 0 ∧
    axisCharge (t.vertex k) (t.vertex (k+1)) ≠ 0)

private theorem boundaryTrail_coordinate_closed {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) :
    ((t.vertex t.length).1 : ℝ) = (t.vertex 0).1 ∧
      ((t.vertex t.length).2 : ℝ) = (t.vertex 0).2 := by
  rw [t.vertex_closed]
  exact ⟨rfl,rfl⟩

private theorem boundaryTrail_zero_between_coordinates {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A))
    (hcross : BoundaryTrailCrosses t) :
    (∃ j ≤ t.length, ((t.vertex j).1 : ℝ) ≤ 0) ∧
    (∃ j ≤ t.length, 0 ≤ ((t.vertex j).1 : ℝ)) ∧
    (∃ j ≤ t.length, ((t.vertex j).2 : ℝ) ≤ 0) ∧
    (∃ j ≤ t.length, 0 ≤ ((t.vertex j).2 : ℝ)) := by
  obtain ⟨⟨i,hi,hix,hicharge⟩,⟨j,hj,hjx,_⟩⟩ := hcross
  have hy₁ := (blockSideSrc_axes_ne_zero (t.edge i).val.1 (t.edge i).val.2).2
  have hy₂ := (blockSideSrc_axes_ne_zero (t.edge (i+1)).val.1 (t.edge (i+1)).val.2).2
  have hy := nonzero_axisCharge_crosses (t.vertex i) (t.vertex (i+1)) hy₁ hy₂ hicharge
  refine ⟨⟨j,(Finset.mem_range.mp hj).le,by exact_mod_cast hjx⟩,
    ⟨i,(Finset.mem_range.mp hi).le,by exact_mod_cast hix.le⟩,?_⟩
  rcases hy with ⟨hylo,hyhi⟩ | ⟨hylo,hyhi⟩
  · exact ⟨⟨i,(Finset.mem_range.mp hi).le,by exact_mod_cast hylo.le⟩,
      ⟨i+1,by have := Finset.mem_range.mp hi; omega,by exact_mod_cast hyhi.le⟩⟩
  · exact ⟨⟨i+1,by have := Finset.mem_range.mp hi; omega,by exact_mod_cast hylo.le⟩,
      ⟨i,(Finset.mem_range.mp hi).le,by exact_mod_cast hyhi.le⟩⟩

/-- The normalized trail lies in the `l¹` ball of radius its number of sides. -/
theorem boundaryTrail_vertex_l1_le_length {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A))
    (hcross : BoundaryTrailCrosses t) {k : ℕ} (hk : k ≤ t.length) :
    |((t.vertex k).1 : ℝ)| + |((t.vertex k).2 : ℝ)| ≤ t.length := by
  obtain ⟨hxl,hxh,hyl,hyh⟩ := boundaryTrail_zero_between_coordinates t hcross
  obtain ⟨hcx,hcy⟩ := boundaryTrail_coordinate_closed t
  have hx := twice_abs_coordinate_le_variation (fun k => ((t.vertex k).1 : ℝ))
    t.length hcx hxl hxh hk
  have hy := twice_abs_coordinate_le_variation (fun k => ((t.vertex k).2 : ℝ))
    t.length hcy hyl hyh hk
  have hv := boundaryTrail_coordinateVariation t
  linarith

/-- A crossing closed square-grid trail contains at least four sides. -/
theorem boundaryTrail_four_le_length {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A))
    (hcross : BoundaryTrailCrosses t) : 4 ≤ t.length := by
  obtain ⟨⟨i,hi,hix,hicharge⟩,⟨j,hj,hjx,_⟩⟩ := hcross
  have hi' : i ≤ t.length := (Finset.mem_range.mp hi).le
  have hj' : j ≤ t.length := (Finset.mem_range.mp hj).le
  have hi₁' : i+1 ≤ t.length := Finset.mem_range.mp hi
  have hj0 : (t.vertex j).1 ≠ 0 :=
    (blockSideSrc_axes_ne_zero (t.edge j).val.1 (t.edge j).val.2).1
  have hxgap : (2:ℝ) ≤ ((t.vertex i).1 : ℝ) - (t.vertex j).1 := by
    have hx : (2:ℤ) ≤ (t.vertex i).1 - (t.vertex j).1 := by omega
    exact_mod_cast hx
  obtain ⟨hcx,hcy⟩ := boundaryTrail_coordinate_closed t
  have hxvar := twice_coordinate_difference_le_variation
    (fun k => ((t.vertex k).1 : ℝ)) t.length hcx hi' hj'
  have hy₁ := (blockSideSrc_axes_ne_zero (t.edge i).val.1 (t.edge i).val.2).2
  have hy₂ := (blockSideSrc_axes_ne_zero (t.edge (i+1)).val.1 (t.edge (i+1)).val.2).2
  have hy := nonzero_axisCharge_crosses (t.vertex i) (t.vertex (i+1)) hy₁ hy₂ hicharge
  have hyvar : (4:ℝ) ≤ coordinateVariation (fun k => ((t.vertex k).2 : ℝ)) t.length := by
    rcases hy with ⟨hylo,hyhi⟩ | ⟨hylo,hyhi⟩
    · have hv := twice_coordinate_difference_le_variation
        (fun k => ((t.vertex k).2 : ℝ)) t.length hcy hi₁' hi'
      have hgap : (2:ℝ) ≤ ((t.vertex (i+1)).2 : ℝ) - (t.vertex i).2 := by
        have hh : (2:ℤ) ≤ (t.vertex (i+1)).2 - (t.vertex i).2 := by omega
        exact_mod_cast hh
      linarith
    · have hv := twice_coordinate_difference_le_variation
        (fun k => ((t.vertex k).2 : ℝ)) t.length hcy hi' hi₁'
      have hgap : (2:ℝ) ≤ ((t.vertex i).2 : ℝ) - (t.vertex (i+1)).2 := by
        have hh : (2:ℤ) ≤ (t.vertex i).2 - (t.vertex (i+1)).2 := by omega
        exact_mod_cast hh
      linarith
  have hv := boundaryTrail_coordinateVariation t
  have hn : (4:ℝ) ≤ t.length := by linarith
  exact_mod_cast hn

end FreshGaussian
