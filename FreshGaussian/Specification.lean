import FreshGaussian.Graph

/-!
# Checks on the intended graph statement

The distance-zero graph is edgeless and its root component is a singleton.
These checks supplement the direct definition review; they do not assert the
paper's existence theorem.
-/

namespace FreshGaussian

theorem distanceGraph_zero : distanceGraph 0 = ⊥ := by
  apply SimpleGraph.ext
  funext z w
  apply propext
  constructor
  · rintro ⟨hne, hdist⟩
    have hzero : ‖((z : GaussianInt) : ℂ) - ((w : GaussianInt) : ℂ)‖ = 0 :=
      le_antisymm (by simpa using hdist) (norm_nonneg _)
    have heq : (z : GaussianInt) = (w : GaussianInt) :=
      GaussianInt.toComplex_injective (sub_eq_zero.mp (norm_eq_zero.mp hzero))
    exact (hne (Subtype.ext heq)).elim
  · intro h
    exact h.elim

theorem rootComponent_zero : rootComponent 0 = {root} := by
  ext z
  simp only [mem_rootComponent, distanceGraph_zero, SimpleGraph.reachable_bot,
    Set.mem_singleton_iff, eq_comm]

theorem not_percolates_zero : ¬ Percolates 0 := by
  unfold Percolates
  rw [rootComponent_zero]
  intro h
  exact h (Set.finite_singleton root)

end FreshGaussian
