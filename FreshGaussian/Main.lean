import FreshGaussian.MainAssembly
import FreshGaussian.TubeClosure

/-!
# Percolation of squarefree Gaussian integers

The unconditional existence theorem, obtained by combining the proved
angular sieve, finite tube-incidence bound, and actual block geometry.
-/

namespace FreshGaussian

/-- Some bounded Euclidean step gives an infinite component containing `1`
in the graph on nonzero squarefree Gaussian integers. -/
theorem exists_infinite_component :
    ∃ D : ℕ, 1 ≤ D ∧ (rootComponent D).Infinite := by
  obtain ⟨CT, hCT, J₀, htube⟩ := exists_tube_incidence_bound
  exact main_of_largePrimeTubeBound CT hCT J₀ htube

/-- The component in the theorem is the standard Mathlib connected component. -/
theorem exists_infinite_connected_component :
    ∃ D : ℕ, 1 ≤ D ∧
      (((distanceGraph D).connectedComponentMk root).supp).Infinite := by
  obtain ⟨D, hD, hInfinite⟩ := exists_infinite_component
  exact ⟨D, hD, (rootComponent_eq_supp D) ▸ hInfinite⟩

/-- Equivalently, finite squarefree paths with one fixed step bound reach
beyond every prescribed natural radius. -/
theorem exists_unbounded_reachable :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ R : ℕ, ∃ z : Site,
      (distanceGraph D).Reachable root z ∧
        (R : ℝ) < ‖((z : GaussianInt) : ℂ)‖ := by
  exact mainStatement_iff_finitePathStatement.mp exists_infinite_component

end FreshGaussian
