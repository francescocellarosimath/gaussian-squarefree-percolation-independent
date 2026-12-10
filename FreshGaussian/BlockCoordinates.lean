import FreshGaussian.BlockBoundary

/-! Physical coordinates of the doubled square-grid boundary vertices. -/
namespace FreshGaussian

/-- Doubled block coordinates, scaled to the physical grid of side length `H`. -/
noncomputable def physicalBlockVertex (H : ℕ) (v : LatticeVertex) : ℂ :=
  ⟨(H : ℝ) / 2 * v.1, (H : ℝ) / 2 * v.2⟩

end FreshGaussian
