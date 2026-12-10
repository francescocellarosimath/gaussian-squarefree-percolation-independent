import FreshGaussian.Arithmetic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice

/-!
The exact Euclidean distance graph in the paper, with the equivalence between its infinite-component
and finite-path formulations. The target percolation proposition is defined, not asserted.
-/

namespace FreshGaussian

/-- Vertices of the squarefree Gaussian graph. -/
abbrev Site := {z : GaussianInt // IsSquarefreeSite z}

/-- The distinguished squarefree site `1`. -/
def root : Site := ⟨1, isSquarefreeSite_one⟩

@[simp] theorem root_val : (root : GaussianInt) = 1 := rfl

/-- The paper's graph: distinct sites at Euclidean distance at most the natural step bound. -/
def distanceGraph (D : ℕ) : SimpleGraph Site where
  Adj z w := z ≠ w ∧ ‖((z : GaussianInt) : ℂ) - ((w : GaussianInt) : ℂ)‖ ≤ (D : ℝ)
  symm := ⟨fun z w h => ⟨h.1.symm, by simpa only [norm_sub_rev] using h.2⟩⟩
  loopless := ⟨fun z h => h.1 rfl⟩

@[simp] theorem distanceGraph_adj (D : ℕ) (z w : Site) :
    (distanceGraph D).Adj z w ↔ z ≠ w ∧
      ‖((z : GaussianInt) : ℂ) - ((w : GaussianInt) : ℂ)‖ ≤ (D : ℝ) := Iff.rfl

/-- Increasing the step bound retains all graph edges. -/
theorem distanceGraph_mono {D E : ℕ} (h : D ≤ E) : distanceGraph D ≤ distanceGraph E := by
  intro z w hzw
  exact ⟨hzw.1, hzw.2.trans (by exact_mod_cast h)⟩

/-- Increasing the step bound retains all finite paths. -/
theorem reachable_mono {D E : ℕ} (h : D ≤ E) {z w : Site}
    (hr : (distanceGraph D).Reachable z w) : (distanceGraph E).Reachable z w :=
  hr.mono (distanceGraph_mono h)

/-- The root component as a set of vertices. -/
def rootComponent (D : ℕ) : Set Site := {z | (distanceGraph D).Reachable root z}

@[simp] theorem mem_rootComponent (D : ℕ) (z : Site) :
    z ∈ rootComponent D ↔ (distanceGraph D).Reachable root z := Iff.rfl

@[simp] theorem root_mem_rootComponent (D : ℕ) : root ∈ rootComponent D :=
  SimpleGraph.Reachable.refl root

theorem rootComponent_mono {D E : ℕ} (h : D ≤ E) : rootComponent D ⊆ rootComponent E :=
  fun _ hr => reachable_mono h hr

/-- The vertex set is the support of the standard Mathlib component of `1`. -/
theorem rootComponent_eq_supp (D : ℕ) : rootComponent D =
    ((distanceGraph D).connectedComponentMk root).supp := by
  ext z
  simp only [mem_rootComponent, SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_comm]

/-- A bounded Gaussian lattice ball is finite, by embedding it in an integer coordinate box. -/
theorem finite_gaussian_ball (R : ℕ) :
    {z : GaussianInt | ‖(z : ℂ)‖ ≤ (R : ℝ)}.Finite := by
  apply Set.Finite.of_injOn (f := fun z : GaussianInt => (z.re, z.im))
    (t := Set.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Set.Icc (-(R : ℤ)) (R : ℤ))
  · intro z hz
    have hre := (Complex.abs_re_le_norm (z : ℂ)).trans hz
    have him := (Complex.abs_im_le_norm (z : ℂ)).trans hz
    rw [← GaussianInt.intCast_re z] at hre
    rw [← GaussianInt.intCast_im z] at him
    have hre' : -(R : ℤ) ≤ z.re ∧ z.re ≤ (R : ℤ) := by exact_mod_cast abs_le.mp hre
    have him' : -(R : ℤ) ≤ z.im ∧ z.im ≤ (R : ℤ) := by exact_mod_cast abs_le.mp him
    exact ⟨hre', him'⟩
  · intro z _ w _ h
    exact Zsqrtd.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  · exact (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)

/-- A bounded integer Gaussian norm also gives a finite set. -/
theorem finite_gaussian_q_ball (R : ℕ) : {z : GaussianInt | q z ≤ R}.Finite := by
  apply (finite_gaussian_ball R).subset
  intro z hz
  exact (complex_norm_le_q z).trans (by exact_mod_cast hz)

/-- Bounded sets of graph vertices are finite. -/
theorem finite_site_ball (R : ℕ) :
    {z : Site | ‖((z : GaussianInt) : ℂ)‖ ≤ (R : ℝ)}.Finite := by
  apply Set.Finite.of_injOn (f := fun z : Site => (z : GaussianInt))
    (t := {z : GaussianInt | ‖(z : ℂ)‖ ≤ (R : ℝ)})
  · exact fun _ hz => hz
  · exact fun _ _ _ _ h => Subtype.ext h
  · exact finite_gaussian_ball R

/-- Every vertex has only finitely many neighbors in the distance graph. -/
theorem finite_neighbors (D : ℕ) (z : Site) : ((distanceGraph D).neighborSet z).Finite := by
  obtain ⟨R, hR⟩ := exists_nat_ge ‖((z : GaussianInt) : ℂ)‖
  apply (finite_site_ball (D + R)).subset
  intro w hw
  have hd := hw.2
  calc
    ‖((w : GaussianInt) : ℂ)‖ =
        ‖(((w : GaussianInt) : ℂ) - ((z : GaussianInt) : ℂ)) + ((z : GaussianInt) : ℂ)‖ := by
      rw [sub_add_cancel]
    _ ≤ ‖((w : GaussianInt) : ℂ) - ((z : GaussianInt) : ℂ)‖ + ‖((z : GaussianInt) : ℂ)‖ :=
      norm_add_le _ _
    _ ≤ (D : ℝ) + (R : ℝ) := add_le_add (by simpa only [norm_sub_rev] using hd) hR
    _ = ((D + R : ℕ) : ℝ) := by norm_cast

/-- Any finite set of sites lies in one natural-radius ball. -/
theorem finite_sites_bounded (S : Set Site) (hS : S.Finite) :
    ∃ R : ℕ, ∀ z ∈ S, ‖((z : GaussianInt) : ℂ)‖ ≤ (R : ℝ) := by
  obtain ⟨B, hB⟩ := (hS.image fun z : Site => ‖((z : GaussianInt) : ℂ)‖).bddAbove
  obtain ⟨R, hR⟩ := exists_nat_ge B
  exact ⟨R, fun z hz => (hB ⟨z, hz, rfl⟩).trans hR⟩

/-- A fixed graph has an infinite component at `1`. -/
def Percolates (D : ℕ) : Prop := (rootComponent D).Infinite

/-- The finite-path formulation for a fixed bound. -/
def EscapesEveryRadius (D : ℕ) : Prop :=
  ∀ R : ℕ, ∃ z : Site, (distanceGraph D).Reachable root z ∧
    (R : ℝ) < ‖((z : GaussianInt) : ℂ)‖

/-- Bounded Gaussian lattice sets are finite, so infinitude is equivalent to finite paths escaping
all natural radii. -/
theorem percolates_iff_escapesEveryRadius (D : ℕ) :
    Percolates D ↔ EscapesEveryRadius D := by
  constructor
  · intro h R
    by_contra hnone
    have hbound : rootComponent D ⊆
        {z : Site | ‖((z : GaussianInt) : ℂ)‖ ≤ (R : ℝ)} := by
      intro z hz
      exact le_of_not_gt (fun hlt => hnone ⟨z, hz, hlt⟩)
    exact h ((finite_site_ball R).subset hbound)
  · intro h hfinite
    obtain ⟨R, hR⟩ := finite_sites_bounded _ hfinite
    obtain ⟨z, hz, hnorm⟩ := h R
    exact (not_lt_of_ge (hR z hz)) hnorm

/-- Percolation persists when the allowed Euclidean step is increased. -/
theorem percolates_mono {D E : ℕ} (h : D ≤ E) (hD : Percolates D) : Percolates E :=
  hD.mono (rootComponent_mono h)

/-- The qualitative main theorem's exact proposition. This declaration is a definition only. -/
def MainStatement : Prop := ∃ D : ℕ, 1 ≤ D ∧ Percolates D

/-- The equivalent finite-path target in the appendix. -/
def FinitePathStatement : Prop := ∃ D : ℕ, 1 ≤ D ∧ EscapesEveryRadius D

theorem mainStatement_iff_finitePathStatement : MainStatement ↔ FinitePathStatement := by
  simp only [MainStatement, FinitePathStatement, percolates_iff_escapesEveryRadius]

end FreshGaussian
