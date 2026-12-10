import Mathlib

namespace FreshGaussian

def IsSquarefreeSite (z : GaussianInt) : Prop := z ≠ 0 ∧ Squarefree z

@[simp] theorem isSquarefreeSite_one : IsSquarefreeSite 1 :=
  ⟨one_ne_zero, squarefree_one⟩

abbrev Site := {z : GaussianInt // IsSquarefreeSite z}

def root : Site := ⟨1, isSquarefreeSite_one⟩

def distanceGraph (D : ℕ) : SimpleGraph Site where
  Adj z w := z ≠ w ∧ ‖((z : GaussianInt) : ℂ) - ((w : GaussianInt) : ℂ)‖ ≤ (D : ℝ)
  symm := ⟨fun z w h => ⟨h.1.symm, by simpa only [norm_sub_rev] using h.2⟩⟩
  loopless := ⟨fun z h => h.1 rfl⟩

def rootComponent (D : ℕ) : Set Site := {z | (distanceGraph D).Reachable root z}

theorem exists_infinite_component :
    ∃ D : ℕ, 1 ≤ D ∧ (rootComponent D).Infinite := sorry

theorem exists_infinite_connected_component :
    ∃ D : ℕ, 1 ≤ D ∧
      (((distanceGraph D).connectedComponentMk root).supp).Infinite := sorry

theorem exists_unbounded_reachable :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ R : ℕ, ∃ z : Site,
      (distanceGraph D).Reachable root z ∧
        (R : ℝ) < ‖((z : GaussianInt) : ℂ)‖ := sorry

end FreshGaussian
