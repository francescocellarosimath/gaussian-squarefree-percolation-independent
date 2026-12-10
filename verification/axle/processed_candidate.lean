import Mathlib

set_option maxRecDepth 2000
set_option warningAsError true
set_option linter.unusedVariables.analyzeTactics true

/-! Generated AXLE representation of the polished independent proof.
See merge_manifest.json for all source hashes and the exact line map. -/

-- BEGIN ORIGINAL MODULE FreshGaussian.Arithmetic
section AxleModule00

/-!
Foundational arithmetic for the squarefree Gaussian graph.
All Gaussian integers, primes, and squarefreeness predicates are the standard Mathlib objects.
-/

namespace FreshGaussian

/-- The sites in the paper: nonzero squarefree Gaussian integers. -/
def IsSquarefreeSite (z : GaussianInt) : Prop := z ≠ 0 ∧ Squarefree z

/-- The integer-valued Gaussian norm, regarded as a natural number. -/
def q (z : GaussianInt) : ℕ := z.norm.natAbs

@[simp] theorem q_zero : q 0 = 0 := by simp [q, Zsqrtd.norm]
@[simp] theorem q_one : q 1 = 1 := by simp [q, Zsqrtd.norm_one]

@[simp] theorem q_mul (z w : GaussianInt) : q (z * w) = q z * q w := by
  simp [q, Zsqrtd.norm_mul, Int.natAbs_mul]

@[simp] theorem q_pow (z : GaussianInt) (n : ℕ) : q (z ^ n) = q z ^ n := by
  induction n with
  | zero => simp
  | succ n hn => simp [pow_succ, hn]

@[simp] theorem q_eq_zero {z : GaussianInt} : q z = 0 ↔ z = 0 := by
  simp [q, GaussianInt.norm_eq_zero]

theorem one_le_q {z : GaussianInt} (hz : z ≠ 0) : 1 ≤ q z := by
  have : q z ≠ 0 := by simpa using hz
  omega

@[simp] theorem q_cast (z : GaussianInt) : (q z : ℝ) = Complex.normSq (z : ℂ) := by
  rw [q, GaussianInt.natCast_natAbs_norm, GaussianInt.intCast_real_norm]

/-- Multiplicativity of the paper's squared Euclidean norm. -/
theorem gaussian_norm_mul (z w : GaussianInt) :
    (z * w).norm = z.norm * w.norm := Zsqrtd.norm_mul z w

/-- A nonzero Gaussian integer has Euclidean norm at least one. -/
theorem one_le_complex_norm {z : GaussianInt} (hz : z ≠ 0) : 1 ≤ ‖(z : ℂ)‖ := by
  apply Complex.one_le_normSq_iff.mp
  rw [← q_cast]
  exact_mod_cast one_le_q hz

/-- The Euclidean norm is at most the integer norm. -/
theorem complex_norm_le_q (z : GaussianInt) : ‖(z : ℂ)‖ ≤ (q z : ℝ) := by
  by_cases hz : z = 0
  · subst z
    simp [GaussianInt.toComplex_zero]
  · have hone : (1 : ℝ) ≤ (q z : ℝ) := by exact_mod_cast one_le_q hz
    have hsq : ‖(z : ℂ)‖ ^ 2 = (q z : ℝ) := by
      rw [q_cast, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (z : ℂ)]

/-- The norm of the square is the squared Gaussian norm. -/
theorem complex_norm_sq (z : GaussianInt) : ‖((z ^ 2 : GaussianInt) : ℂ)‖ = (q z : ℝ) := by
  rw [map_pow, norm_pow, q_cast, Complex.normSq_eq_norm_sq]

/-- A Gaussian prime has integer norm at least two. -/
theorem two_le_q_of_prime {p : GaussianInt} (hp : Prime p) : 2 ≤ q p := by
  have hpos := one_le_q hp.ne_zero
  have hne : q p ≠ 1 := by
    intro h
    exact hp.not_isUnit (Zsqrtd.norm_eq_one_iff.mp h)
  omega

/-- The imaginary Gaussian unit. -/
def gaussianI : GaussianInt := ⟨0, 1⟩

/-- Gaussian units are exactly the four units listed in the paper. -/
theorem isUnit_iff_four (z : GaussianInt) :
    IsUnit z ↔ z = 1 ∨ z = -1 ∨ z = gaussianI ∨ z = -gaussianI := by
  constructor
  · intro hu
    have hn : z.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) z).mpr hu
    obtain ⟨x, y⟩ := z
    change x * x - (-1) * y * y = 1 at hn
    have hx : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith [sq_nonneg y]
    have hy : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith [sq_nonneg x]
    obtain ⟨hxlo, hxhi⟩ := hx
    obtain ⟨hylo, hyhi⟩ := hy
    interval_cases x <;> interval_cases y <;>
      norm_num [gaussianI, Zsqrtd.ext_iff] at *
  · intro hu
    apply (Zsqrtd.norm_eq_one_iff' (by norm_num) z).mp
    rcases hu with rfl | rfl | rfl | rfl <;> norm_num [gaussianI, Zsqrtd.norm]

/-- UFD factorization identifies squarefreeness with prime-square nondivisibility. -/
theorem squarefree_iff_prime_sq_not_dvd {z : GaussianInt} (hz : z ≠ 0) :
    Squarefree z ↔ ∀ p : GaussianInt, Prime p → ¬ p ^ 2 ∣ z := by
  simpa only [← UniqueFactorizationMonoid.irreducible_iff_prime, pow_two] using
    (squarefree_iff_no_irreducibles hz)

/-- Equivalence of the standard predicate with the definition in the paper. -/
theorem isSquarefreeSite_iff (z : GaussianInt) :
    IsSquarefreeSite z ↔ z ≠ 0 ∧ ∀ p : GaussianInt, Prime p → ¬ p ^ 2 ∣ z := by
  constructor
  · rintro ⟨hz, hs⟩
    exact ⟨hz, (squarefree_iff_prime_sq_not_dvd hz).mp hs⟩
  · rintro ⟨hz, hs⟩
    exact ⟨hz, (squarefree_iff_prime_sq_not_dvd hz).mpr hs⟩

@[simp] theorem isSquarefreeSite_one : IsSquarefreeSite 1 :=
  ⟨one_ne_zero, squarefree_one⟩

/-- A nonzero nonsquarefree Gaussian integer has a prime-square divisor. -/
theorem exists_prime_sq_dvd {z : GaussianInt} (hz : z ≠ 0) (hs : ¬ Squarefree z) :
    ∃ p : GaussianInt, Prime p ∧ p ^ 2 ∣ z := by
  classical
  have h : ∃ p : GaussianInt, ∃ (_ : Prime p), p ^ 2 ∣ z := by
    simpa only [squarefree_iff_prime_sq_not_dvd hz, not_forall, not_imp, not_not] using hs
  obtain ⟨p, hp, hd⟩ := h
  exact ⟨p, hp, hd⟩

/-- The factor left after extracting a prime square remains nonzero. -/
theorem exists_prime_sq_mul {z : GaussianInt} (hz : z ≠ 0) (hs : ¬ Squarefree z) :
    ∃ p w : GaussianInt, Prime p ∧ w ≠ 0 ∧ z = p ^ 2 * w := by
  obtain ⟨p, hp, w, hw⟩ := exists_prime_sq_dvd hz hs
  refine ⟨p, w, hp, ?_, hw⟩
  intro hw0
  exact hz (by simpa [hw0] using hw)

/-- The witness cutoff: a nonzero multiple of a Gaussian square has modulus at least its norm. -/
theorem q_le_complex_norm_of_sq_dvd {p z : GaussianInt}
    (hz : z ≠ 0) (hd : p ^ 2 ∣ z) : (q p : ℝ) ≤ ‖(z : ℂ)‖ := by
  obtain ⟨w, hw⟩ := hd
  have hw0 : w ≠ 0 := by
    intro h
    exact hz (by simpa [h] using hw)
  calc
    (q p : ℝ) = ‖((p ^ 2 : GaussianInt) : ℂ)‖ := (complex_norm_sq p).symm
    _ ≤ ‖((p ^ 2 : GaussianInt) : ℂ)‖ * ‖(w : ℂ)‖ :=
      le_mul_of_one_le_right (norm_nonneg _) (one_le_complex_norm hw0)
    _ = ‖(z : ℂ)‖ := by rw [hw, map_mul, norm_mul]

/-- Distinct points of a prime-square lattice are separated by at least its norm.
The inequality is valid for every Gaussian square, including nonprime squares. -/
theorem q_le_complex_dist_of_sq_dvd {p z w : GaussianInt}
    (hz : p ^ 2 ∣ z) (hw : p ^ 2 ∣ w) (hzw : z ≠ w) :
    (q p : ℝ) ≤ ‖(z : ℂ) - (w : ℂ)‖ := by
  simpa only [map_sub] using
    q_le_complex_norm_of_sq_dvd (sub_ne_zero.mpr hzw) (dvd_sub hz hw)

/-- A prime-square witness with precisely the cutoff used in the paper. -/
theorem exists_prime_sq_witness {z : GaussianInt} (hz : z ≠ 0) (hs : ¬ Squarefree z) :
    ∃ p w : GaussianInt, Prime p ∧ w ≠ 0 ∧ z = p ^ 2 * w ∧
      (q p : ℝ) ≤ ‖(z : ℂ)‖ := by
  obtain ⟨p, w, hp, hw, heq⟩ := exists_prime_sq_mul hz hs
  exact ⟨p, w, hp, hw, heq, q_le_complex_norm_of_sq_dvd hz ⟨w, heq⟩⟩

end FreshGaussian
end AxleModule00
-- END ORIGINAL MODULE FreshGaussian.Arithmetic

-- BEGIN ORIGINAL MODULE FreshGaussian.Graph
section AxleModule01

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
end AxleModule01
-- END ORIGINAL MODULE FreshGaussian.Graph

-- BEGIN ORIGINAL MODULE FreshGaussian.BoundaryCharge
section AxleModule02

/-!
# Finite crossing charges

This module formalizes the additive crossing-count part of the paper's finite
boundary argument. It does not assume a Jordan curve theorem or a winding number.
The extraction of a boundary cycle from a finite block component remains separate.
-/

namespace FreshGaussian

abbrev LatticeVertex := ℤ × ℤ

def positiveIndicator (a : ℤ) : ℤ := if 0 < a then 1 else 0

def axisCharge (u v : LatticeVertex) : ℤ :=
  positiveIndicator v.2 - positiveIndicator u.2

def positiveAxisCharge (u v : LatticeVertex) : ℤ :=
  if 0 < u.1 then axisCharge u v else 0

def nonpositiveAxisCharge (u v : LatticeVertex) : ℤ :=
  if 0 < u.1 then 0 else axisCharge u v

theorem axisCharge_reverse (u v : LatticeVertex) :
    axisCharge v u = -axisCharge u v := by
  simp [axisCharge]

theorem horizontal_axisCharge (u v : LatticeVertex) (h : u.2 = v.2) :
    axisCharge u v = 0 := by
  simp [axisCharge, h]

theorem split_axisCharge (u v : LatticeVertex) :
    positiveAxisCharge u v + nonpositiveAxisCharge u v = axisCharge u v := by
  by_cases h : 0 < u.1 <;> simp [positiveAxisCharge, nonpositiveAxisCharge, h]

theorem finite_difference_sum {A : Type*} [AddCommGroup A] (f : ℕ → A) (n : ℕ) :
    (∑ k ∈ Finset.range n, (f (k + 1) - f k)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      abel

theorem closed_walk_axisCharge (v : ℕ → LatticeVertex) (n : ℕ)
    (hclosed : v n = v 0) :
    (∑ k ∈ Finset.range n, axisCharge (v k) (v (k + 1))) = 0 := by
  change (∑ k ∈ Finset.range n,
    (positiveIndicator (v (k + 1)).2 - positiveIndicator (v k).2)) = 0
  have ht := finite_difference_sum (fun k => positiveIndicator (v k).2) n
  simpa only [hclosed, sub_self] using ht

theorem closed_walk_split_charge (v : ℕ → LatticeVertex) (n : ℕ)
    (hclosed : v n = v 0) :
    (∑ k ∈ Finset.range n, positiveAxisCharge (v k) (v (k + 1))) +
      (∑ k ∈ Finset.range n, nonpositiveAxisCharge (v k) (v (k + 1))) = 0 := by
  rw [← Finset.sum_add_distrib]
  simpa only [split_axisCharge] using closed_walk_axisCharge v n hclosed

theorem exists_nonzero_term {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (h : (∑ i ∈ s, f i) ≠ 0) : ∃ i ∈ s, f i ≠ 0 := by
  classical
  by_contra hnone
  apply h
  apply Finset.sum_eq_zero
  intro i hi
  by_contra hne
  exact hnone ⟨i, hi, hne⟩

theorem positiveAxisCharge_ne_zero (u v : LatticeVertex)
    (h : positiveAxisCharge u v ≠ 0) : 0 < u.1 ∧ axisCharge u v ≠ 0 := by
  by_cases hx : 0 < u.1
  · exact ⟨hx, by simpa [positiveAxisCharge, hx] using h⟩
  · simp [positiveAxisCharge, hx] at h

theorem nonpositiveAxisCharge_ne_zero (u v : LatticeVertex)
    (h : nonpositiveAxisCharge u v ≠ 0) : u.1 ≤ 0 ∧ axisCharge u v ≠ 0 := by
  by_cases hx : 0 < u.1
  · simp [nonpositiveAxisCharge, hx] at h
  · exact ⟨by omega, by simpa [nonpositiveAxisCharge, hx] using h⟩

theorem closed_walk_has_charges_on_both_sides (v : ℕ → LatticeVertex) (n : ℕ)
    (hclosed : v n = v 0)
    (hpositive : (∑ k ∈ Finset.range n,
      positiveAxisCharge (v k) (v (k + 1))) ≠ 0) :
    (∃ k ∈ Finset.range n, 0 < (v k).1 ∧ axisCharge (v k) (v (k + 1)) ≠ 0) ∧
      (∃ k ∈ Finset.range n, (v k).1 ≤ 0 ∧ axisCharge (v k) (v (k + 1)) ≠ 0) := by
  have hbalance := closed_walk_split_charge v n hclosed
  have hnonpositive : (∑ k ∈ Finset.range n,
      nonpositiveAxisCharge (v k) (v (k + 1))) ≠ 0 := by
    intro hz
    rw [hz, add_zero] at hbalance
    exact hpositive hbalance
  obtain ⟨i, hi, hicharge⟩ := exists_nonzero_term _ _ hpositive
  obtain ⟨j, hj, hjcharge⟩ := exists_nonzero_term _ _ hnonpositive
  exact ⟨⟨i, hi, positiveAxisCharge_ne_zero _ _ hicharge⟩,
    ⟨j, hj, nonpositiveAxisCharge_ne_zero _ _ hjcharge⟩⟩

theorem nonzero_axisCharge_crosses (u v : LatticeVertex)
    (hu : u.2 ≠ 0) (hv : v.2 ≠ 0) (h : axisCharge u v ≠ 0) :
    (u.2 < 0 ∧ 0 < v.2) ∨ (v.2 < 0 ∧ 0 < u.2) := by
  by_cases hyu : 0 < u.2 <;> by_cases hyv : 0 < v.2
  · simp [axisCharge, positiveIndicator, hyu, hyv] at h
  · exact Or.inr ⟨by omega, hyu⟩
  · exact Or.inl ⟨by omega, hyv⟩
  · simp [axisCharge, positiveIndicator, hyu, hyv] at h

def rectanglePositiveCharge (left right bottom top : ℤ) : ℤ :=
  positiveAxisCharge (left, bottom) (right, bottom) +
    positiveAxisCharge (right, bottom) (right, top) +
    positiveAxisCharge (right, top) (left, top) +
    positiveAxisCharge (left, top) (left, bottom)

theorem rectanglePositiveCharge_eq (left right bottom top : ℤ) :
    rectanglePositiveCharge left right bottom top =
      (positiveIndicator right - positiveIndicator left) *
        (positiveIndicator top - positiveIndicator bottom) := by
  by_cases hl : 0 < left <;> by_cases hr : 0 < right <;>
    simp [rectanglePositiveCharge, positiveAxisCharge, axisCharge,
      positiveIndicator, hl, hr]

theorem centered_jump (a : ℤ) :
    positiveIndicator (2 * a + 1) - positiveIndicator (2 * a - 1) =
      if a = 0 then 1 else 0 := by
  by_cases ha : a = 0
  · subst a
    norm_num [positiveIndicator]
  · by_cases hp : 0 < a
    · have h₁ : 0 < 2 * a + 1 := by omega
      have h₂ : 0 < 2 * a - 1 := by omega
      simp only [positiveIndicator, ite_eq_left h₁, ite_eq_left h₂,
        ite_eq_right ha, sub_self]
    · have h₁ : ¬0 < 2 * a + 1 := by omega
      have h₂ : ¬0 < 2 * a - 1 := by omega
      simp only [positiveIndicator, ite_eq_right h₁, ite_eq_right h₂,
        ite_eq_right ha, sub_self]

/-- The integer crossing count of the doubled unit block is one exactly at the root. -/
theorem centered_block_charge (a : LatticeVertex) :
    rectanglePositiveCharge (2 * a.1 - 1) (2 * a.1 + 1)
      (2 * a.2 - 1) (2 * a.2 + 1) = if a = (0, 0) then 1 else 0 := by
  rw [rectanglePositiveCharge_eq, centered_jump, centered_jump]
  by_cases hx : a.1 = 0 <;> by_cases hy : a.2 = 0
  · have ha : a = (0, 0) := Prod.ext hx hy
    simp [ha]
  · have ha : a ≠ (0, 0) := by intro h; exact hy (congrArg Prod.snd h)
    simp [hx, hy, ha]
  · have ha : a ≠ (0, 0) := by intro h; exact hx (congrArg Prod.fst h)
    simp [hx, hy, ha]
  · have ha : a ≠ (0, 0) := by intro h; exact hx (congrArg Prod.fst h)
    simp [hx, hy, ha]

end FreshGaussian
end AxleModule02
-- END ORIGINAL MODULE FreshGaussian.BoundaryCharge

-- BEGIN ORIGINAL MODULE FreshGaussian.BoundaryCycles
section AxleModule03

/-!
# Finite balanced directed edges and closed trails

The edges are indexed by a finite type, allowing parallel directed edges.
Balance pairs every incoming edge with an outgoing edge at its target.  The
resulting permutation orbits partition all edges into closed trails with no
repeated edge.  An additive charge with nonzero total is nonzero on one trail.
-/

namespace FreshGaussian

section FiniteEdges

variable {E V : Type*} [Fintype E]

/-- Equality of the incoming and outgoing edge counts at every vertex. -/
def EdgeBalanced (src dst : E → V) : Prop := by
  classical
  exact ∀ v : V, Fintype.card {e // dst e = v} = Fintype.card {e // src e = v}

/-- Pair incoming edges bijectively with outgoing edges at the same vertex. -/
noncomputable def balancedSuccessor (src dst : E → V) (h : EdgeBalanced src dst) :
    Equiv.Perm E := by
  classical
  exact Equiv.ofFiberEquiv (fun v => Fintype.equivOfCardEq (h v))

theorem balancedSuccessor_compatible (src dst : E → V) (h : EdgeBalanced src dst)
    (e : E) : src (balancedSuccessor src dst h e) = dst e := by
  classical
  exact Equiv.ofFiberEquiv_map (fun v => Fintype.equivOfCardEq (h v)) e

/-- The complete finite orbit of an edge under a successor permutation. -/
noncomputable def edgeOrbit (p : Equiv.Perm E) (e : E) : Finset E := by
  classical
  exact Finset.univ.filter (p.SameCycle e)

@[simp] theorem mem_edgeOrbit (p : Equiv.Perm E) (a e : E) :
    e ∈ edgeOrbit p a ↔ p.SameCycle a e := by
  classical
  simp [edgeOrbit]

theorem edgeOrbit_nonempty (p : Equiv.Perm E) (e : E) : (edgeOrbit p e).Nonempty :=
  ⟨e, (mem_edgeOrbit p e e).mpr (Equiv.Perm.SameCycle.refl p e)⟩

theorem edgeOrbit_eq_of_sameCycle {p : Equiv.Perm E} {a b : E}
    (h : p.SameCycle a b) : edgeOrbit p a = edgeOrbit p b := by
  classical
  ext e
  simp only [mem_edgeOrbit]
  exact ⟨fun he => h.symm.trans he, fun he => h.trans he⟩

/-- Each orbit is a single cycle, including a singleton orbit for a loop. -/
theorem edgeOrbit_isCycleOn (p : Equiv.Perm E) (a : E) :
    p.IsCycleOn (edgeOrbit p a : Set E) := by
  classical
  refine ⟨⟨?_, p.injective.injOn, ?_⟩, ?_⟩
  · intro e he
    exact (mem_edgeOrbit p a (p e)).mpr
      (Equiv.Perm.sameCycle_apply_right.mpr ((mem_edgeOrbit p a e).mp he))
  · intro e he
    refine ⟨p.symm e, ?_, p.apply_symm_apply e⟩
    exact (mem_edgeOrbit p a (p.symm e)).mpr
      (Equiv.Perm.sameCycle_symm_apply_right.mpr ((mem_edgeOrbit p a e).mp he))
  · intro e he f hf
    exact ((mem_edgeOrbit p a e).mp he).symm.trans ((mem_edgeOrbit p a f).mp hf)

/-- The finite collection of distinct successor orbits. -/
noncomputable def edgeCyclePartition (p : Equiv.Perm E) : Finset (Finset E) := by
  classical
  exact Finset.univ.image (edgeOrbit p)

theorem edgeCyclePartition_spec {p : Equiv.Perm E} {s : Finset E}
    (hs : s ∈ edgeCyclePartition p) : s.Nonempty ∧ p.IsCycleOn (s : Set E) := by
  classical
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hs
  exact ⟨edgeOrbit_nonempty p e, edgeOrbit_isCycleOn p e⟩

/-- Different successor orbits have disjoint edge sets. -/
theorem edgeCyclePartition_disjoint (p : Equiv.Perm E) :
    Set.PairwiseDisjoint (edgeCyclePartition p : Set (Finset E)) id := by
  classical
  intro s hs t ht hne
  apply Finset.disjoint_left.mpr
  intro e hes het
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ht
  have hab : p.SameCycle a b :=
    ((mem_edgeOrbit p a e).mp hes).trans ((mem_edgeOrbit p b e).mp het).symm
  exact hne (edgeOrbit_eq_of_sameCycle hab)

/-- The orbit cycles cover every edge exactly once. -/
theorem edgeCyclePartition_union (p : Equiv.Perm E) :
    letI : DecidableEq E := Classical.decEq E
    (edgeCyclePartition p).biUnion id = Finset.univ := by
  classical
  apply Finset.eq_univ_iff_forall.mpr
  intro e
  exact Finset.mem_biUnion.mpr ⟨edgeOrbit p e,
    Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩,
    (mem_edgeOrbit p e e).mpr (Equiv.Perm.SameCycle.refl p e)⟩

/-- Additive quantities split as a sum over the edge-disjoint orbit cycles. -/
theorem edgeCyclePartition_sum (p : Equiv.Perm E) (charge : E → ℤ) :
    (∑ s ∈ edgeCyclePartition p, ∑ e ∈ s, charge e) = ∑ e, charge e := by
  classical
  have h := Finset.sum_biUnion (f := charge) (edgeCyclePartition_disjoint p)
  simpa only [id_eq, edgeCyclePartition_union] using h.symm

/-- A nonzero total charge selects an orbit with nonzero charge. -/
theorem exists_nonzero_charge_orbit (p : Equiv.Perm E) (charge : E → ℤ)
    (hcharge : (∑ e, charge e) ≠ 0) :
    ∃ s : Finset E, s.Nonempty ∧ p.IsCycleOn (s : Set E) ∧
      (∑ e ∈ s, charge e) ≠ 0 := by
  classical
  have hs : (∑ s ∈ edgeCyclePartition p, ∑ e ∈ s, charge e) ≠ 0 := by
    rwa [edgeCyclePartition_sum]
  obtain ⟨s, hs, hn⟩ := exists_nonzero_term _ _ hs
  obtain ⟨hne, hcycle⟩ := edgeCyclePartition_spec hs
  exact ⟨s, hne, hcycle, hn⟩

omit [Fintype E] in
/-- Enumerating one permutation cycle counts each of its edges exactly once. -/
theorem cycle_sum_eq (p : Equiv.Perm E) {s : Finset E}
    (hs : p.IsCycleOn (s : Set E)) {a : E} (ha : a ∈ s) (charge : E → ℤ) :
    (∑ k ∈ Finset.range s.card, charge ((p ^ k) a)) = ∑ e ∈ s, charge e := by
  classical
  apply Finset.sum_bij (fun k _ => (p ^ k) a)
  · intro k _
    have hmem : ∀ j : ℕ, (p ^ j) a ∈ s := by
      intro j
      induction j with
      | zero => simpa using ha
      | succ j ih =>
        simpa [pow_succ', Equiv.Perm.mul_apply] using hs.1.mapsTo ih
    exact hmem k
  · intro i hi j hj hij
    exact hs.injOn_pow_apply ha (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  · intro e he
    obtain ⟨k, hk, hke⟩ := hs.exists_pow_eq ha he
    exact ⟨k, Finset.mem_range.mpr hk, hke⟩
  · intro k _
    rfl

/-- A positive finite directed closed trail with distinct indexed edges. -/
structure DirectedClosedTrail (src dst : E → V) where
  length : ℕ
  length_pos : 0 < length
  edge : ℕ → E
  closed : edge length = edge 0
  consecutive : ∀ k < length, src (edge (k + 1)) = dst (edge k)
  distinct : Set.InjOn edge (Set.Iio length)

/-- Sum of an edge charge around a finite directed closed trail. -/
def DirectedClosedTrail.charge {src dst : E → V} (t : DirectedClosedTrail src dst)
    (c : E → ℤ) : ℤ := ∑ k ∈ Finset.range t.length, c (t.edge k)

/-- The vertex sequence determined by the sources of a closed trail's edges. -/
def DirectedClosedTrail.vertex {src dst : E → V} (t : DirectedClosedTrail src dst)
    (k : ℕ) : V := src (t.edge k)

omit [Fintype E] in
/-- The associated vertex sequence is closed. -/
theorem DirectedClosedTrail.vertex_closed {src dst : E → V}
    (t : DirectedClosedTrail src dst) : t.vertex t.length = t.vertex 0 := by
  exact congrArg src t.closed

omit [Fintype E] in
/-- Summing edge endpoint charges agrees with summing along the vertex sequence. -/
theorem DirectedClosedTrail.charge_eq_vertex_sum {src dst : E → V}
    (t : DirectedClosedTrail src dst) (q : V → V → ℤ) :
    t.charge (fun e => q (src e) (dst e)) =
      ∑ k ∈ Finset.range t.length, q (t.vertex k) (t.vertex (k + 1)) := by
  unfold DirectedClosedTrail.charge DirectedClosedTrail.vertex
  apply Finset.sum_congr rfl
  intro k hk
  rw [t.consecutive k (Finset.mem_range.mp hk)]

/--
Balance and nonzero total charge produce an actual closed trail, rather than
assuming the existence of a cycle or of a cycle partition.
-/
theorem exists_nonzero_charge_closedTrail (src dst : E → V) (hb : EdgeBalanced src dst)
    (charge : E → ℤ) (hcharge : (∑ e, charge e) ≠ 0) :
    ∃ t : DirectedClosedTrail src dst, t.charge charge ≠ 0 := by
  classical
  let p := balancedSuccessor src dst hb
  obtain ⟨s, hne, hs, hsum⟩ := exists_nonzero_charge_orbit p charge hcharge
  obtain ⟨a, ha⟩ := hne
  let t : DirectedClosedTrail src dst := {
    length := s.card
    length_pos := Finset.card_pos.mpr ⟨a, ha⟩
    edge := fun k => (p ^ k) a
    closed := by simpa using hs.pow_card_apply ha
    consecutive := by
      intro k _
      simpa [pow_succ', Equiv.Perm.mul_apply] using
        balancedSuccessor_compatible src dst hb ((p ^ k) a)
    distinct := hs.injOn_pow_apply ha }
  refine ⟨t, ?_⟩
  change (∑ k ∈ Finset.range s.card, charge ((p ^ k) a)) ≠ 0
  rwa [cycle_sum_eq p hs ha]


/-- Application to the paper's positive-axis crossing count. -/
theorem balanced_lattice_crossing_trail (src dst : E → LatticeVertex)
    (hb : EdgeBalanced src dst)
    (hcharge : (∑ e, positiveAxisCharge (src e) (dst e)) ≠ 0) :
    ∃ t : DirectedClosedTrail src dst,
      (∃ k ∈ Finset.range t.length, 0 < (t.vertex k).1 ∧
        axisCharge (t.vertex k) (t.vertex (k + 1)) ≠ 0) ∧
      (∃ k ∈ Finset.range t.length, (t.vertex k).1 ≤ 0 ∧
        axisCharge (t.vertex k) (t.vertex (k + 1)) ≠ 0) := by
  obtain ⟨t, ht⟩ := exists_nonzero_charge_closedTrail src dst hb
    (fun e => positiveAxisCharge (src e) (dst e)) hcharge
  have hsum : (∑ k ∈ Finset.range t.length,
      positiveAxisCharge (t.vertex k) (t.vertex (k + 1))) ≠ 0 := by
    rwa [← t.charge_eq_vertex_sum positiveAxisCharge]
  exact ⟨t, closed_walk_has_charges_on_both_sides t.vertex t.length t.vertex_closed hsum⟩

end FiniteEdges

end FreshGaussian
end AxleModule03
-- END ORIGINAL MODULE FreshGaussian.BoundaryCycles

-- BEGIN ORIGINAL MODULE FreshGaussian.BlockGeometry
section AxleModule04

/-!
# Centered Gaussian blocks

The actual half-open blocks of the paper, their partition and cardinality,
and the passage from block connectivity to the squarefree distance graph.
-/

namespace FreshGaussian

/-- The lower coordinate of the centered half-open block. -/
def blockLower (H : ℕ) (a : ℤ) : ℤ := (H : ℤ) * a - (H / 2 : ℕ)

/-- Integer coordinates in one side of a centered block. -/
def blockInterval (H : ℕ) (a : ℤ) : Finset ℤ :=
  Finset.Ico (blockLower H a) (blockLower H a + H)

/-- The standard identification of the integer plane with Gaussian integers. -/
def latticeGaussian : LatticeVertex ↪ GaussianInt where
  toFun a := ⟨a.1, a.2⟩
  inj' := by intro a b h; exact Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h)

/-- The centered half-open square of side `H`, intersected with the Gaussian lattice. -/
def blockSites (H : ℕ) (a : LatticeVertex) : Finset GaussianInt :=
  ((blockInterval H a.1).product (blockInterval H a.2)).map latticeGaussian

@[simp] theorem mem_blockSites (H : ℕ) (a : LatticeVertex) (z : GaussianInt) :
    z ∈ blockSites H a ↔
      blockLower H a.1 ≤ z.re ∧ z.re < blockLower H a.1 + H ∧
      blockLower H a.2 ≤ z.im ∧ z.im < blockLower H a.2 + H := by
  constructor
  · intro hz
    obtain ⟨⟨x,y⟩, hxy, h⟩ := Finset.mem_map.mp hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    have hx' := Finset.mem_Ico.mp hx
    have hy' := Finset.mem_Ico.mp hy
    cases h
    exact ⟨hx'.1, hx'.2, hy'.1, hy'.2⟩
  · intro h
    apply Finset.mem_map.mpr
    exact ⟨(z.re,z.im), Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨h.1,h.2.1⟩, Finset.mem_Ico.mpr ⟨h.2.2.1,h.2.2.2⟩⟩, rfl⟩

@[simp] theorem blockInterval_card (H : ℕ) (a : ℤ) : (blockInterval H a).card = H := by
  simp [blockInterval, Int.card_Ico]

@[simp] theorem blockSites_card (H : ℕ) (a : LatticeVertex) :
    (blockSites H a).card = H ^ 2 := by
  simp [blockSites, Finset.card_product, pow_two]

/-- The unique block coordinate containing the integer `x`. -/
def blockIndexCoord (H : ℕ) (x : ℤ) : ℤ := (x + (H / 2 : ℕ)) / (H : ℤ)

/-- The block containing a Gaussian integer. -/
def blockIndex (H : ℕ) (z : GaussianInt) : LatticeVertex :=
  (blockIndexCoord H z.re, blockIndexCoord H z.im)

theorem blockIndexCoord_spec (H : ℕ) (hH : 0 < H) (x : ℤ) :
    blockLower H (blockIndexCoord H x) ≤ x ∧
      x < blockLower H (blockIndexCoord H x) + H := by
  have hp : (0 : ℤ) < H := by exact_mod_cast hH
  have hlo := Int.emod_nonneg (x + (H / 2 : ℕ)) hp.ne'
  have hhi := Int.emod_lt_of_pos (x + (H / 2 : ℕ)) hp
  have heq := Int.emod_add_ediv_mul (x + (H / 2 : ℕ)) (H : ℤ)
  dsimp [blockLower, blockIndexCoord]
  norm_num only [Int.natCast_ediv] at hlo hhi heq
  constructor <;> nlinarith

theorem mem_blockSites_blockIndex (H : ℕ) (hH : 0 < H) (z : GaussianInt) :
    z ∈ blockSites H (blockIndex H z) := by
  obtain ⟨hx₁,hx₂⟩ := blockIndexCoord_spec H hH z.re
  obtain ⟨hy₁,hy₂⟩ := blockIndexCoord_spec H hH z.im
  exact (mem_blockSites H _ z).mpr ⟨hx₁,hx₂,hy₁,hy₂⟩

theorem blockIndexCoord_eq_of_mem (H : ℕ) (hH : 0 < H) (a x : ℤ)
    (hx : blockLower H a ≤ x ∧ x < blockLower H a + H) :
    blockIndexCoord H x = a := by
  have hp : (0 : ℤ) < H := by exact_mod_cast hH
  obtain ⟨hl,hu⟩ := blockIndexCoord_spec H hH x
  dsimp [blockLower] at hx hl hu
  have hmul : (H : ℤ) * blockIndexCoord H x = (H : ℤ) * a := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hstep : blockIndexCoord H x + 1 ≤ a := by nlinarith
      nlinarith
    · have hstep : a + 1 ≤ blockIndexCoord H x := by nlinarith
      nlinarith
  exact (mul_left_cancel₀ hp.ne' hmul)

theorem blockIndex_eq_of_mem (H : ℕ) (hH : 0 < H) {a : LatticeVertex}
    {z : GaussianInt} (hz : z ∈ blockSites H a) : blockIndex H z = a := by
  obtain ⟨hx₁,hx₂,hy₁,hy₂⟩ := (mem_blockSites H a z).mp hz
  exact Prod.ext (blockIndexCoord_eq_of_mem H hH a.1 z.re ⟨hx₁,hx₂⟩)
    (blockIndexCoord_eq_of_mem H hH a.2 z.im ⟨hy₁,hy₂⟩)

theorem blockSites_disjoint (H : ℕ) (hH : 0 < H) {a b : LatticeVertex} (hab : a ≠ b) :
    Disjoint (blockSites H a) (blockSites H b) := by
  apply Finset.disjoint_left.mpr
  intro z hza hzb
  exact hab ((blockIndex_eq_of_mem H hH hza).symm.trans (blockIndex_eq_of_mem H hH hzb))

/-- The half-open blocks partition every Gaussian lattice site exactly once. -/
theorem existsUnique_block (H : ℕ) (hH : 0 < H) (z : GaussianInt) :
    ∃! a : LatticeVertex, z ∈ blockSites H a := by
  refine ⟨blockIndex H z, mem_blockSites_blockIndex H hH z, ?_⟩
  intro a ha
  exact (blockIndex_eq_of_mem H hH ha).symm

theorem zero_mem_root_block (H : ℕ) (hH : 0 < H) :
    (0 : GaussianInt) ∈ blockSites H (0,0) := by
  rw [mem_blockSites]
  simp only [blockLower, mul_zero, Zsqrtd.re_zero, Zsqrtd.im_zero, zero_sub]
  change -(H / 2 : ℕ) ≤ (0 : ℤ) ∧ (0 : ℤ) < -(H / 2 : ℕ) + H ∧
    -(H / 2 : ℕ) ≤ (0 : ℤ) ∧ (0 : ℤ) < -(H / 2 : ℕ) + H
  have hhalf : H / 2 < H := Nat.div_lt_self hH (by omega)
  omega

theorem one_mem_root_block (H : ℕ) (hH : 4 ≤ H) :
    (1 : GaussianInt) ∈ blockSites H (0,0) := by
  rw [mem_blockSites]
  simp only [blockLower, mul_zero, Zsqrtd.re_one, Zsqrtd.im_one, zero_sub]
  change -(H / 2 : ℕ) ≤ (1 : ℤ) ∧ (1 : ℤ) < -(H / 2 : ℕ) + H ∧
    -(H / 2 : ℕ) ≤ (0 : ℤ) ∧ (0 : ℤ) < -(H / 2 : ℕ) + H
  have hh : H / 2 + 2 ≤ H := by omega
  omega

/-- A block is good precisely when it contains one of the squarefree sites. -/
def GoodBlock (H : ℕ) (a : LatticeVertex) : Prop :=
  ∃ z : GaussianInt, z ∈ blockSites H a ∧ IsSquarefreeSite z

theorem root_block_good (H : ℕ) (hH : 4 ≤ H) : GoodBlock H (0,0) :=
  ⟨1, one_mem_root_block H hH, isSquarefreeSite_one⟩

/-- Edge adjacency of indices in the integer square grid. -/
def BlockAdjacent (a b : LatticeVertex) : Prop :=
  (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨
  (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))

theorem BlockAdjacent.symm {a b : LatticeVertex} (h : BlockAdjacent a b) :
    BlockAdjacent b a := by rcases h with ⟨hx,hy⟩ | ⟨hy,hx⟩ <;> simp_all [BlockAdjacent, or_comm]

theorem BlockAdjacent.ne {a b : LatticeVertex} (h : BlockAdjacent a b) : a ≠ b := by
  intro heq
  subst b
  rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega

/-- The graph of good blocks used in the finite-boundary argument. -/
def goodBlockGraph (H : ℕ) : SimpleGraph LatticeVertex where
  Adj a b := GoodBlock H a ∧ GoodBlock H b ∧ BlockAdjacent a b
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

def goodBlockComponent (H : ℕ) : Set LatticeVertex :=
  {a | (goodBlockGraph H).Reachable (0,0) a}

@[simp] theorem root_mem_goodBlockComponent (H : ℕ) : (0,0) ∈ goodBlockComponent H :=
  SimpleGraph.Reachable.refl _

theorem good_of_mem_goodBlockComponent (H : ℕ) (hH : 4 ≤ H) {a : LatticeVertex}
    (ha : a ∈ goodBlockComponent H) : GoodBlock H a := by
  have hr := (SimpleGraph.reachable_iff_reflTransGen (G := goodBlockGraph H) (0,0) a).mp ha
  induction hr with
  | refl => exact root_block_good H hH
  | tail _ hstep _ => exact hstep.2.1

/-- The union of finitely many distinct blocks has its exact expected size. -/
theorem blockSites_biUnion_card (H : ℕ) (hH : 0 < H) (F : Finset LatticeVertex) :
    (F.biUnion (blockSites H)).card = F.card * H ^ 2 := by
  rw [Finset.card_biUnion]
  · simp
  · intro a _ b _ hab
    exact blockSites_disjoint H hH hab

/-- For even side length this is exactly the symmetric half-open interval in the paper. -/
theorem blockLower_add_length (H : ℕ) (hH : Even H) (a : ℤ) :
    blockLower H a + H = (H : ℤ) * a + (H / 2 : ℕ) := by
  obtain ⟨k,hk⟩ := hH
  have hh : H / 2 + H / 2 = H := by omega
  dsimp [blockLower]
  omega

private theorem coordinate_dist_same (H : ℕ) {a x y : ℤ}
    (hx : blockLower H a ≤ x ∧ x < blockLower H a + H)
    (hy : blockLower H a ≤ y ∧ y < blockLower H a + H) :
    |x-y| ≤ (H : ℤ) := by rw [abs_le]; omega

private theorem coordinate_dist_adjacent (H : ℕ) {a b x y : ℤ}
    (hab : a + 1 = b ∨ b + 1 = a)
    (hx : blockLower H a ≤ x ∧ x < blockLower H a + H)
    (hy : blockLower H b ≤ y ∧ y < blockLower H b + H) :
    |x-y| ≤ 2 * (H : ℤ) := by
  dsimp [blockLower] at hx hy
  rcases hab with hab | hab
  · subst b; rw [abs_le]; constructor <;> nlinarith
  · subst a; rw [abs_le]; constructor <;> nlinarith

private theorem gaussian_norm_le_coordinate_sum (z w : GaussianInt) :
    ‖(z : ℂ) - (w : ℂ)‖ ≤ (|z.re-w.re| : ℤ) + (|z.im-w.im| : ℤ) := by
  simpa only [Complex.sub_re, Complex.sub_im, ← GaussianInt.intCast_re,
    ← GaussianInt.intCast_im, ← Int.cast_sub, Int.cast_abs] using
    Complex.norm_le_abs_re_add_abs_im ((z : ℂ) - (w : ℂ))

/-- Any two sites in one block are within the eventual distance bound. -/
theorem norm_sub_le_three_mul_of_same_block (H : ℕ) {a : LatticeVertex}
    {z w : GaussianInt} (hz : z ∈ blockSites H a) (hw : w ∈ blockSites H a) :
    ‖(z : ℂ) - (w : ℂ)‖ ≤ (3 * H : ℕ) := by
  obtain ⟨hx₁,hx₂,hy₁,hy₂⟩ := (mem_blockSites H a z).mp hz
  obtain ⟨hx₃,hx₄,hy₃,hy₄⟩ := (mem_blockSites H a w).mp hw
  have hx := coordinate_dist_same H ⟨hx₁,hx₂⟩ ⟨hx₃,hx₄⟩
  have hy := coordinate_dist_same H ⟨hy₁,hy₂⟩ ⟨hy₃,hy₄⟩
  have hs : |z.re-w.re| + |z.im-w.im| ≤ (3 * H : ℕ) := by omega
  exact (gaussian_norm_le_coordinate_sum z w).trans (by exact_mod_cast hs)

/-- Sites in edge-adjacent blocks are at Euclidean distance at most `3H`. -/
theorem norm_sub_le_three_mul_of_adjacent_blocks (H : ℕ) {a b : LatticeVertex}
    (hab : BlockAdjacent a b) {z w : GaussianInt}
    (hz : z ∈ blockSites H a) (hw : w ∈ blockSites H b) :
    ‖(z : ℂ) - (w : ℂ)‖ ≤ (3 * H : ℕ) := by
  obtain ⟨hx₁,hx₂,hy₁,hy₂⟩ := (mem_blockSites H a z).mp hz
  obtain ⟨hx₃,hx₄,hy₃,hy₄⟩ := (mem_blockSites H b w).mp hw
  have hs : |z.re-w.re| + |z.im-w.im| ≤ (3 * H : ℕ) := by
    rcases hab with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · rw [← hx] at hx₃ hx₄
      have hb₁ := coordinate_dist_same H ⟨hx₁,hx₂⟩ ⟨hx₃,hx₄⟩
      have hb₂ := coordinate_dist_adjacent H hy ⟨hy₁,hy₂⟩ ⟨hy₃,hy₄⟩
      omega
    · rw [← hy] at hy₃ hy₄
      have hb₁ := coordinate_dist_adjacent H hx ⟨hx₁,hx₂⟩ ⟨hx₃,hx₄⟩
      have hb₂ := coordinate_dist_same H ⟨hy₁,hy₂⟩ ⟨hy₃,hy₄⟩
      omega
  exact (gaussian_norm_le_coordinate_sum z w).trans (by exact_mod_cast hs)

/-- A chosen squarefree site in each good block. -/
noncomputable def goodBlockRepresentative (H : ℕ) (a : LatticeVertex) : Site := by
  classical
  exact if h : GoodBlock H a then
    ⟨Classical.choose h, (Classical.choose_spec h).2⟩ else root

theorem goodBlockRepresentative_mem (H : ℕ) (a : LatticeVertex) (ha : GoodBlock H a) :
    (goodBlockRepresentative H a : GaussianInt) ∈ blockSites H a := by
  classical
  simp only [goodBlockRepresentative, dite_eq_left ha]
  exact (Classical.choose_spec ha).1

/-- The representative map carries every good-block edge to a squarefree graph edge. -/
noncomputable def goodBlockGraphHom (H : ℕ) (hH : 0 < H) :
    goodBlockGraph H →g distanceGraph (3*H) where
  toFun := goodBlockRepresentative H
  map_rel' := by
    intro a b h
    have hma := goodBlockRepresentative_mem H a h.1
    have hmb := goodBlockRepresentative_mem H b h.2.1
    refine ⟨?_, norm_sub_le_three_mul_of_adjacent_blocks H h.2.2 hma hmb⟩
    intro heq
    have hv := congrArg (fun z : Site => (z : GaussianInt)) heq
    rw [hv] at hma
    exact h.2.2.ne ((blockIndex_eq_of_mem H hH hma).symm.trans
      (blockIndex_eq_of_mem H hH hmb))

theorem root_reachable_goodBlockRepresentative (H : ℕ) (hH : 4 ≤ H)
    {a : LatticeVertex} (ha : a ∈ goodBlockComponent H) :
    (distanceGraph (3*H)).Reachable root (goodBlockRepresentative H a) := by
  have hpos : 0 < H := by omega
  have hroot : (distanceGraph (3*H)).Reachable root (goodBlockRepresentative H (0,0)) := by
    by_cases heq : root = goodBlockRepresentative H (0,0)
    · rw [← heq]
    · apply SimpleGraph.Adj.reachable
      exact ⟨heq, norm_sub_le_three_mul_of_same_block H (one_mem_root_block H hH)
        (goodBlockRepresentative_mem H (0,0) (root_block_good H hH))⟩
  exact hroot.trans (ha.map (goodBlockGraphHom H hpos))

/-- The paper's block lifting lemma, for the actual Gaussian squarefree graph. -/
theorem percolates_of_infinite_goodBlockComponent (H : ℕ) (hH : 4 ≤ H)
    (hinf : (goodBlockComponent H).Infinite) : Percolates (3*H) := by
  intro hfinite
  apply hinf
  apply (hfinite.image (fun z : Site => blockIndex H (z : GaussianInt))).subset
  intro a ha
  refine ⟨goodBlockRepresentative H a, root_reachable_goodBlockRepresentative H hH ha, ?_⟩
  exact blockIndex_eq_of_mem H (by omega)
    (goodBlockRepresentative_mem H a (good_of_mem_goodBlockComponent H hH ha))

/-- The exact lower endpoint in real coordinates when `H` is even. -/
theorem blockLower_cast_eq (H : ℕ) (hH : Even H) (a : ℤ) :
    (blockLower H a : ℝ) = (H : ℝ) * a - (H : ℝ)/2 := by
  have hhalf : H / 2 + H / 2 = H := by obtain ⟨k,hk⟩ := hH; omega
  have hhalf' : ((H/2 : ℕ) : ℝ) + ((H/2 : ℕ) : ℝ) = (H : ℝ) := by exact_mod_cast hhalf
  simp only [blockLower, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  linarith

/-- Coordinate bounds in the paper's centered real square. -/
theorem mem_blockSites_centered_bounds (H : ℕ) (hH : Even H) (a : LatticeVertex)
    {z : GaussianInt} (hz : z ∈ blockSites H a) :
    (H : ℝ)*a.1 - H/2 ≤ (z.re : ℝ) ∧ (z.re : ℝ) < (H : ℝ)*a.1 + H/2 ∧
    (H : ℝ)*a.2 - H/2 ≤ (z.im : ℝ) ∧ (z.im : ℝ) < (H : ℝ)*a.2 + H/2 := by
  obtain ⟨hx₁,hx₂,hy₁,hy₂⟩ := (mem_blockSites H a z).mp hz
  have hl₁ := blockLower_cast_eq H hH a.1
  have hl₂ := blockLower_cast_eq H hH a.2
  have hx₁' : (blockLower H a.1 : ℝ) ≤ (z.re : ℝ) := by exact_mod_cast hx₁
  have hx₂' : (z.re : ℝ) < (blockLower H a.1 : ℝ) + H := by exact_mod_cast hx₂
  have hy₁' : (blockLower H a.2 : ℝ) ≤ (z.im : ℝ) := by exact_mod_cast hy₁
  have hy₂' : (z.im : ℝ) < (blockLower H a.2 : ℝ) + H := by exact_mod_cast hy₂
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end FreshGaussian
end AxleModule04
-- END ORIGINAL MODULE FreshGaussian.BlockGeometry

-- BEGIN ORIGINAL MODULE FreshGaussian.BlockBoundary
section AxleModule05

/-!
# Cancellation of the boundary of finitely many centered squares

Edges carry their left block and side, so cancellation and the right-hand
block are explicit. Coordinates are doubled block coordinates; physical
coordinates are obtained by multiplying by `H/2`.
-/

namespace FreshGaussian

abbrev BlockSide := Fin 4
abbrev BlockEdge := LatticeVertex × BlockSide

def blockSideSrc (a : LatticeVertex) (s : BlockSide) : LatticeVertex :=
  match s.val with
  | 0 => (2*a.1-1, 2*a.2-1)
  | 1 => (2*a.1+1, 2*a.2-1)
  | 2 => (2*a.1+1, 2*a.2+1)
  | _ => (2*a.1-1, 2*a.2+1)

def blockSideDst (a : LatticeVertex) (s : BlockSide) : LatticeVertex :=
  match s.val with
  | 0 => (2*a.1+1, 2*a.2-1)
  | 1 => (2*a.1+1, 2*a.2+1)
  | 2 => (2*a.1-1, 2*a.2+1)
  | _ => (2*a.1-1, 2*a.2-1)

def blockSideRight (a : LatticeVertex) (s : BlockSide) : LatticeVertex :=
  match s.val with
  | 0 => (a.1, a.2-1)
  | 1 => (a.1+1, a.2)
  | 2 => (a.1, a.2+1)
  | _ => (a.1-1, a.2)

def blockSideOpposite (s : BlockSide) : BlockSide := s + 2

def blockEdgeReverse (e : BlockEdge) : BlockEdge :=
  (blockSideRight e.1 e.2, blockSideOpposite e.2)

theorem blockEdgeReverse_reverse (e : BlockEdge) :
    blockEdgeReverse (blockEdgeReverse e) = e := by
  obtain ⟨a,s⟩ := e
  fin_cases s <;> ext <;> norm_num [blockEdgeReverse, blockSideRight, blockSideOpposite]

theorem blockEdgeReverse_ne (e : BlockEdge) : blockEdgeReverse e ≠ e := by
  obtain ⟨a,s⟩ := e
  intro heq
  have hs := congrArg Prod.snd heq
  fin_cases s <;> norm_num [blockEdgeReverse, blockSideOpposite] at hs

theorem blockEdgeReverse_src (e : BlockEdge) :
    blockSideSrc (blockEdgeReverse e).1 (blockEdgeReverse e).2 =
      blockSideDst e.1 e.2 := by
  obtain ⟨a,s⟩ := e
  fin_cases s <;> ext <;> norm_num [blockEdgeReverse, blockSideSrc, blockSideDst,
    blockSideRight, blockSideOpposite] <;> omega

theorem blockEdgeReverse_dst (e : BlockEdge) :
    blockSideDst (blockEdgeReverse e).1 (blockEdgeReverse e).2 =
      blockSideSrc e.1 e.2 := by
  have h := blockEdgeReverse_src (blockEdgeReverse e)
  simpa only [blockEdgeReverse_reverse] using h.symm

theorem blockSideRight_adjacent (a : LatticeVertex) (s : BlockSide) :
    BlockAdjacent a (blockSideRight a s) := by
  fin_cases s <;> simp [BlockAdjacent, blockSideRight]

/-- All four oriented sides of each square. -/
def rawBlockEdges (A : Finset LatticeVertex) : Finset BlockEdge := A.product Finset.univ

/-- The actual edges remaining after opposite sides are canceled. -/
def boundaryBlockEdges (A : Finset LatticeVertex) : Finset BlockEdge :=
  (rawBlockEdges A).filter fun e => blockSideRight e.1 e.2 ∉ A

/-- Precisely the sides which are canceled in pairs. -/
def internalBlockEdges (A : Finset LatticeVertex) : Finset BlockEdge :=
  (rawBlockEdges A).filter fun e => blockSideRight e.1 e.2 ∈ A

@[simp] theorem mem_boundaryBlockEdges (A : Finset LatticeVertex) (e : BlockEdge) :
    e ∈ boundaryBlockEdges A ↔ e.1 ∈ A ∧ blockSideRight e.1 e.2 ∉ A := by
  simp [boundaryBlockEdges, rawBlockEdges]

@[simp] theorem mem_internalBlockEdges (A : Finset LatticeVertex) (e : BlockEdge) :
    e ∈ internalBlockEdges A ↔ e.1 ∈ A ∧ blockSideRight e.1 e.2 ∈ A := by
  simp [internalBlockEdges, rawBlockEdges]

theorem blockEdgeReverse_mem_internal (A : Finset LatticeVertex) {e : BlockEdge}
    (he : e ∈ internalBlockEdges A) : blockEdgeReverse e ∈ internalBlockEdges A := by
  rw [mem_internalBlockEdges] at he ⊢
  refine ⟨he.2, ?_⟩
  have h := congrArg Prod.fst (blockEdgeReverse_reverse e)
  change blockSideRight (blockEdgeReverse e).1 (blockEdgeReverse e).2 = e.1 at h
  rw [h]
  exact he.1

/-- Opposite internal sides cancel for every antisymmetric edge quantity. -/
theorem internalBlockEdges_sum_zero (A : Finset LatticeVertex) (f : BlockEdge → ℤ)
    (hf : ∀ e, f (blockEdgeReverse e) = -f e) :
    (∑ e ∈ internalBlockEdges A, f e) = 0 := by
  apply Finset.sum_involution (fun e _ => blockEdgeReverse e)
  · intro e _; rw [hf]; omega
  · intro e _ _; exact blockEdgeReverse_ne e
  · intro e he; exact blockEdgeReverse_mem_internal A he
  · intro e _; exact blockEdgeReverse_reverse e

/-- Cancellation preserves the total of every antisymmetric quantity. -/
theorem boundaryBlockEdges_sum_eq (A : Finset LatticeVertex) (f : BlockEdge → ℤ)
    (hf : ∀ e, f (blockEdgeReverse e) = -f e) :
    (∑ e ∈ boundaryBlockEdges A, f e) = ∑ e ∈ rawBlockEdges A, f e := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (rawBlockEdges A)
    (fun e => blockSideRight e.1 e.2 ∈ A) f
  have hz := internalBlockEdges_sum_zero A f hf
  change (∑ e ∈ internalBlockEdges A, f e) +
    (∑ e ∈ boundaryBlockEdges A, f e) = _ at hsplit
  rw [hz, zero_add] at hsplit
  exact hsplit

/-- The vertex divergence of an indexed edge. -/
def blockEdgeDivergence (v : LatticeVertex) (e : BlockEdge) : ℤ :=
  (if blockSideDst e.1 e.2 = v then 1 else 0) -
    (if blockSideSrc e.1 e.2 = v then 1 else 0)

theorem blockEdgeDivergence_reverse (v : LatticeVertex) (e : BlockEdge) :
    blockEdgeDivergence v (blockEdgeReverse e) = -blockEdgeDivergence v e := by
  simp only [blockEdgeDivergence, blockEdgeReverse_src, blockEdgeReverse_dst]
  omega

theorem square_divergence_zero (v a : LatticeVertex) :
    (∑ s : BlockSide, blockEdgeDivergence v (a,s)) = 0 := by
  simp only [Fin.sum_univ_succ,
    blockEdgeDivergence, blockSideSrc, blockSideDst, Fin.val_zero, Fin.val_succ]
  ring

theorem boundary_divergence_zero (A : Finset LatticeVertex) (v : LatticeVertex) :
    (∑ e ∈ boundaryBlockEdges A, blockEdgeDivergence v e) = 0 := by
  rw [boundaryBlockEdges_sum_eq A _ (blockEdgeDivergence_reverse v)]
  rw [rawBlockEdges, Finset.product_eq_sprod]
  have hprod := Finset.sum_product A (Finset.univ : Finset BlockSide) (blockEdgeDivergence v)
  rw [hprod]
  simp only [square_divergence_zero, Finset.sum_const_zero]

/-- The finite type of the boundary edges, with their actual endpoint maps. -/
abbrev BoundaryBlockEdge (A : Finset LatticeVertex) := {e // e ∈ boundaryBlockEdges A}

def boundaryBlockSrc (A : Finset LatticeVertex) (e : BoundaryBlockEdge A) : LatticeVertex :=
  blockSideSrc e.1.1 e.1.2

def boundaryBlockDst (A : Finset LatticeVertex) (e : BoundaryBlockEdge A) : LatticeVertex :=
  blockSideDst e.1.1 e.1.2

/-- Actual cancellation leaves equal incoming and outgoing edge counts at every vertex. -/
theorem boundaryBlockEdges_balanced (A : Finset LatticeVertex) :
    EdgeBalanced (boundaryBlockSrc A) (boundaryBlockDst A) := by
  classical
  intro v
  have hs : (∑ e : BoundaryBlockEdge A, blockEdgeDivergence v e.val) = 0 :=
    (Finset.sum_subtype (boundaryBlockEdges A) (by intro e; rfl)
      (blockEdgeDivergence v)).symm.trans (boundary_divergence_zero A v)
  simp only [blockEdgeDivergence] at hs
  rw [Finset.sum_sub_distrib] at hs
  have hc₁ : (Fintype.card {e : BoundaryBlockEdge A // boundaryBlockDst A e = v} : ℤ) =
      ∑ e : BoundaryBlockEdge A, if boundaryBlockDst A e = v then (1:ℤ) else 0 := by
    simp only [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  have hc₂ : (Fintype.card {e : BoundaryBlockEdge A // boundaryBlockSrc A e = v} : ℤ) =
      ∑ e : BoundaryBlockEdge A, if boundaryBlockSrc A e = v then (1:ℤ) else 0 := by
    simp only [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  have hs' : (∑ e : BoundaryBlockEdge A, if boundaryBlockDst A e = v then (1:ℤ) else 0) -
      (∑ e : BoundaryBlockEdge A, if boundaryBlockSrc A e = v then (1:ℤ) else 0) = 0 := by
    convert hs using 1; congr 3
  have hcard : Fintype.card {e : BoundaryBlockEdge A // boundaryBlockDst A e = v} =
      Fintype.card {e : BoundaryBlockEdge A // boundaryBlockSrc A e = v} := by
    exact_mod_cast (show (Fintype.card {e : BoundaryBlockEdge A // boundaryBlockDst A e = v} : ℤ) =
      (Fintype.card {e : BoundaryBlockEdge A // boundaryBlockSrc A e = v} : ℤ) by omega)
  let eqv := Fintype.equivOfCardEq hcard
  exact @Fintype.card_congr _ _
    (@Subtype.fintype (BoundaryBlockEdge A) (fun e => boundaryBlockDst A e = v)
      (fun _ => Classical.propDecidable _) (Finset.Subtype.fintype (boundaryBlockEdges A)))
    (@Subtype.fintype (BoundaryBlockEdge A) (fun e => boundaryBlockSrc A e = v)
      (fun _ => Classical.propDecidable _) (Finset.Subtype.fintype (boundaryBlockEdges A))) eqv

private theorem positiveAxisCharge_reverse_axisParallel (u v : LatticeVertex)
    (h : u.1 = v.1 ∨ u.2 = v.2) :
    positiveAxisCharge v u = -positiveAxisCharge u v := by
  rcases h with h | h
  · unfold positiveAxisCharge
    rw [h]
    split
    · exact axisCharge_reverse u v
    · simp
  · simp [positiveAxisCharge, axisCharge, h]

theorem blockSide_axisParallel (a : LatticeVertex) (s : BlockSide) :
    (blockSideSrc a s).1 = (blockSideDst a s).1 ∨
      (blockSideSrc a s).2 = (blockSideDst a s).2 := by
  fin_cases s <;> simp [blockSideSrc, blockSideDst]

theorem blockEdgePositiveCharge_reverse (e : BlockEdge) :
    positiveAxisCharge (blockSideSrc (blockEdgeReverse e).1 (blockEdgeReverse e).2)
      (blockSideDst (blockEdgeReverse e).1 (blockEdgeReverse e).2) =
    -positiveAxisCharge (blockSideSrc e.1 e.2) (blockSideDst e.1 e.2) := by
  rw [blockEdgeReverse_src, blockEdgeReverse_dst]
  exact positiveAxisCharge_reverse_axisParallel _ _ (blockSide_axisParallel e.1 e.2)

theorem square_positiveCharge (a : LatticeVertex) :
    (∑ s : BlockSide, positiveAxisCharge (blockSideSrc a s) (blockSideDst a s)) =
      if a = (0,0) then 1 else 0 := by
  rw [← centered_block_charge a]
  simp only [Fin.sum_univ_succ, blockSideSrc, blockSideDst,
    Fin.val_zero, Fin.val_succ, rectanglePositiveCharge]
  ring

/-- The finite boundary has charge one exactly when the root block belongs to the finite set. -/
theorem boundaryBlockEdges_positiveCharge (A : Finset LatticeVertex) :
    (∑ e : BoundaryBlockEdge A, positiveAxisCharge (boundaryBlockSrc A e)
      (boundaryBlockDst A e)) = if (0,0) ∈ A then 1 else 0 := by
  classical
  change (∑ e : BoundaryBlockEdge A, positiveAxisCharge
    (blockSideSrc e.val.1 e.val.2) (blockSideDst e.val.1 e.val.2)) = _
  rw [← Finset.sum_subtype (boundaryBlockEdges A) (by intro e; rfl)
    (fun e : BlockEdge => positiveAxisCharge (blockSideSrc e.1 e.2) (blockSideDst e.1 e.2))]
  rw [boundaryBlockEdges_sum_eq A _ blockEdgePositiveCharge_reverse]
  rw [rawBlockEdges, Finset.product_eq_sprod]
  rw [Finset.sum_product A (Finset.univ : Finset BlockSide)
    (fun e : BlockEdge => positiveAxisCharge (blockSideSrc e.1 e.2) (blockSideDst e.1 e.2))]
  simp only [square_positiveCharge]
  simp

/-- Every exterior block next to a finite good component is bad. -/
theorem boundaryBlock_right_bad (H : ℕ) (hH : 4 ≤ H) (A : Finset LatticeVertex)
    (hA : ∀ a, a ∈ A ↔ a ∈ goodBlockComponent H) (e : BoundaryBlockEdge A) :
    ¬ GoodBlock H (blockSideRight e.1.1 e.1.2) := by
  intro hgood
  obtain ⟨ha,hout⟩ := (mem_boundaryBlockEdges A e.1).mp e.2
  have hreach : (goodBlockGraph H).Reachable (0,0) e.1.1 := (hA _).mp ha
  have hstep : (goodBlockGraph H).Adj e.1.1 (blockSideRight e.1.1 e.1.2) :=
    ⟨good_of_mem_goodBlockComponent H hH hreach, hgood, blockSideRight_adjacent _ _⟩
  exact hout ((hA _).mpr (hreach.trans hstep.reachable))

/-- A finite root component yields an actual distinct-edge closed crossing trail. -/
theorem finite_goodBlockComponent_crossing_trail (H : ℕ)
    (hfinite : (goodBlockComponent H).Finite) :
    ∃ A : Finset LatticeVertex, (∀ a, a ∈ A ↔ a ∈ goodBlockComponent H) ∧
      ∃ t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A),
      (∃ k ∈ Finset.range t.length, 0 < (t.vertex k).1 ∧
        axisCharge (t.vertex k) (t.vertex (k+1)) ≠ 0) ∧
      (∃ k ∈ Finset.range t.length, (t.vertex k).1 ≤ 0 ∧
        axisCharge (t.vertex k) (t.vertex (k+1)) ≠ 0) := by
  classical
  let A := hfinite.toFinset
  have hA : ∀ a, a ∈ A ↔ a ∈ goodBlockComponent H := by simp [A]
  refine ⟨A,hA,?_⟩
  apply balanced_lattice_crossing_trail
  · exact boundaryBlockEdges_balanced A
  · rw [boundaryBlockEdges_positiveCharge]
    have hroot : (0,0) ∈ A := (hA _).mpr (root_mem_goodBlockComponent H)
    simp [hroot]

/-- The distinct indexed edges used by a closed boundary trail. -/
def boundaryTrailEdges {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) :
    Finset (BoundaryBlockEdge A) := (Finset.range t.length).image t.edge

/-- The distinct blocks on the right of the selected trail. -/
def boundaryTrailRightBlocks {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) :
    Finset LatticeVertex :=
  (boundaryTrailEdges t).image (fun e => blockSideRight e.val.1 e.val.2)

theorem boundaryTrailEdges_card {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) :
    (boundaryTrailEdges t).card = t.length := by
  rw [boundaryTrailEdges, Finset.card_image_iff.mpr]
  · exact Finset.card_range _
  · intro i hi j hj hij
    exact t.distinct (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij

theorem boundaryTrailRightBlocks_nonempty {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) :
    (boundaryTrailRightBlocks t).Nonempty := by
  apply Finset.Nonempty.image
  exact ⟨t.edge 0, Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr t.length_pos,rfl⟩⟩

/-- A right-hand block has only four sides, and no indexed trail edge repeats. -/
theorem boundaryTrail_length_le_four_card_right {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) :
    t.length ≤ 4 * (boundaryTrailRightBlocks t).card := by
  have hinj : Function.Injective (fun e : BoundaryBlockEdge A => blockEdgeReverse e.val) := by
    intro e f hef
    apply Subtype.ext
    have h := congrArg blockEdgeReverse hef
    simpa only [blockEdgeReverse_reverse] using h
  have hsub : (boundaryTrailEdges t).image (fun e => blockEdgeReverse e.val) ⊆
      (boundaryTrailRightBlocks t).product (Finset.univ : Finset BlockSide) := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_image.mpr ⟨f,hf,rfl⟩,Finset.mem_univ _⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, boundaryTrailEdges_card] at hc
  simpa [Finset.product_eq_sprod, Finset.card_product, Nat.mul_comm] using hc

theorem boundaryTrailRightBlocks_bad (H : ℕ) (hH : 4 ≤ H) (A : Finset LatticeVertex)
    (hA : ∀ a, a ∈ A ↔ a ∈ goodBlockComponent H)
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) :
    ∀ a ∈ boundaryTrailRightBlocks t, ¬ GoodBlock H a := by
  intro a ha
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp ha
  exact boundaryBlock_right_bad H hH A hA e

/-- All sites belonging to the right-hand bad blocks. -/
def boundaryTrailSites (H : ℕ) {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) : Finset GaussianInt :=
  (boundaryTrailRightBlocks t).biUnion (blockSites H)

theorem boundaryTrailSites_card (H : ℕ) (hH : 0 < H) {A : Finset LatticeVertex}
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) :
    (boundaryTrailSites H t).card = (boundaryTrailRightBlocks t).card * H ^ 2 :=
  blockSites_biUnion_card H hH _

theorem boundaryTrailSites_not_squarefree (H : ℕ) (hH : 4 ≤ H) (A : Finset LatticeVertex)
    (hA : ∀ a, a ∈ A ↔ a ∈ goodBlockComponent H)
    (t : DirectedClosedTrail (boundaryBlockSrc A) (boundaryBlockDst A)) :
    ∀ z ∈ boundaryTrailSites H t, z ≠ 0 ∧ ¬ Squarefree z := by
  intro z hz
  obtain ⟨a,ha,hza⟩ := Finset.mem_biUnion.mp hz
  have hbad := boundaryTrailRightBlocks_bad H hH A hA t a ha
  have hz0 : z ≠ 0 := by
    intro heq
    rw [heq] at hza
    have haroot := (blockIndex_eq_of_mem H (by omega) hza).symm.trans
      (blockIndex_eq_of_mem H (by omega) (zero_mem_root_block H (by omega)))
    exact hbad (haroot ▸ root_block_good H hH)
  exact ⟨hz0,fun hs => hbad ⟨z,hza,hz0,hs⟩⟩

end FreshGaussian
end AxleModule05
-- END ORIGINAL MODULE FreshGaussian.BlockBoundary

-- BEGIN ORIGINAL MODULE FreshGaussian.BlockCoordinates
section AxleModule06

/-! Physical coordinates of the doubled square-grid boundary vertices. -/
namespace FreshGaussian

/-- Doubled block coordinates, scaled to the physical grid of side length `H`. -/
noncomputable def physicalBlockVertex (H : ℕ) (v : LatticeVertex) : ℂ :=
  ⟨(H : ℝ) / 2 * v.1, (H : ℝ) / 2 * v.2⟩

end FreshGaussian
end AxleModule06
-- END ORIGINAL MODULE FreshGaussian.BlockCoordinates

-- BEGIN ORIGINAL MODULE FreshGaussian.Curve
section AxleModule07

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
end AxleModule07
-- END ORIGINAL MODULE FreshGaussian.Curve

-- BEGIN ORIGINAL MODULE FreshGaussian.BlockCurve
section AxleModule08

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
end AxleModule08
-- END ORIGINAL MODULE FreshGaussian.BlockCurve

-- BEGIN ORIGINAL MODULE FreshGaussian.BlockWalkBounds
section AxleModule09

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
end AxleModule09
-- END ORIGINAL MODULE FreshGaussian.BlockWalkBounds

-- BEGIN ORIGINAL MODULE FreshGaussian.BlockTubeGeometry
section AxleModule10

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
end AxleModule10
-- END ORIGINAL MODULE FreshGaussian.BlockTubeGeometry

-- BEGIN ORIGINAL MODULE FreshGaussian.BlockCertificate
section AxleModule11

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
end AxleModule11
-- END ORIGINAL MODULE FreshGaussian.BlockCertificate

-- BEGIN ORIGINAL MODULE FreshGaussian.SieveAlgebra
section AxleModule12

/-!
The finite algebra and counting part of the Selberg upper sieve.

The statements below separate finite linear algebra from arithmetic.  The
`finite_gram_identity` is unconditional.  Its `selberg_diagonalization`
corollary takes the common-divisor kernel identity as an explicit hypothesis.
The final lemmas also prove that identity in the finite prime-support model.
No assertion about Gaussian lattice counting is used or made here.
-/

namespace FreshGaussian

open scoped BigOperators

section FiniteAlgebra

variable {ι κ : Type*}

/-- Expanding a square of a finite sum gives the corresponding double sum. -/
theorem finite_sum_sq (D : Finset ι) (a : ι → ℝ) :
    (∑ d ∈ D, a d) ^ 2 = ∑ d ∈ D, ∑ e ∈ D, a d * a e := by
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]

/-- The exact diagonalization of a finite Gram kernel. -/
theorem finite_gram_identity (D : Finset ι) (R : Finset κ)
    (a : ι → ℝ) (c : κ → ℝ) (b : κ → ι → ℝ) :
    (∑ d ∈ D, ∑ e ∈ D,
      a d * a e * (∑ r ∈ R, c r * b r d * b r e)) =
      ∑ r ∈ R, c r * (∑ d ∈ D, a d * b r d) ^ 2 := by
  calc
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ r ∈ R,
        c r * (a d * b r d) * (a e * b r e) := by
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = ∑ d ∈ D, ∑ r ∈ R, ∑ e ∈ D,
        c r * (a d * b r d) * (a e * b r e) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
    _ = ∑ r ∈ R, ∑ d ∈ D, ∑ e ∈ D,
        c r * (a d * b r d) * (a e * b r e) := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [finite_sum_sq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring

/-- A finite left inverse remains a left inverse when applied to a vector.
This is the sum-interchange step in finite divisor inversion. -/
theorem finite_left_inverse_apply [DecidableEq κ]
    (D : Finset ι) (R : Finset κ) (A : κ → ι → ℝ) (B : ι → κ → ℝ)
    (hAB : ∀ r ∈ R, ∀ u ∈ R,
      (∑ d ∈ D, A r d * B d u) = if r = u then 1 else 0)
    (y : κ → ℝ) {r : κ} (hr : r ∈ R) :
    (∑ d ∈ D, A r d * (∑ u ∈ R, B d u * y u)) = y r := by
  calc
    _ = ∑ d ∈ D, ∑ u ∈ R, (A r d * B d u) * y u := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = ∑ u ∈ R, (∑ d ∈ D, A r d * B d u) * y u := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_mul]
    _ = ∑ u ∈ R, (if r = u then 1 else 0) * y u := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [hAB r hr u hu]
    _ = y r := by simp [hr]

/-- Common-divisor kernel diagonalization, with arithmetic input visible.
Here `b r d` is normally `1 / N d` when `r ∣ d`, and zero otherwise. -/
theorem selberg_diagonalization (D : Finset ι) (R : Finset κ)
    (weight : ι → ℝ) (phi : κ → ℝ) (b : κ → ι → ℝ)
    (lcmNorm : ι → ι → ℝ)
    (hkernel : ∀ d ∈ D, ∀ e ∈ D,
      (lcmNorm d e)⁻¹ = ∑ r ∈ R, phi r * b r d * b r e) :
    (∑ d ∈ D, ∑ e ∈ D, weight d * weight e / lcmNorm d e) =
      ∑ r ∈ R, phi r * (∑ d ∈ D, weight d * b r d) ^ 2 := by
  calc
    _ = ∑ d ∈ D, ∑ e ∈ D,
        weight d * weight e * (∑ r ∈ R, phi r * b r d * b r e) := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      rw [div_eq_mul_inv, hkernel d hd e he]
    _ = _ := finite_gram_identity D R weight phi b

/-- Substituting the inverse transform in the diagonalized quadratic form. -/
theorem selberg_diagonalization_of_transform (D : Finset ι) (R : Finset κ)
    (weight : ι → ℝ) (phi : κ → ℝ) (b : κ → ι → ℝ)
    (lcmNorm : ι → ι → ℝ) (y : κ → ℝ)
    (hkernel : ∀ d ∈ D, ∀ e ∈ D,
      (lcmNorm d e)⁻¹ = ∑ r ∈ R, phi r * b r d * b r e)
    (htransform : ∀ r ∈ R, (∑ d ∈ D, weight d * b r d) = y r) :
    (∑ d ∈ D, ∑ e ∈ D, weight d * weight e / lcmNorm d e) =
      ∑ r ∈ R, phi r * y r ^ 2 := by
  rw [selberg_diagonalization D R weight phi b lcmNorm hkernel]
  apply Finset.sum_congr rfl
  intro r hr
  rw [htransform r hr]

/-- The last normalization in the paper: the optimal diagonal value is `1/G`.
Only nonvanishing of `phi` and the normalizing sum is required. -/
theorem selberg_normalized_diagonal (R : Finset κ) (phi mu : κ → ℝ)
    (hphi : ∀ r ∈ R, phi r ≠ 0) (hmu : ∀ r ∈ R, mu r ^ 2 = 1)
    (hG : (∑ r ∈ R, (phi r)⁻¹) ≠ 0) :
    (∑ r ∈ R, phi r *
      (mu r / (phi r * (∑ u ∈ R, (phi u)⁻¹))) ^ 2) =
      1 / (∑ r ∈ R, (phi r)⁻¹) := by
  let G := ∑ r ∈ R, (phi r)⁻¹
  have hG' : G ≠ 0 := hG
  change (∑ r ∈ R, phi r * (mu r / (phi r * G)) ^ 2) = 1 / G
  calc
    _ = ∑ r ∈ R, (phi r)⁻¹ / G ^ 2 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [div_pow, mul_pow, hmu r hr]
      field_simp [hphi r hr, hG']
    _ = G / G ^ 2 := by rw [← Finset.sum_div]
    _ = 1 / G := by field_simp [hG']

end FiniteAlgebra

section FiniteCounting

variable {α ι κ : Type*}

/-- Any real function equal to one on the objects being counted gives a
nonnegative square majorant on a larger finite population. -/
theorem count_le_sum_sq (S Ω : Finset α) (hSΩ : S ⊆ Ω) (f : α → ℝ)
    (hf : ∀ z ∈ S, f z = 1) :
    (S.card : ℝ) ≤ ∑ z ∈ Ω, f z ^ 2 := by
  calc
    (S.card : ℝ) = ∑ z ∈ S, f z ^ 2 := by
      symm
      calc
        _ = ∑ _z ∈ S, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro z hz
          rw [hf z hz, one_pow]
        _ = _ := by simp
    _ ≤ ∑ z ∈ Ω, f z ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hSΩ (fun _ _ _ => sq_nonneg _)

/-- The square majorant applies to divisor weights once the divisor sum at
all objects of interest is one. -/
theorem sieve_square_majorant (S Ω : Finset α) (D : Finset ι)
    (hSΩ : S ⊆ Ω) (divides : ι → α → Prop) [DecidableRel divides]
    (weight : ι → ℝ)
    (hprime : ∀ z ∈ S, (∑ d ∈ D, if divides d z then weight d else 0) = 1) :
    (S.card : ℝ) ≤
      ∑ z ∈ Ω, (∑ d ∈ D, if divides d z then weight d else 0) ^ 2 := by
  exact count_le_sum_sq S Ω hSΩ _ hprime

/-- Expanding and reversing the square majorant gives exactly the number
of common multiples in each pair of divisor classes. -/
theorem sum_sieve_square_eq_common_multiple_counts
    (Ω : Finset α) (D : Finset ι)
    (divides : ι → α → Prop) [DecidableRel divides] (weight : ι → ℝ) :
    (∑ z ∈ Ω, (∑ d ∈ D, if divides d z then weight d else 0) ^ 2) =
      ∑ d ∈ D, ∑ e ∈ D, weight d * weight e *
        ((Ω.filter fun z => divides d z ∧ divides e z).card : ℝ) := by
  classical
  let b : α → ι → ℝ := fun z d => if divides d z then 1 else 0
  have h := finite_gram_identity D Ω weight (fun _ => 1) b
  have hs : ∀ z d, weight d * b z d = if divides d z then weight d else 0 := by
    intro z d
    simp only [b]
    split_ifs <;> simp
  have hc : ∀ d e, (∑ z ∈ Ω, (1 : ℝ) * b z d * b z e) =
      ((Ω.filter fun z => divides d z ∧ divides e z).card : ℝ) := by
    intro d e
    have hp : ∀ z, (1 : ℝ) * b z d * b z e =
        if divides d z ∧ divides e z then 1 else 0 := by
      intro z
      by_cases hd : divides d z <;> by_cases he : divides e z <;> simp [b, hd, he]
    simp_rw [hp]
    simp
  simp_rw [hc, hs, one_mul] at h
  exact h.symm

/-- A uniform pair-counting error contributes at most `card D ^ 2 * E`
when every sieve weight has absolute value at most one. -/
theorem sieve_quadratic_error_bound (D : Finset ι) (weight : ι → ℝ)
    (error : ι → ι → ℝ) (E : ℝ)
    (hw : ∀ d ∈ D, |weight d| ≤ 1)
    (he : ∀ d ∈ D, ∀ e ∈ D, |error d e| ≤ E) :
    |∑ d ∈ D, ∑ e ∈ D, weight d * weight e * error d e| ≤
      (D.card : ℝ) ^ 2 * E := by
  calc
    _ ≤ ∑ d ∈ D, |∑ e ∈ D, weight d * weight e * error d e| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ D, ∑ _ ∈ D, E := by
      apply Finset.sum_le_sum
      intro d hd
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      apply Finset.sum_le_sum
      intro e heD
      rw [abs_mul, abs_mul]
      calc
        |weight d| * |weight e| * |error d e| ≤ 1 * 1 * E := by
          exact mul_le_mul (mul_le_mul (hw d hd) (hw e heD) (abs_nonneg _) (by norm_num))
            (he d hd e heD) (abs_nonneg _) (by norm_num)
        _ = E := by ring
    _ = (D.card : ℝ) ^ 2 * E := by simp [pow_two, mul_assoc]

/-- A complete finite upper sieve from a common-multiple counting estimate,
a common-divisor kernel, and a specified divisor transform.  All geometric
and arithmetic inputs remain explicit hypotheses. -/
theorem finite_selberg_upper_bound
    (S Ω : Finset α) (D : Finset ι) (R : Finset κ)
    (hSΩ : S ⊆ Ω) (divides : ι → α → Prop) [DecidableRel divides]
    (weight : ι → ℝ) (phi : κ → ℝ) (b : κ → ι → ℝ)
    (lcmNorm : ι → ι → ℝ) (y : κ → ℝ) (X E : ℝ)
    (hprime : ∀ z ∈ S, (∑ d ∈ D, if divides d z then weight d else 0) = 1)
    (hw : ∀ d ∈ D, |weight d| ≤ 1)
    (hcount : ∀ d ∈ D, ∀ e ∈ D,
      |((Ω.filter fun z => divides d z ∧ divides e z).card : ℝ) -
        X / lcmNorm d e| ≤ E)
    (hkernel : ∀ d ∈ D, ∀ e ∈ D,
      (lcmNorm d e)⁻¹ = ∑ r ∈ R, phi r * b r d * b r e)
    (htransform : ∀ r ∈ R, (∑ d ∈ D, weight d * b r d) = y r) :
    (S.card : ℝ) ≤ X * (∑ r ∈ R, phi r * y r ^ 2) + (D.card : ℝ) ^ 2 * E := by
  let C : ι → ι → ℝ := fun d e =>
    ((Ω.filter fun z => divides d z ∧ divides e z).card : ℝ)
  have hsplit :
      (∑ d ∈ D, ∑ e ∈ D, weight d * weight e * C d e) =
        X * (∑ d ∈ D, ∑ e ∈ D, weight d * weight e / lcmNorm d e) +
          ∑ d ∈ D, ∑ e ∈ D,
            weight d * weight e * (C d e - X / lcmNorm d e) := by
    calc
      _ = ∑ d ∈ D, ∑ e ∈ D,
          (X * (weight d * weight e / lcmNorm d e) +
            weight d * weight e * (C d e - X / lcmNorm d e)) := by
        apply Finset.sum_congr rfl
        intro d _
        apply Finset.sum_congr rfl
        intro e _
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have herr := sieve_quadratic_error_bound D weight
    (fun d e => C d e - X / lcmNorm d e) E hw hcount
  have hquad := selberg_diagonalization_of_transform
    D R weight phi b lcmNorm y hkernel htransform
  calc
    (S.card : ℝ) ≤
        ∑ z ∈ Ω, (∑ d ∈ D, if divides d z then weight d else 0) ^ 2 :=
      sieve_square_majorant S Ω D hSΩ divides weight hprime
    _ = ∑ d ∈ D, ∑ e ∈ D, weight d * weight e * C d e :=
      sum_sieve_square_eq_common_multiple_counts Ω D divides weight
    _ = X * (∑ r ∈ R, phi r * y r ^ 2) +
        ∑ d ∈ D, ∑ e ∈ D,
          weight d * weight e * (C d e - X / lcmNorm d e) := by
      rw [hsplit, hquad]
    _ ≤ _ := add_le_add le_rfl ((le_abs_self _).trans herr)

end FiniteCounting

section AssociatesMajorant

attribute [local instance] Classical.propDecidable

variable {M : Type*} [CommMonoidWithZero M] [IsCancelMulZero M]

/-- A prime associate class outside the divisor support has only the unit
class as a supported divisor. -/
theorem associates_prime_divisor_sum
    (D : Finset (Associates M)) (weight : Associates M → ℝ)
    (h1 : (1 : Associates M) ∈ D) (hw1 : weight 1 = 1)
    {p : Associates M} (hp : Prime p) (hpD : p ∉ D) :
    (∑ d ∈ D, if d ∣ p then weight d else 0) = 1 := by
  classical
  rw [Finset.sum_eq_single (1 : Associates M)]
  · simp [hw1]
  · intro d hd hd1
    have hndvd : ¬ d ∣ p := by
      intro hdp
      rcases hp.irreducible.dvd_iff.mp hdp with hu | ha
      · exact hd1 ((Associates.isUnit_iff_eq_one d).mp hu)
      · have hpd : p = d := associated_iff_eq.mp ha
        exact hpD (hpd.symm ▸ hd)
    simp [hndvd]
  · intro h
    exact (h h1).elim

/-- The finite square majorant for primes stated directly on associate
classes.  Exclusion from `D` is the exact consequence needed from a norm
cutoff below the prime's norm. -/
theorem associates_prime_square_majorant
    (S Ω D : Finset (Associates M)) (weight : Associates M → ℝ)
    (hSΩ : S ⊆ Ω) (h1 : (1 : Associates M) ∈ D) (hw1 : weight 1 = 1)
    (hprime : ∀ p ∈ S, Prime p) (hexclude : ∀ p ∈ S, p ∉ D) :
    (S.card : ℝ) ≤
      ∑ z ∈ Ω, (∑ d ∈ D, if d ∣ z then weight d else 0) ^ 2 := by
  classical
  apply sieve_square_majorant S Ω D hSΩ (fun d z => d ∣ z) weight
  intro p hp
  exact associates_prime_divisor_sum D weight h1 hw1 (hprime p hp) (hexclude p hp)

/-- The same square majorant on actual Gaussian associate classes. -/
theorem gaussian_prime_square_majorant
    (S Ω D : Finset (Associates GaussianInt)) (weight : Associates GaussianInt → ℝ)
    (hSΩ : S ⊆ Ω) (h1 : (1 : Associates GaussianInt) ∈ D) (hw1 : weight 1 = 1)
    (hprime : ∀ p ∈ S, Prime p) (hexclude : ∀ p ∈ S, p ∉ D) :
    (S.card : ℝ) ≤
      ∑ z ∈ Ω, (∑ d ∈ D, if d ∣ z then weight d else 0) ^ 2 := by
  classical
  exact associates_prime_square_majorant S Ω D weight hSΩ h1 hw1 hprime hexclude

end AssociatesMajorant

section PrimeSupports

variable {π : Type*} [DecidableEq π]

/-- Alternating subset sums vanish away from the empty prime support. -/
theorem support_alternating_sum (s : Finset π) :
    (∑ d ∈ s.powerset, (-1 : ℝ) ^ d.card) = if s = ∅ then 1 else 0 := by
  calc
    _ = ∏ _p ∈ s, (1 + (-1 : ℝ)) := by
      simpa [Finset.prod_const] using
        (Finset.prod_one_add (f := fun _p : π => (-1 : ℝ)) s).symm
    _ = _ := by by_cases hs : s = ∅ <;> simp [hs]

/-- Complementing divisors inside `u` turns an interval of the divisor
lattice into the powerset of `u \ r`. -/
theorem support_mobius_coefficient (r u : Finset π) :
    (∑ d ∈ u.powerset, if r ⊆ d then (-1 : ℝ) ^ (u \ d).card else 0) =
      if r = u then 1 else 0 := by
  by_cases hru : r ⊆ u
  · have hbij :
        (∑ d ∈ u.powerset.filter (fun d => r ⊆ d), (-1 : ℝ) ^ (u \ d).card) =
          ∑ b ∈ (u \ r).powerset, (-1 : ℝ) ^ b.card := by
      apply Finset.sum_nbij' (fun d => u \ d) (fun b => u \ b)
      · intro d hd
        obtain ⟨_, hrd⟩ := Finset.mem_filter.mp hd
        apply Finset.mem_powerset.mpr
        intro p hp
        obtain ⟨hpu, hpnd⟩ := Finset.mem_sdiff.mp hp
        exact Finset.mem_sdiff.mpr ⟨hpu, fun hpr => hpnd (hrd hpr)⟩
      · intro b hb
        have hbs := Finset.mem_powerset.mp hb
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
        intro p hpr
        exact Finset.mem_sdiff.mpr ⟨hru hpr,
          fun hpb => (Finset.mem_sdiff.mp (hbs hpb)).2 hpr⟩
      · intro d hd
        exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hd).1)
      · intro b hb
        exact Finset.sdiff_sdiff_eq_self ((Finset.mem_powerset.mp hb).trans Finset.sdiff_subset)
      · intro d _
        rfl
    rw [← Finset.sum_filter, hbij, support_alternating_sum]
    by_cases hEq : r = u
    · simp [hEq]
    · have hne : u \ r ≠ ∅ := by
        intro h
        exact hEq (Finset.Subset.antisymm hru (Finset.sdiff_eq_empty_iff_subset.mp h))
      simp [hne, hEq]
  · have hne : r ≠ u := fun h => hru (h ▸ Finset.Subset.refl _)
    rw [ite_eq_right hne]
    apply Finset.sum_eq_zero
    intro d hd
    have hrd : ¬ r ⊆ d := fun h => hru (h.trans (Finset.mem_powerset.mp hd))
    simp [hrd]

/-- Zeta matrix of finite squarefree supports. -/
def supportZeta (r d : Finset π) : ℝ := if r ⊆ d then 1 else 0

/-- Möbius matrix of finite squarefree supports. -/
def supportMobius (d u : Finset π) : ℝ :=
  if d ⊆ u then (-1 : ℝ) ^ (u \ d).card else 0

/-- Exact inverse coefficients for any finite downward-closed collection
of squarefree supports, including norm-truncated collections. -/
theorem support_zeta_mul_mobius
    (D : Finset (Finset π))
    (hclosed : ∀ u ∈ D, ∀ d, d ⊆ u → d ∈ D)
    (r u : Finset π) (hu : u ∈ D) :
    (∑ d ∈ D, supportZeta r d * supportMobius d u) = if r = u then 1 else 0 := by
  have hf : D.filter (fun d => d ⊆ u) = u.powerset := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨hclosed u hu d h, h⟩⟩
  calc
    _ = ∑ d ∈ D, if d ⊆ u then
        (if r ⊆ d then (-1 : ℝ) ^ (u \ d).card else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d ⊆ u <;> by_cases hr : r ⊆ d <;>
        simp [supportZeta, supportMobius, hd, hr]
    _ = ∑ d ∈ D.filter (fun d => d ⊆ u),
        if r ⊆ d then (-1 : ℝ) ^ (u \ d).card else 0 := by rw [Finset.sum_filter]
    _ = _ := by rw [hf, support_mobius_coefficient]

/-- Finite Möbius inversion on downward-closed squarefree supports. -/
theorem support_mobius_inversion (D : Finset (Finset π))
    (hclosed : ∀ u ∈ D, ∀ d, d ⊆ u → d ∈ D)
    (y : Finset π → ℝ) {r : Finset π} (hr : r ∈ D) :
    (∑ d ∈ D, supportZeta r d * (∑ u ∈ D, supportMobius d u * y u)) = y r := by
  apply finite_left_inverse_apply D D supportZeta supportMobius _ y hr
  intro r _ u hu
  exact support_zeta_mul_mobius D hclosed r u hu

/-- On squarefree prime supports, the norm is the product of prime norms. -/
def supportNorm (N : π → ℝ) (d : Finset π) : ℝ := ∏ p ∈ d, N p

/-- Euler's factor on a squarefree support. -/
def supportPhi (N : π → ℝ) (d : Finset π) : ℝ := ∏ p ∈ d, (N p - 1)

omit [DecidableEq π] in
/-- The divisor sum of Euler factors is the norm; this is precisely the
product of `1 + (N p - 1)` over a squarefree support. -/
theorem support_divisor_phi_sum (N : π → ℝ) (s : Finset π) :
    (∑ r ∈ s.powerset, supportPhi N r) = supportNorm N s := by
  simpa [supportPhi, supportNorm] using
    (Finset.prod_one_add (f := fun p => N p - 1) s).symm

/-- The product formula for gcd and lcm in the squarefree support model. -/
theorem support_norm_union_inter (N : π → ℝ) (d e : Finset π) :
    supportNorm N (d ∪ e) * supportNorm N (d ∩ e) =
      supportNorm N d * supportNorm N e := by
  exact Finset.prod_union_inter

/-- The common-divisor identity for squarefree supports. -/
theorem support_gcd_phi_sum (N : π → ℝ) (d e : Finset π) :
    (∑ r ∈ (d ∩ e).powerset, supportPhi N r) = supportNorm N (d ∩ e) :=
  support_divisor_phi_sum N (d ∩ e)

/-- A divisor sum over an ambient support can be restricted to the common
prime support without introducing or dropping any common divisor. -/
theorem support_common_divisor_sum (N : π → ℝ) (P d e : Finset π)
    (hd : d ⊆ P) :
    (∑ r ∈ P.powerset, if r ⊆ d ∧ r ⊆ e then supportPhi N r else 0) =
      supportNorm N (d ∩ e) := by
  have hf : P.powerset.filter (fun r => r ⊆ d ∧ r ⊆ e) = (d ∩ e).powerset := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h.1.trans hd, h⟩
  rw [← Finset.sum_filter, hf]
  exact support_gcd_phi_sum N d e

/-- The normalized incidence matrix of squarefree prime supports. -/
noncomputable def supportIncidence (N : π → ℝ) (r d : Finset π) : ℝ :=
  if r ⊆ d then (supportNorm N d)⁻¹ else 0

/-- The actual common-divisor kernel identity, proved in the squarefree
prime-support model.  The Gaussian application requires identification of
squarefree associate classes with their finite prime supports. -/
theorem support_lcm_kernel (N : π → ℝ) (P d e : Finset π)
    (hN : ∀ p ∈ P, N p ≠ 0) (hd : d ⊆ P) (he : e ⊆ P) :
    (supportNorm N (d ∪ e))⁻¹ =
      ∑ r ∈ P.powerset,
        supportPhi N r * supportIncidence N r d * supportIncidence N r e := by
  have hnonzero : ∀ s : Finset π, s ⊆ P → supportNorm N s ≠ 0 := by
    intro s hs
    exact Finset.prod_ne_zero_iff.mpr (fun p hp => hN p (hs hp))
  have hde : supportNorm N d * supportNorm N e ≠ 0 :=
    mul_ne_zero (hnonzero d hd) (hnonzero e he)
  have hu : supportNorm N (d ∪ e) ≠ 0 :=
    hnonzero _ (Finset.union_subset hd he)
  calc
    _ = supportNorm N (d ∩ e) / (supportNorm N d * supportNorm N e) := by
      apply (eq_div_iff hde).mpr
      rw [← support_norm_union_inter N d e]
      field_simp [hu]
    _ = (∑ r ∈ P.powerset, if r ⊆ d ∧ r ⊆ e then supportPhi N r else 0) /
        (supportNorm N d * supportNorm N e) := by
      rw [support_common_divisor_sum N P d e hd]
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hrd : r ⊆ d <;> by_cases hre : r ⊆ e <;>
        simp [supportIncidence, hrd, hre, div_eq_mul_inv, mul_inv_rev,
          mul_assoc, mul_comm]

/-- Fully specialized finite diagonalization for a finite squarefree
prime-support universe. -/
theorem support_selberg_diagonalization (N : π → ℝ) (P : Finset π)
    (D : Finset (Finset π)) (weight : Finset π → ℝ)
    (hN : ∀ p ∈ P, N p ≠ 0) (hD : ∀ d ∈ D, d ⊆ P) :
    (∑ d ∈ D, ∑ e ∈ D,
      weight d * weight e / supportNorm N (d ∪ e)) =
      ∑ r ∈ P.powerset, supportPhi N r *
        (∑ d ∈ D, weight d * supportIncidence N r d) ^ 2 := by
  apply selberg_diagonalization D P.powerset weight (supportPhi N)
    (supportIncidence N) (fun d e => supportNorm N (d ∪ e))
  intro d hd e he
  exact support_lcm_kernel N P d e hN (hD d hd) (hD e he)

/-- The Selberg weights obtained by the explicit finite Möbius inverse. -/
def supportSelbergWeight (N : π → ℝ) (D : Finset (Finset π))
    (y : Finset π → ℝ) (d : Finset π) : ℝ :=
  supportNorm N d * (∑ u ∈ D, supportMobius d u * y u)

/-- The explicit weights have exactly the required divisor transform. -/
theorem support_selberg_weight_transform (N : π → ℝ) (D : Finset (Finset π))
    (hclosed : ∀ u ∈ D, ∀ d, d ⊆ u → d ∈ D)
    (hnorm : ∀ d ∈ D, supportNorm N d ≠ 0)
    (y : Finset π → ℝ) {r : Finset π} (hr : r ∈ D) :
    (∑ d ∈ D, supportSelbergWeight N D y d * supportIncidence N r d) = y r := by
  calc
    _ = ∑ d ∈ D, supportZeta r d * (∑ u ∈ D, supportMobius d u * y u) := by
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hrd : r ⊆ d
      · simp only [supportSelbergWeight, supportIncidence, supportZeta, hrd,
          ite_true, one_mul]
        field_simp [hnorm d hd]
      · simp [supportIncidence, supportZeta, hrd]
    _ = y r := support_mobius_inversion D hclosed y hr

/-- Restricting the common-divisor sum to a downward-closed support does
not change the gcd identity. -/
theorem support_closed_common_divisor_sum (N : π → ℝ) (D : Finset (Finset π))
    (hclosed : ∀ u ∈ D, ∀ d, d ⊆ u → d ∈ D)
    {d : Finset π} (hd : d ∈ D) (e : Finset π) :
    (∑ r ∈ D, if r ⊆ d ∧ r ⊆ e then supportPhi N r else 0) =
      supportNorm N (d ∩ e) := by
  have hf : D.filter (fun r => r ⊆ d ∧ r ⊆ e) = (d ∩ e).powerset := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
    exact ⟨fun h => h.2, fun h => ⟨hclosed d hd r h.1, h⟩⟩
  rw [← Finset.sum_filter, hf, support_gcd_phi_sum]

/-- The lcm kernel identity for a finite downward-closed support. -/
theorem support_closed_lcm_kernel (N : π → ℝ) (D : Finset (Finset π))
    (hclosed : ∀ u ∈ D, ∀ d, d ⊆ u → d ∈ D)
    (hnorm : ∀ d ∈ D, supportNorm N d ≠ 0)
    {d e : Finset π} (hd : d ∈ D) (he : e ∈ D) :
    (supportNorm N (d ∪ e))⁻¹ =
      ∑ r ∈ D, supportPhi N r * supportIncidence N r d * supportIncidence N r e := by
  have hde := mul_ne_zero (hnorm d hd) (hnorm e he)
  have hu : supportNorm N (d ∪ e) ≠ 0 := by
    intro h
    have hprod := support_norm_union_inter N d e
    rw [h, zero_mul] at hprod
    exact hde hprod.symm
  calc
    _ = supportNorm N (d ∩ e) / (supportNorm N d * supportNorm N e) := by
      apply (eq_div_iff hde).mpr
      rw [← support_norm_union_inter N d e]
      field_simp [hu]
    _ = (∑ r ∈ D, if r ⊆ d ∧ r ⊆ e then supportPhi N r else 0) /
        (supportNorm N d * supportNorm N e) := by
      rw [support_closed_common_divisor_sum N D hclosed hd e]
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hrd : r ⊆ d <;> by_cases hre : r ⊆ e <;>
        simp [supportIncidence, hrd, hre, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm]

/-- Exact Selberg quadratic diagonalization for the explicit Möbius
weights on any finite downward-closed squarefree support. -/
theorem support_closed_selberg_diagonalization (N : π → ℝ)
    (D : Finset (Finset π))
    (hclosed : ∀ u ∈ D, ∀ d, d ⊆ u → d ∈ D)
    (hnorm : ∀ d ∈ D, supportNorm N d ≠ 0) (y : Finset π → ℝ) :
    (∑ d ∈ D, ∑ e ∈ D,
      supportSelbergWeight N D y d * supportSelbergWeight N D y e /
        supportNorm N (d ∪ e)) = ∑ r ∈ D, supportPhi N r * y r ^ 2 := by
  apply selberg_diagonalization_of_transform D D (supportSelbergWeight N D y)
    (supportPhi N) (supportIncidence N) (fun d e => supportNorm N (d ∪ e)) y
  · intro d hd e he
    exact support_closed_lcm_kernel N D hclosed hnorm hd he
  · intro r hr
    exact support_selberg_weight_transform N D hclosed hnorm y hr

omit [DecidableEq π] in
/-- The Möbius signs of squarefree supports have square one. -/
theorem support_mobius_sign_sq (r : Finset π) : ((-1 : ℝ) ^ r.card) ^ 2 = 1 := by
  rw [← pow_mul, Nat.mul_comm r.card 2, pow_mul]
  norm_num

/-- Explicit Selberg weights attain the exact quadratic value `1/G`.
This is the finite identity in the paper, in its squarefree prime-support
model, with every combinatorial inversion proved above. -/
theorem support_optimal_quadratic_value (N : π → ℝ) (D : Finset (Finset π))
    (hclosed : ∀ u ∈ D, ∀ d, d ⊆ u → d ∈ D)
    (hnorm : ∀ d ∈ D, supportNorm N d ≠ 0)
    (hphi : ∀ d ∈ D, supportPhi N d ≠ 0)
    (hG : (∑ r ∈ D, (supportPhi N r)⁻¹) ≠ 0) :
    let G := ∑ r ∈ D, (supportPhi N r)⁻¹
    let y := fun r => (-1 : ℝ) ^ r.card / (supportPhi N r * G)
    (∑ d ∈ D, ∑ e ∈ D,
      supportSelbergWeight N D y d * supportSelbergWeight N D y e /
        supportNorm N (d ∪ e)) = 1 / G := by
  dsimp only
  rw [support_closed_selberg_diagonalization N D hclosed hnorm]
  apply selberg_normalized_diagonal D (supportPhi N) (fun r => (-1 : ℝ) ^ r.card) hphi
  · intro r _
    exact support_mobius_sign_sq r
  · exact hG

/-- The unit coefficient of the normalized explicit weights is one. -/
theorem support_optimal_unit_weight (N : π → ℝ) (D : Finset (Finset π))
    (hG : (∑ r ∈ D, (supportPhi N r)⁻¹) ≠ 0) :
    let G := ∑ r ∈ D, (supportPhi N r)⁻¹
    let y := fun r => (-1 : ℝ) ^ r.card / (supportPhi N r * G)
    supportSelbergWeight N D y ∅ = 1 := by
  let G := ∑ r ∈ D, (supportPhi N r)⁻¹
  have hG' : G ≠ 0 := hG
  change supportSelbergWeight N D
    (fun r => (-1 : ℝ) ^ r.card / (supportPhi N r * G)) ∅ = 1
  simp only [supportSelbergWeight, supportNorm, Finset.prod_empty, one_mul,
    supportMobius, Finset.empty_subset, ite_true, Finset.sdiff_empty]
  calc
    _ = ∑ u ∈ D, (supportPhi N u)⁻¹ / G := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← mul_div_assoc, ← pow_two, support_mobius_sign_sq]
      simp [div_eq_mul_inv, mul_inv_rev, mul_comm]
    _ = G / G := by rw [← Finset.sum_div]
    _ = 1 := div_self hG'

omit [DecidableEq π] in
/-- Positive prime norms give positive support norms. -/
theorem support_norm_pos (N : π → ℝ) (d : Finset π)
    (hN : ∀ p ∈ d, 0 < N p) : 0 < supportNorm N d :=
  Finset.prod_pos hN

omit [DecidableEq π] in
/-- Prime norms greater than one give positive Euler factors. -/
theorem support_phi_pos (N : π → ℝ) (d : Finset π)
    (hN : ∀ p ∈ d, 1 < N p) : 0 < supportPhi N d :=
  Finset.prod_pos (fun p hp => sub_pos.mpr (hN p hp))

omit [DecidableEq π] in
/-- The Selberg normalizing sum is positive on a nonempty support family. -/
theorem support_normalizing_sum_pos (N : π → ℝ) (D : Finset (Finset π))
    (hD : D.Nonempty) (hN : ∀ d ∈ D, ∀ p ∈ d, 1 < N p) :
    0 < ∑ r ∈ D, (supportPhi N r)⁻¹ := by
  exact Finset.sum_pos (fun r hr => inv_pos.mpr (support_phi_pos N r (hN r hr))) hD

/-- The exact finite optimum follows from the natural prime-norm
hypothesis `N p > 1`; nonvanishing conditions are consequences. -/
theorem support_optimal_quadratic_value_of_prime_norms
    (N : π → ℝ) (D : Finset (Finset π))
    (hD : D.Nonempty) (hclosed : ∀ u ∈ D, ∀ d, d ⊆ u → d ∈ D)
    (hN : ∀ d ∈ D, ∀ p ∈ d, 1 < N p) :
    let G := ∑ r ∈ D, (supportPhi N r)⁻¹
    let y := fun r => (-1 : ℝ) ^ r.card / (supportPhi N r * G)
    (∑ d ∈ D, ∑ e ∈ D,
      supportSelbergWeight N D y d * supportSelbergWeight N D y e /
        supportNorm N (d ∪ e)) = 1 / G := by
  apply support_optimal_quadratic_value N D hclosed
  · intro d hd
    exact ne_of_gt (support_norm_pos N d
      (fun p hp => lt_trans zero_lt_one (hN d hd p hp)))
  · intro d hd
    exact ne_of_gt (support_phi_pos N d (hN d hd))
  · exact ne_of_gt (support_normalizing_sum_pos N D hD hN)

end PrimeSupports

end FreshGaussian
end AxleModule12
-- END ORIGINAL MODULE FreshGaussian.SieveAlgebra

-- BEGIN ORIGINAL MODULE FreshGaussian.Representatives
section AxleModule13

/-!
Canonical representatives of nonzero Gaussian associate classes. The coordinate convention
`0 < re` and `0 ≤ im` is the half-open angular interval `[0, π / 2)` used in the paper.
-/

namespace FreshGaussian

/-- The canonical first-quadrant representative, including the positive real axis. -/
def Canonical (z : GaussianInt) : Prop := 0 < z.re ∧ 0 ≤ z.im

/-- A canonical Gaussian integer is nonzero. -/
theorem Canonical.ne_zero {z : GaussianInt} (hz : Canonical z) : z ≠ 0 := by
  intro h
  have := hz.1
  simp [h] at this

@[simp] theorem canonical_one : Canonical 1 := by simp [Canonical]

theorem q_eq_one_iff_isUnit (z : GaussianInt) : q z = 1 ↔ IsUnit z :=
  Zsqrtd.norm_eq_one_iff

/-- The integer norm is independent of the representative of an associate class. -/
theorem q_eq_of_associated {z w : GaussianInt} (h : Associated z w) : q z = q w := by
  obtain ⟨u, hu⟩ := h
  rw [← hu, q_mul, (q_eq_one_iff_isUnit (u : GaussianInt)).mpr u.isUnit, mul_one]

@[simp] theorem gaussianI_isUnit : IsUnit gaussianI := by
  apply (q_eq_one_iff_isUnit gaussianI).mp
  norm_num [q, gaussianI, Zsqrtd.norm]

/-- Every nonzero Gaussian integer can be rotated by a unit into the canonical quadrant. -/
theorem exists_canonical_associate {z : GaussianInt} (hz : z ≠ 0) :
    ∃ w : GaussianInt, Canonical w ∧ Associated z w := by
  by_cases hy : 0 ≤ z.im
  · by_cases hx : 0 < z.re
    · exact ⟨z, ⟨hx, hy⟩, Associated.refl z⟩
    · by_cases hypos : 0 < z.im
      · refine ⟨z * (-gaussianI), ?_, associated_mul_unit_right _ _ gaussianI_isUnit.neg⟩
        simp only [Canonical, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.im_neg,
          gaussianI]
        dsimp
        constructor <;> omega
      · have hyzero : z.im = 0 := by omega
        have hxneg : z.re < 0 := by
          have hne : z.re ≠ 0 := by
            intro hxzero
            exact hz (Zsqrtd.ext hxzero hyzero)
          omega
        refine ⟨-z, ?_, ?_⟩
        · simp only [Canonical, Zsqrtd.re_neg, Zsqrtd.im_neg]
          constructor <;> omega
        · simp
  · by_cases hx : 0 ≤ z.re
    · refine ⟨z * gaussianI, ?_, associated_mul_unit_right _ _ gaussianI_isUnit⟩
      simp only [Canonical, Zsqrtd.re_mul, Zsqrtd.im_mul, gaussianI]
      constructor <;> omega
    · refine ⟨-z, ?_, ?_⟩
      · simp only [Canonical, Zsqrtd.re_neg, Zsqrtd.im_neg]
        constructor <;> omega
      · simp

/-- Two canonical representatives in one associate class coincide. -/
theorem canonical_eq_of_associated {z w : GaussianInt} (hz : Canonical z) (hw : Canonical w)
    (h : Associated z w) : z = w := by
  obtain ⟨u, hu⟩ := h
  obtain hunit | hunit | hunit | hunit := (isUnit_iff_four (u : GaussianInt)).mp u.isUnit
  · simpa [hunit] using hu
  · have hre := congrArg Zsqrtd.re hu
    simp only [hunit, mul_neg, mul_one, Zsqrtd.re_neg] at hre
    have hzre := hz.1
    have hwre := hw.1
    omega
  · have hre := congrArg Zsqrtd.re hu
    simp [hunit, gaussianI, Zsqrtd.re_mul] at hre
    have hzim := hz.2
    have hwre := hw.1
    omega
  · have him := congrArg Zsqrtd.im hu
    simp [hunit, gaussianI, Zsqrtd.im_mul] at him
    have hzre := hz.1
    have hwim := hw.2
    omega

/-- Every nonzero associate class has exactly one canonical representative. -/
theorem existsUnique_canonical_associate {z : GaussianInt} (hz : z ≠ 0) :
    ∃! w : GaussianInt, Canonical w ∧ Associated z w := by
  obtain ⟨w, hw, hzw⟩ := exists_canonical_associate hz
  refine ⟨w, ⟨hw, hzw⟩, ?_⟩
  intro v hv
  exact canonical_eq_of_associated hv.1 hw (hv.2.symm.trans hzw)

/-- Within the canonical quadrant, associatedness is literal equality. -/
theorem canonical_associated_iff_eq {z w : GaussianInt} (hz : Canonical z) (hw : Canonical w) :
    Associated z w ↔ z = w :=
  ⟨canonical_eq_of_associated hz hw, fun h => Associated.of_eq h⟩

/-- A Gaussian prime has a unique canonical associate and its norm is unchanged. -/
theorem exists_canonical_prime {p : GaussianInt} (hp : Prime p) :
    ∃ w : GaussianInt, Canonical w ∧ Prime w ∧ Associated p w ∧ q w = q p := by
  obtain ⟨w, hw, h⟩ := exists_canonical_associate hp.ne_zero
  exact ⟨w, hw, h.prime hp, h, (q_eq_of_associated h).symm⟩

/-- The norm of an associate class, defined independently of its representative. -/
def associateQ : Associates GaussianInt → ℕ :=
  Quotient.lift q (fun _ _ h => q_eq_of_associated h)

@[simp] theorem associateQ_mk (z : GaussianInt) : associateQ (Associates.mk z) = q z := rfl

@[simp] theorem associateQ_one : associateQ 1 = 1 := q_one

@[simp] theorem associateQ_mul (a b : Associates GaussianInt) :
    associateQ (a * b) = associateQ a * associateQ b := by
  refine Quotient.inductionOn₂ a b (fun z w => ?_)
  exact q_mul z w

/-- The norm on associate classes is a multiplicative map. -/
def associateQHom : Associates GaussianInt →* ℕ where
  toFun := associateQ
  map_one' := associateQ_one
  map_mul' := associateQ_mul

end FreshGaussian
end AxleModule13
-- END ORIGINAL MODULE FreshGaussian.Representatives

-- BEGIN ORIGINAL MODULE FreshGaussian.ReciprocalBudget
section AxleModule14

/-!
# The finite reciprocal budget

The shell argument is developed for natural-coordinate pairs first, and then
transported to Gaussian integers in the canonical quadrant. No prime counting
or classification of Gaussian primes is used.
-/

open scoped BigOperators

namespace FreshGaussian

/-- The canonical first-quadrant shell of maximum coordinate `m`. -/
def canonicalNatShell (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 m ×ˢ {m}) ∪ ({m} ×ˢ Finset.range m)

@[simp] theorem mem_canonicalNatShell (p : ℕ × ℕ) (m : ℕ) :
    p ∈ canonicalNatShell m ↔ 0 < p.1 ∧ max p.1 p.2 = m := by
  simp only [canonicalNatShell, Finset.mem_union, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_singleton, Finset.mem_range]
  constructor
  · rintro (⟨⟨hx, hxm⟩, hy⟩ | ⟨hx, hy⟩)
    · subst hy
      exact ⟨hx, max_eq_right hxm⟩
    · subst hx
      exact ⟨by omega, max_eq_left (by omega)⟩
  · rintro ⟨hx, hm⟩
    by_cases hy : p.2 = m
    · exact Or.inl ⟨⟨hx, (le_max_left p.1 p.2).trans hm.le⟩, hy⟩
    · right
      have hyl : p.2 < m := by
        have := (le_max_right p.1 p.2).trans hm.le
        omega
      have hxm : p.1 = m := by omega
      exact ⟨hxm, hyl⟩

/-- The two sides of a canonical shell have exactly `m` points each. -/
theorem card_canonicalNatShell (m : ℕ) : (canonicalNatShell m).card = 2 * m := by
  have hd : Disjoint (Finset.Icc 1 m ×ˢ ({m} : Finset ℕ))
      (({m} : Finset ℕ) ×ˢ Finset.range m) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_range] at hp hq
    omega
  rw [canonicalNatShell, Finset.card_union_of_disjoint hd]
  simp [Nat.card_Icc]
  omega

/-- The summand in natural coordinates. -/
noncomputable def natPairReciprocal (p : ℕ × ℕ) : ℝ :=
  1 / (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2)

theorem natPairReciprocal_nonneg (p : ℕ × ℕ) : 0 ≤ natPairReciprocal p := by
  unfold natPairReciprocal
  positivity

/-- Each point on shell `m` has squared norm at least `m²`. -/
theorem shell_sq_le_norm {p : ℕ × ℕ} {m : ℕ}
    (hp : p ∈ canonicalNatShell m) :
    (m : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
  have hm := (mem_canonicalNatShell p m).mp hp
  rcases le_total p.1 p.2 with h | h
  · rw [max_eq_right h] at hm
    rw [← hm.2]
    nlinarith [sq_nonneg (p.1 : ℝ)]
  · rw [max_eq_left h] at hm
    rw [← hm.2]
    nlinarith [sq_nonneg (p.2 : ℝ)]

/-- Exact shell cardinality gives the reciprocal-cube shell majorant. -/
theorem sum_canonicalNatShell_le {m : ℕ} (hm : 0 < m) :
    (∑ p ∈ canonicalNatShell m, natPairReciprocal p) ≤ 2 / (m : ℝ) ^ 3 := by
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpoint : ∀ p ∈ canonicalNatShell m,
      natPairReciprocal p ≤ 1 / (m : ℝ) ^ 4 := by
    intro p hp
    have hn := shell_sq_le_norm hp
    unfold natPairReciprocal
    apply one_div_le_one_div_of_le (pow_pos hmr 4)
    nlinarith [sq_nonneg ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 - (m : ℝ) ^ 2)]
  calc
    (∑ p ∈ canonicalNatShell m, natPairReciprocal p)
      ≤ ∑ _p ∈ canonicalNatShell m, 1 / (m : ℝ) ^ 4 := Finset.sum_le_sum hpoint
    _ = (2 * m : ℕ) * (1 / (m : ℝ) ^ 4) := by
      rw [Finset.sum_const, card_canonicalNatShell, nsmul_eq_mul]
    _ = 2 / (m : ℝ) ^ 3 := by
      push_cast
      field_simp [ne_of_gt hmr]

/-- The elementary telescoping majorant, with indices beginning at two. -/
theorem reciprocal_cube_telescope (n : ℕ) :
    2 / ((n : ℝ) + 2) ^ 3 ≤
      1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) -
        1 / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  have hid : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) -
      1 / (((n : ℝ) + 2) * ((n : ℝ) + 3)) =
      2 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
    field_simp
    ring
  rw [hid]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  nlinarith only [Nat.cast_nonneg (α := ℝ) n]

/-- Every finite initial segment of the shell tail has mass at most one half. -/
theorem sum_reciprocal_cube_tail_le (N : ℕ) :
    (∑ n ∈ Finset.range N, 2 / ((n : ℝ) + 2) ^ 3) ≤ (1 / 2 : ℝ) := by
  have hstrong : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, 2 / ((n : ℝ) + 2) ^ 3) ≤
        (1 / 2 : ℝ) - 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have ht := reciprocal_cube_telescope N
      convert add_le_add ih ht using 1
      push_cast
      ring
  have hden : 0 ≤ 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by positivity
  linarith [hstrong N]

/-- The finite union of the first `N` shells beginning at shell two. -/
def canonicalNatTail (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range N).biUnion fun n => canonicalNatShell (n + 2)

theorem sum_canonicalNatTail_le (N : ℕ) :
    (∑ p ∈ canonicalNatTail N, natPairReciprocal p) ≤ (1 / 2 : ℝ) := by
  have hd : (Finset.range N : Set ℕ).PairwiseDisjoint
      (fun n => canonicalNatShell (n + 2)) := by
    intro n _ m _ hnm
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hp' := (mem_canonicalNatShell p (n + 2)).mp hp
    have hq' := (mem_canonicalNatShell p (m + 2)).mp hq
    omega
  unfold canonicalNatTail
  rw [Finset.sum_biUnion hd]
  calc
    (∑ n ∈ Finset.range N, ∑ p ∈ canonicalNatShell (n + 2), natPairReciprocal p)
      ≤ ∑ n ∈ Finset.range N, 2 / ((n : ℝ) + 2) ^ 3 := by
        apply Finset.sum_le_sum
        intro n _
        simpa using sum_canonicalNatShell_le (m := n + 2) (by omega)
    _ ≤ (1 / 2 : ℝ) := sum_reciprocal_cube_tail_le N

/-- The exceptional first-shell point has exactly the mass one quarter. -/
@[simp] theorem natPairReciprocal_one_one :
    natPairReciprocal (1, 1) = (1 / 4 : ℝ) := by
  norm_num [natPairReciprocal]

/-- The paper's finite three-quarters budget in natural coordinates. -/
theorem finite_natPair_reciprocal_budget (F : Finset (ℕ × ℕ))
    (hpos : ∀ p ∈ F, 0 < p.1)
    (hnonunit : (1, 0) ∉ F) :
    (∑ p ∈ F, natPairReciprocal p) ≤ (3 / 4 : ℝ) := by
  let N := F.sup fun p => max p.1 p.2
  have hsub : F ⊆ insert (1, 1) (canonicalNatTail N) := by
    intro p hp
    have hx := hpos p hp
    have hmax : max p.1 p.2 ≤ N :=
      Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hp
    have hnot : p ≠ (1, 0) := by intro heq; subst p; exact hnonunit hp
    by_cases hm : max p.1 p.2 ≤ 1
    · have heq : p = (1, 1) := by
        apply Prod.ext <;> simp only
        · omega
        · have : p.2 ≤ 1 := (le_max_right p.1 p.2).trans hm
          have hzero : p.2 ≠ 0 := by
            intro hy
            apply hnot
            apply Prod.ext <;> simp only
            · omega
            · exact hy
          omega
      simp [heq]
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.mpr
      refine ⟨max p.1 p.2 - 2, Finset.mem_range.mpr (by omega), ?_⟩
      apply (mem_canonicalNatShell _ _).mpr
      exact ⟨hx, by omega⟩
  have hfirst : (1, 1) ∉ canonicalNatTail N := by
    intro hp
    obtain ⟨n, _, hp⟩ := Finset.mem_biUnion.mp hp
    have := (mem_canonicalNatShell (1, 1) (n + 2)).mp hp
    simp only [max_self] at this
    omega
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => natPairReciprocal_nonneg p)
  rw [Finset.sum_insert hfirst, natPairReciprocal_one_one] at hsum
  linarith [sum_canonicalNatTail_le N]

/-- Natural coordinates of a Gaussian integer in the canonical quadrant. -/
def canonicalNatCoordinates (z : GaussianInt) : ℕ × ℕ := (z.re.toNat, z.im.toNat)

/-- The integer norm is the coordinate sum of squares. -/
theorem q_cast_re_im (z : GaussianInt) :
    (q z : ℝ) = (z.re : ℝ) ^ 2 + (z.im : ℝ) ^ 2 := by
  rw [q_cast, Complex.normSq]
  simp [pow_two]

theorem q_cast_canonicalNatCoordinates {z : GaussianInt} (hz : Canonical z) :
    (q z : ℝ) = ((canonicalNatCoordinates z).1 : ℝ) ^ 2 +
      ((canonicalNatCoordinates z).2 : ℝ) ^ 2 := by
  have hx : (z.re.toNat : ℝ) = (z.re : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hz.1.le
  have hy : (z.im.toNat : ℝ) = (z.im : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hz.2
  simpa [canonicalNatCoordinates, hx, hy] using q_cast_re_im z

/-- Passing to natural coordinates loses no canonical representatives. -/
theorem canonicalNatCoordinates_injective {z w : GaussianInt}
    (hz : Canonical z) (hw : Canonical w)
    (h : canonicalNatCoordinates z = canonicalNatCoordinates w) : z = w := by
  have hx : z.re.toNat = w.re.toNat := congrArg Prod.fst h
  have hy : z.im.toNat = w.im.toNat := congrArg Prod.snd h
  apply Zsqrtd.ext
  · have hx' : (z.re.toNat : ℤ) = (w.re.toNat : ℤ) := by exact_mod_cast hx
    simpa [Int.toNat_of_nonneg hz.1.le, Int.toNat_of_nonneg hw.1.le] using hx'
  · have hy' : (z.im.toNat : ℤ) = (w.im.toNat : ℤ) := by exact_mod_cast hy
    simpa [Int.toNat_of_nonneg hz.2, Int.toNat_of_nonneg hw.2] using hy'

/-- Lemma 1 of the paper for any finite set of canonical nonunit Gaussian
integers. It is stronger than its specialization to prime representatives. -/
theorem finite_canonical_nonunit_reciprocal_budget (F : Finset GaussianInt)
    (hcanonical : ∀ z ∈ F, Canonical z)
    (hnonunit : ∀ z ∈ F, ¬ IsUnit z) :
    (∑ z ∈ F, 1 / (q z : ℝ) ^ 2) ≤ (3 / 4 : ℝ) := by
  have hpos : ∀ p ∈ F.image canonicalNatCoordinates, 0 < p.1 := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    have hcan := (hcanonical z hz).1
    change 0 < z.re.toNat
    omega
  have hnot : (1, 0) ∉ F.image canonicalNatCoordinates := by
    intro hp
    obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hp
    have hz1 : z = 1 := canonicalNatCoordinates_injective (hcanonical z hz)
      canonical_one (by simpa [canonicalNatCoordinates] using heq)
    exact hnonunit z hz (by simp [hz1])
  have hinj : Set.InjOn canonicalNatCoordinates (F : Set GaussianInt) := by
    intro z hz w hw hzw
    exact canonicalNatCoordinates_injective (hcanonical z hz) (hcanonical w hw) hzw
  have hsum : (∑ z ∈ F, 1 / (q z : ℝ) ^ 2) =
      ∑ p ∈ F.image canonicalNatCoordinates, natPairReciprocal p := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro z hz
    unfold natPairReciprocal
    rw [← q_cast_canonicalNatCoordinates (hcanonical z hz)]
  rw [hsum]
  exact finite_natPair_reciprocal_budget (F.image canonicalNatCoordinates) hpos hnot

/-- The finite reciprocal budget for canonical Gaussian prime representatives. -/
theorem finite_canonical_prime_reciprocal_budget (F : Finset GaussianInt)
    (hcanonical : ∀ z ∈ F, Canonical z) (hprime : ∀ z ∈ F, Prime z) :
    (∑ z ∈ F, 1 / (q z : ℝ) ^ 2) ≤ (3 / 4 : ℝ) :=
  finite_canonical_nonunit_reciprocal_budget F hcanonical
    (fun z hz => (hprime z hz).not_isUnit)

end FreshGaussian
end AxleModule14
-- END ORIGINAL MODULE FreshGaussian.ReciprocalBudget

-- BEGIN ORIGINAL MODULE FreshGaussian.PrimeCounts
section AxleModule15

/-!
Finite norm populations and elementary counting estimates. All primes are actual
Gaussian primes in the canonical quadrant; no classification of primes is used.
-/

open scoped BigOperators

namespace FreshGaussian

/-- All Gaussian integers of norm at most a natural bound. -/
noncomputable def gaussianQBall (R : ℕ) : Finset GaussianInt :=
  (finite_gaussian_q_ball R).toFinset

@[simp] theorem mem_gaussianQBall {z : GaussianInt} {R : ℕ} :
    z ∈ gaussianQBall R ↔ q z ≤ R := Set.Finite.mem_toFinset _

/-- The nonzero associate representatives of norm at most `R`. -/
noncomputable def canonicalQBall (R : ℕ) : Finset GaussianInt := by
  classical
  exact (gaussianQBall R).filter Canonical

@[simp] theorem mem_canonicalQBall {z : GaussianInt} {R : ℕ} :
    z ∈ canonicalQBall R ↔ q z ≤ R ∧ Canonical z := by
  classical
  simp [canonicalQBall]

/-- The canonical Gaussian prime population below a norm cutoff. -/
noncomputable def canonicalPrimesLE (R : ℕ) : Finset GaussianInt := by
  classical
  exact (canonicalQBall R).filter Prime

@[simp] theorem mem_canonicalPrimesLE {p : GaussianInt} {R : ℕ} :
    p ∈ canonicalPrimesLE R ↔ q p ≤ R ∧ Canonical p ∧ Prime p := by
  classical
  simp [canonicalPrimesLE, and_assoc]

/-- A half-open band of actual canonical Gaussian primes. -/
noncomputable def canonicalPrimesBand (L U : ℕ) : Finset GaussianInt :=
  (canonicalPrimesLE U).filter fun p => L ≤ q p ∧ q p < U

@[simp] theorem mem_canonicalPrimesBand {p : GaussianInt} {L U : ℕ} :
    p ∈ canonicalPrimesBand L U ↔ Canonical p ∧ Prime p ∧ L ≤ q p ∧ q p < U := by
  classical
  simp only [canonicalPrimesBand, Finset.mem_filter, mem_canonicalPrimesLE]
  constructor
  · rintro ⟨⟨_, hc, hp⟩, hL, hU⟩
    exact ⟨hc, hp, hL, hU⟩
  · rintro ⟨hc, hp, hL, hU⟩
    exact ⟨⟨hU.le, hc, hp⟩, hL, hU⟩

/-- A closed norm band, used for the finite witness population. -/
noncomputable def canonicalPrimesIcc (L U : ℕ) : Finset GaussianInt :=
  (canonicalPrimesLE U).filter fun p => L ≤ q p

@[simp] theorem mem_canonicalPrimesIcc {p : GaussianInt} {L U : ℕ} :
    p ∈ canonicalPrimesIcc L U ↔ Canonical p ∧ Prime p ∧ L ≤ q p ∧ q p ≤ U := by
  classical
  simp only [canonicalPrimesIcc, Finset.mem_filter, mem_canonicalPrimesLE]
  tauto

/-- The finite norm population on standard associate classes, including zero. -/
noncomputable def associateQBall (R : ℕ) : Finset (Associates GaussianInt) := by
  classical
  exact (gaussianQBall R).image Associates.mk

@[simp] theorem mem_associateQBall {a : Associates GaussianInt} {R : ℕ} :
    a ∈ associateQBall R ↔ associateQ a ≤ R := by
  classical
  induction a using Quotient.inductionOn with
  | h z =>
    constructor
    · intro hz
      obtain ⟨w, hw, he⟩ := Finset.mem_image.mp (show Associates.mk z ∈ (gaussianQBall R).image Associates.mk from hz)
      have : q w = q z := congrArg associateQ he
      simpa [← this] using (mem_gaussianQBall.mp hw)
    · intro hz
      exact Finset.mem_image.mpr ⟨z, mem_gaussianQBall.mpr hz, rfl⟩

/-- The Gaussian norm as an exact sum of integer coordinate squares. -/
theorem q_int_re_im (z : GaussianInt) :
    (q z : ℤ) = z.re ^ 2 + z.im ^ 2 := by
  exact_mod_cast q_cast_re_im z

/-- Both coordinates of a bounded norm point lie in the square-root box. -/
theorem coordinates_le_sqrt {z : GaussianInt} {R : ℕ} (hz : q z ≤ R) :
    z.re.natAbs ≤ Nat.sqrt R ∧ z.im.natAbs ≤ Nat.sqrt R := by
  have hq := q_int_re_im z
  have hx : z.re.natAbs ^ 2 ≤ q z := by
    apply Int.ofNat_le.mp
    rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
    nlinarith [sq_nonneg z.im]
  have hy : z.im.natAbs ^ 2 ≤ q z := by
    apply Int.ofNat_le.mp
    rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
    nlinarith [sq_nonneg z.re]
  exact ⟨Nat.le_sqrt'.mpr (hx.trans hz), Nat.le_sqrt'.mpr (hy.trans hz)⟩

/-- The containing integer square gives the paper's crude constant nine. -/
theorem card_gaussianQBall_le (R : ℕ) (hR : 1 ≤ R) :
    (gaussianQBall R).card ≤ 9 * R := by
  classical
  let M := Nat.sqrt R
  let box := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hcard : (gaussianQBall R).card ≤ box.card := by
    apply Finset.card_le_card_of_injOn (fun z : GaussianInt => (z.re, z.im))
    · intro z hz
      obtain ⟨hx, hy⟩ := coordinates_le_sqrt (mem_gaussianQBall.mp hz)
      have hx' : -(M : ℤ) ≤ z.re ∧ z.re ≤ (M : ℤ) := by
        have : |z.re| ≤ (M : ℤ) := by
          simpa only [Int.natCast_natAbs] using (show (z.re.natAbs : ℤ) ≤ (M : ℤ) by exact_mod_cast hx)
        exact abs_le.mp this
      have hy' : -(M : ℤ) ≤ z.im ∧ z.im ≤ (M : ℤ) := by
        have : |z.im| ≤ (M : ℤ) := by
          simpa only [Int.natCast_natAbs] using (show (z.im.natAbs : ℤ) ≤ (M : ℤ) by exact_mod_cast hy)
        exact abs_le.mp this
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hx', Finset.mem_Icc.mpr hy'⟩
    · intro z _ w _ h
      exact Zsqrtd.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hbox : box.card = (2 * M + 1) ^ 2 := by
    have hlen : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
    simp only [box, Finset.card_product, Int.card_Icc, hlen, pow_two]
  have hM : 1 ≤ M := Nat.sqrt_pos.mpr (by omega)
  have hsq : M ^ 2 ≤ R := Nat.sqrt_le' R
  rw [hbox] at hcard
  have : (2 * M + 1) ^ 2 ≤ 9 * R := by nlinarith
  exact hcard.trans this

theorem card_canonicalQBall_le (R : ℕ) (hR : 1 ≤ R) :
    (canonicalQBall R).card ≤ 9 * R := by
  classical
  exact (Finset.card_filter_le ..).trans (card_gaussianQBall_le R hR)

theorem card_canonicalPrimesLE_le (R : ℕ) (hR : 1 ≤ R) :
    (canonicalPrimesLE R).card ≤ 9 * R := by
  classical
  exact (Finset.card_filter_le ..).trans (card_canonicalQBall_le R hR)

theorem card_associateQBall_le (R : ℕ) (hR : 1 ≤ R) :
    (associateQBall R).card ≤ 9 * R := by
  classical
  exact (Finset.card_image_le).trans (card_gaussianQBall_le R hR)

/-- The squarefree divisor population for the finite Selberg sieve. -/
noncomputable def squarefreeAssociateQBall (R : ℕ) : Finset (Associates GaussianInt) := by
  classical
  exact (associateQBall R).filter fun a => a ≠ 0 ∧ Squarefree a

@[simp] theorem mem_squarefreeAssociateQBall {a : Associates GaussianInt} {R : ℕ} :
    a ∈ squarefreeAssociateQBall R ↔ associateQ a ≤ R ∧ a ≠ 0 ∧ Squarefree a := by
  classical
  simp [squarefreeAssociateQBall]

theorem card_squarefreeAssociateQBall_le (R : ℕ) (hR : 1 ≤ R) :
    (squarefreeAssociateQBall R).card ≤ 9 * R := by
  classical
  exact (Finset.card_filter_le ..).trans (card_associateQBall_le R hR)

/-- The finite prime population inherits the sharp three-quarters density budget. -/
theorem sum_canonicalPrimesLE_sq_reciprocal_le (R : ℕ) :
    (∑ p ∈ canonicalPrimesLE R, 1 / (q p : ℝ) ^ 2) ≤ (3 / 4 : ℝ) := by
  apply finite_canonical_prime_reciprocal_budget
  · intro p hp
    exact (mem_canonicalPrimesLE.mp hp).2.1
  · intro p hp
    exact (mem_canonicalPrimesLE.mp hp).2.2

/-- The reciprocal first power of the norm in natural coordinates. -/
noncomputable def natPairInvNorm (p : ℕ × ℕ) : ℝ :=
  1 / ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)

theorem natPairInvNorm_nonneg (p : ℕ × ℕ) : 0 ≤ natPairInvNorm p := by
  unfold natPairInvNorm
  positivity

/-- A shell has reciprocal norm mass at most `2/m`. -/
theorem sum_canonicalNatShell_invNorm_le {m : ℕ} (hm : 0 < m) :
    (∑ p ∈ canonicalNatShell m, natPairInvNorm p) ≤ 2 / (m : ℝ) := by
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  calc
    (∑ p ∈ canonicalNatShell m, natPairInvNorm p)
      ≤ ∑ _p ∈ canonicalNatShell m, 1 / (m : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro p hp
        exact one_div_le_one_div_of_le (sq_pos_of_pos hmr) (shell_sq_le_norm hp)
    _ = (2 * m : ℕ) * (1 / (m : ℝ) ^ 2) := by
      rw [Finset.sum_const, card_canonicalNatShell, nsmul_eq_mul]
    _ = 2 / (m : ℝ) := by
      push_cast
      field_simp [ne_of_gt hmr]

/-- The first `R` complete canonical square shells. -/
def canonicalNatInitialShells (R : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 R).biUnion canonicalNatShell

@[simp] theorem mem_canonicalNatInitialShells {p : ℕ × ℕ} {R : ℕ} :
    p ∈ canonicalNatInitialShells R ↔ 0 < p.1 ∧ max p.1 p.2 ≤ R := by
  simp only [canonicalNatInitialShells, Finset.mem_biUnion, Finset.mem_Icc,
    mem_canonicalNatShell]
  constructor
  · rintro ⟨m, ⟨_, hm⟩, hx, heq⟩
    exact ⟨hx, heq.trans_le hm⟩
  · rintro ⟨hx, hm⟩
    exact ⟨max p.1 p.2, ⟨by omega, hm⟩, hx, rfl⟩

/-- The complete first-shell sum is bounded by twice the harmonic number. -/
theorem sum_canonicalNatInitialShells_invNorm_le (R : ℕ) :
    (∑ p ∈ canonicalNatInitialShells R, natPairInvNorm p) ≤ 2 * (harmonic R : ℝ) := by
  have hd : (Finset.Icc 1 R : Set ℕ).PairwiseDisjoint canonicalNatShell := by
    intro n _ m _ hnm
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hp' := (mem_canonicalNatShell p n).mp hp
    have hq' := (mem_canonicalNatShell p m).mp hq
    omega
  rw [canonicalNatInitialShells, Finset.sum_biUnion hd]
  calc
    (∑ m ∈ Finset.Icc 1 R, ∑ p ∈ canonicalNatShell m, natPairInvNorm p)
      ≤ ∑ m ∈ Finset.Icc 1 R, 2 / (m : ℝ) := by
        apply Finset.sum_le_sum
        intro m hm
        exact sum_canonicalNatShell_invNorm_le (by have := (Finset.mem_Icc.mp hm).1; omega)
    _ = 2 * (harmonic R : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        Finset.mul_sum, div_eq_mul_inv]

/-- Any finite canonical population of norm at most `R` satisfies the harmonic
bound. The slightly looser cutoff `R` avoids square-root floor conventions. -/
theorem finite_canonical_reciprocal_le (F : Finset GaussianInt) (R : ℕ)
    (hcanonical : ∀ z ∈ F, Canonical z) (hbound : ∀ z ∈ F, q z ≤ R) :
    (∑ z ∈ F, 1 / (q z : ℝ)) ≤ 2 * (harmonic R : ℝ) := by
  classical
  have hinj : Set.InjOn canonicalNatCoordinates (F : Set GaussianInt) := by
    intro z hz w hw heq
    exact canonicalNatCoordinates_injective (hcanonical z hz) (hcanonical w hw) heq
  have hsub : F.image canonicalNatCoordinates ⊆ canonicalNatInitialShells R := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    have hc := hcanonical z hz
    obtain ⟨hx, hy⟩ := coordinates_le_sqrt (hbound z hz)
    have hx' : z.re.toNat ≤ R := by
      have hle := hx.trans (Nat.sqrt_le_self R)
      omega
    have hy' : z.im.toNat ≤ R := by
      have hle := hy.trans (Nat.sqrt_le_self R)
      omega
    apply mem_canonicalNatInitialShells.mpr
    have hpos := hc.1
    exact ⟨by change 0 < z.re.toNat; omega, max_le hx' hy'⟩
  have heq : (∑ z ∈ F, 1 / (q z : ℝ)) =
      ∑ p ∈ F.image canonicalNatCoordinates, natPairInvNorm p := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro z hz
    unfold natPairInvNorm
    rw [← q_cast_canonicalNatCoordinates (hcanonical z hz)]
  rw [heq]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => natPairInvNorm_nonneg p)).trans
      (sum_canonicalNatInitialShells_invNorm_le R)

/-- A fixed-constant logarithmic reciprocal bound, sufficient for the qualitative
completion. The paper's sharper `2 + log R` uses the square-root shell cutoff. -/
theorem finite_canonical_reciprocal_log_le (F : Finset GaussianInt) (R : ℕ)
    (hcanonical : ∀ z ∈ F, Canonical z) (hbound : ∀ z ∈ F, q z ≤ R) :
    (∑ z ∈ F, 1 / (q z : ℝ)) ≤ 2 * (1 + Real.log (R : ℝ)) := by
  exact (finite_canonical_reciprocal_le F R hcanonical hbound).trans
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log R) (by norm_num))

theorem sum_canonicalPrimesLE_reciprocal_log_le (R : ℕ) :
    (∑ p ∈ canonicalPrimesLE R, 1 / (q p : ℝ)) ≤ 2 * (1 + Real.log (R : ℝ)) := by
  apply finite_canonical_reciprocal_log_le
  · intro p hp
    exact (mem_canonicalPrimesLE.mp hp).2.1
  · intro p hp
    exact (mem_canonicalPrimesLE.mp hp).1

/-- Embedding natural coordinate pairs into Gaussian integers. -/
def natPairGaussian (p : ℕ × ℕ) : GaussianInt := ⟨p.1, p.2⟩

theorem natPairGaussian_injective : Function.Injective natPairGaussian := by
  intro p r h
  apply Prod.ext
  · exact_mod_cast (show (p.1 : ℤ) = (r.1 : ℤ) from congrArg Zsqrtd.re h)
  · exact_mod_cast (show (p.2 : ℤ) = (r.2 : ℤ) from congrArg Zsqrtd.im h)

@[simp] theorem q_natPairGaussian (p : ℕ × ℕ) :
    q (natPairGaussian p) = p.1 ^ 2 + p.2 ^ 2 := by
  have h := q_int_re_im (natPairGaussian p)
  dsimp [natPairGaussian] at h
  exact_mod_cast h

/-- The upper norm bound on a square shell complements `shell_sq_le_norm`. -/
theorem shell_norm_le_twice_sq {p : ℕ × ℕ} {m : ℕ}
    (hp : p ∈ canonicalNatShell m) : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * m ^ 2 := by
  have h := (mem_canonicalNatShell p m).mp hp
  have hx : p.1 ≤ m := (le_max_left p.1 p.2).trans h.2.le
  have hy : p.2 ≤ m := (le_max_right p.1 p.2).trans h.2.le
  nlinarith

/-- Each complete canonical shell has at least the harmonic reciprocal mass. -/
theorem inv_le_sum_canonicalNatShell_invNorm {m : ℕ} (hm : 0 < m) :
    1 / (m : ℝ) ≤ ∑ p ∈ canonicalNatShell m, natPairInvNorm p := by
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  calc
    1 / (m : ℝ) = (2 * m : ℕ) * (1 / (2 * (m : ℝ) ^ 2)) := by
      push_cast
      field_simp [ne_of_gt hmr]
    _ = ∑ _p ∈ canonicalNatShell m, 1 / (2 * (m : ℝ) ^ 2) := by
      rw [Finset.sum_const, card_canonicalNatShell, nsmul_eq_mul]
    _ ≤ ∑ p ∈ canonicalNatShell m, natPairInvNorm p := by
      apply Finset.sum_le_sum
      intro p hp
      have hn : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ 2 * (m : ℝ) ^ 2 := by
        exact_mod_cast shell_norm_le_twice_sq hp
      have hx : (0 : ℝ) < (p.1 : ℝ) := by
        exact_mod_cast ((mem_canonicalNatShell p m).mp hp).1
      exact one_div_le_one_div_of_le
        (add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg _)) hn

/-- Finite shell lower bound for the Selberg denominator comparison. -/
theorem harmonic_le_sum_canonicalQBall_reciprocal (M R : ℕ) (hMR : 2 * M ^ 2 ≤ R) :
    (harmonic M : ℝ) ≤ ∑ z ∈ canonicalQBall R, 1 / (q z : ℝ) := by
  classical
  have hd : (Finset.Icc 1 M : Set ℕ).PairwiseDisjoint canonicalNatShell := by
    intro n _ m _ hnm
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hp' := (mem_canonicalNatShell p n).mp hp
    have hq' := (mem_canonicalNatShell p m).mp hq
    omega
  have hlow : (harmonic M : ℝ) ≤
      ∑ p ∈ canonicalNatInitialShells M, natPairInvNorm p := by
    rw [canonicalNatInitialShells, Finset.sum_biUnion hd]
    calc
      (harmonic M : ℝ) = ∑ m ∈ Finset.Icc 1 M, 1 / (m : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
      _ ≤ _ := Finset.sum_le_sum fun m hm =>
        inv_le_sum_canonicalNatShell_invNorm (by have := (Finset.mem_Icc.mp hm).1; omega)
  have hsub : (canonicalNatInitialShells M).image natPairGaussian ⊆ canonicalQBall R := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    have hc := mem_canonicalNatInitialShells.mp hp
    apply mem_canonicalQBall.mpr
    constructor
    · rw [q_natPairGaussian]
      have hx : p.1 ≤ M := (le_max_left p.1 p.2).trans hc.2
      have hy : p.2 ≤ M := (le_max_right p.1 p.2).trans hc.2
      nlinarith
    · exact ⟨by change (0 : ℤ) < (p.1 : ℤ); exact_mod_cast hc.1,
        by change (0 : ℤ) ≤ (p.2 : ℤ); omega⟩
  have heq : (∑ z ∈ (canonicalNatInitialShells M).image natPairGaussian,
      1 / (q z : ℝ)) = ∑ p ∈ canonicalNatInitialShells M, natPairInvNorm p := by
    rw [Finset.sum_image (fun _ _ _ _ heq => natPairGaussian_injective heq)]
    simp only [q_natPairGaussian, Nat.cast_add, Nat.cast_pow, natPairInvNorm]
  rw [← heq] at hlow
  exact hlow.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => by positivity))

/-- Using the square-root cutoff retains the paper's precise logarithmic
coefficient. -/
theorem finite_canonical_reciprocal_sqrt_le (F : Finset GaussianInt) (R : ℕ)
    (hcanonical : ∀ z ∈ F, Canonical z) (hbound : ∀ z ∈ F, q z ≤ R) :
    (∑ z ∈ F, 1 / (q z : ℝ)) ≤ 2 * (harmonic (Nat.sqrt R) : ℝ) := by
  classical
  have hinj : Set.InjOn canonicalNatCoordinates (F : Set GaussianInt) := by
    intro z hz w hw heq
    exact canonicalNatCoordinates_injective (hcanonical z hz) (hcanonical w hw) heq
  have hsub : F.image canonicalNatCoordinates ⊆ canonicalNatInitialShells (Nat.sqrt R) := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    have hc := hcanonical z hz
    obtain ⟨hx, hy⟩ := coordinates_le_sqrt (hbound z hz)
    have hx' : z.re.toNat ≤ Nat.sqrt R := by omega
    have hy' : z.im.toNat ≤ Nat.sqrt R := by omega
    have hpos := hc.1
    apply mem_canonicalNatInitialShells.mpr
    exact ⟨by change 0 < z.re.toNat; omega, max_le hx' hy'⟩
  have heq : (∑ z ∈ F, 1 / (q z : ℝ)) =
      ∑ p ∈ F.image canonicalNatCoordinates, natPairInvNorm p := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro z hz
    unfold natPairInvNorm
    rw [← q_cast_canonicalNatCoordinates (hcanonical z hz)]
  rw [heq]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => natPairInvNorm_nonneg p)).trans
      (sum_canonicalNatInitialShells_invNorm_le (Nat.sqrt R))

/-- The exact logarithmic first-power reciprocal bound from the paper. -/
theorem finite_canonical_reciprocal_two_add_log_le (F : Finset GaussianInt) (R : ℕ)
    (hcanonical : ∀ z ∈ F, Canonical z) (hbound : ∀ z ∈ F, q z ≤ R) :
    (∑ z ∈ F, 1 / (q z : ℝ)) ≤ 2 + Real.log (R : ℝ) := by
  have hs := finite_canonical_reciprocal_sqrt_le F R hcanonical hbound
  by_cases hR : R = 0
  · subst R
    norm_num at hs ⊢
    linarith
  have hM : 0 < Nat.sqrt R := Nat.sqrt_pos.mpr (by omega)
  have hMr : (0 : ℝ) < (Nat.sqrt R : ℝ) := by exact_mod_cast hM
  have hsq : (Nat.sqrt R : ℝ) ^ 2 ≤ (R : ℝ) := by exact_mod_cast Nat.sqrt_le' R
  have hlog := Real.log_le_log (sq_pos_of_pos hMr) hsq
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hh := harmonic_le_one_add_log (Nat.sqrt R)
  nlinarith

theorem sum_canonicalPrimesLE_reciprocal_two_add_log_le (R : ℕ) :
    (∑ p ∈ canonicalPrimesLE R, 1 / (q p : ℝ)) ≤ 2 + Real.log (R : ℝ) := by
  apply finite_canonical_reciprocal_two_add_log_le
  · intro p hp
    exact (mem_canonicalPrimesLE.mp hp).2.1
  · intro p hp
    exact (mem_canonicalPrimesLE.mp hp).1

/-- Real cutoffs are realized by the natural norm floor. -/
noncomputable def canonicalPrimesLEReal (X : ℝ) : Finset GaussianInt :=
  canonicalPrimesLE ⌊X⌋₊

@[simp] theorem mem_canonicalPrimesLEReal {p : GaussianInt} {X : ℝ} (hX : 0 ≤ X) :
    p ∈ canonicalPrimesLEReal X ↔ (q p : ℝ) ≤ X ∧ Canonical p ∧ Prime p := by
  rw [canonicalPrimesLEReal, mem_canonicalPrimesLE, Nat.le_floor_iff hX]

theorem card_canonicalPrimesLEReal_le (X : ℝ) (hX : 1 ≤ X) :
    ((canonicalPrimesLEReal X).card : ℝ) ≤ 9 * X := by
  have hfloor : 1 ≤ ⌊X⌋₊ := (Nat.le_floor_iff (by positivity : 0 ≤ X)).mpr (by simpa using hX)
  have hc := card_canonicalPrimesLE_le ⌊X⌋₊ hfloor
  have hc' : ((canonicalPrimesLEReal X).card : ℝ) ≤ 9 * (⌊X⌋₊ : ℝ) := by
    exact_mod_cast hc
  exact hc'.trans (by nlinarith [Nat.floor_le (by positivity : 0 ≤ X)])

/-- A real half-open dyadic norm band of actual canonical primes. -/
noncomputable def canonicalPrimesBandReal (T : ℝ) : Finset GaussianInt := by
  classical
  exact (canonicalPrimesLEReal (2 * T)).filter fun p => T ≤ (q p : ℝ) ∧ (q p : ℝ) < 2 * T

@[simp] theorem mem_canonicalPrimesBandReal {p : GaussianInt} {T : ℝ} (hT : 0 ≤ T) :
    p ∈ canonicalPrimesBandReal T ↔
      Canonical p ∧ Prime p ∧ T ≤ (q p : ℝ) ∧ (q p : ℝ) < 2 * T := by
  classical
  rw [canonicalPrimesBandReal, Finset.mem_filter, mem_canonicalPrimesLEReal (by positivity)]
  constructor
  · rintro ⟨⟨_, hc, hp⟩, hL, hU⟩
    exact ⟨hc, hp, hL, hU⟩
  · rintro ⟨hc, hp, hL, hU⟩
    exact ⟨⟨hU.le, hc, hp⟩, hL, hU⟩

/-- Prime-square witnesses can always be chosen in the canonical quadrant. -/
theorem exists_canonical_prime_sq_dvd {z : GaussianInt} (hz : z ≠ 0)
    (hs : ¬ Squarefree z) :
    ∃ p : GaussianInt, Canonical p ∧ Prime p ∧ p ^ 2 ∣ z ∧
      (q p : ℝ) ≤ ‖(z : ℂ)‖ := by
  obtain ⟨p, hp, hd⟩ := exists_prime_sq_dvd hz hs
  obtain ⟨v, hc, hv, h, hq⟩ := exists_canonical_prime hp
  refine ⟨v, hc, hv, h.pow_pow.dvd_iff_dvd_left.mp hd, ?_⟩
  rw [hq]
  exact q_le_complex_norm_of_sq_dvd hz hd

/-- A bounded nonsquarefree site has a witness in the actual finite prime set. -/
theorem exists_mem_canonicalPrimesLE_sq_dvd {z : GaussianInt} (hz : z ≠ 0)
    (hs : ¬ Squarefree z) {R : ℕ} (hR : ‖(z : ℂ)‖ ≤ (R : ℝ)) :
    ∃ p ∈ canonicalPrimesLE R, p ^ 2 ∣ z := by
  obtain ⟨p, hc, hp, hd, hq⟩ := exists_canonical_prime_sq_dvd hz hs
  refine ⟨p, mem_canonicalPrimesLE.mpr ⟨?_, hc, hp⟩, hd⟩
  exact_mod_cast hq.trans hR

/-- Every finite set of prime representatives inherits the elementary population
bound from its norm cutoff. -/
theorem card_finite_canonical_primes_le (P : Finset GaussianInt) (R : ℕ) (hR : 1 ≤ R)
    (hc : ∀ p ∈ P, Canonical p) (hp : ∀ p ∈ P, Prime p)
    (hq : ∀ p ∈ P, q p ≤ R) : P.card ≤ 9 * R := by
  have hsub : P ⊆ canonicalPrimesLE R := by
    intro p hmem
    exact mem_canonicalPrimesLE.mpr ⟨hq p hmem, hc p hmem, hp p hmem⟩
  exact (Finset.card_le_card hsub).trans (card_canonicalPrimesLE_le R hR)

theorem sum_canonicalPrimesLEReal_reciprocal_two_add_log_le (X : ℝ) (hX : 1 ≤ X) :
    (∑ p ∈ canonicalPrimesLEReal X, 1 / (q p : ℝ)) ≤ 2 + Real.log X := by
  have hfloor : 1 ≤ ⌊X⌋₊ := (Nat.le_floor_iff (by positivity : 0 ≤ X)).mpr (by simpa using hX)
  have hpos : (0 : ℝ) < (⌊X⌋₊ : ℝ) := by exact_mod_cast (show 0 < ⌊X⌋₊ by omega)
  exact (sum_canonicalPrimesLE_reciprocal_two_add_log_le ⌊X⌋₊).trans
    (by linarith [Real.log_le_log hpos (Nat.floor_le (by positivity : 0 ≤ X))])

end FreshGaussian
end AxleModule15
-- END ORIGINAL MODULE FreshGaussian.PrimeCounts

-- BEGIN ORIGINAL MODULE FreshGaussian.GaussianSieve
section AxleModule16

/-!
# The Gaussian prime-support realization of the finite Selberg algebra

This file uses standard Gaussian integers and their associate classes.  The
finite prime-support model is identified with actual squarefree divisor
classes; norms and common-multiple conditions are transported explicitly.
-/

open scoped BigOperators

namespace FreshGaussian

noncomputable section

attribute [local instance] Classical.decEq

open UniqueFactorizationMonoid

abbrev GaussianClass := Associates GaussianInt

/-- The actual Gaussian class represented by a finite prime support. -/
def gaussianSupportProduct (d : Finset GaussianClass) : GaussianClass := ∏ p ∈ d, p

/-- All entries of a support are actual Gaussian prime classes. -/
def GaussianPrimeSupport (d : Finset GaussianClass) : Prop := ∀ p ∈ d, Prime p

/-- The finite prime support of an actual Gaussian class. -/
noncomputable def gaussianPrimeSupport (a : GaussianClass) : Finset GaussianClass :=
  (normalizedFactors a).toFinset

@[simp] theorem associateQ_zero : associateQ 0 = 0 := q_zero

@[simp] theorem associateQ_eq_zero {a : GaussianClass} : associateQ a = 0 ↔ a = 0 := by
  refine Quotient.inductionOn a (fun z => ?_)
  simp

/-- Divisibility of nonzero classes implies monotonicity of the integer norm. -/
theorem associateQ_le_of_dvd {a b : GaussianClass} (hb : b ≠ 0) (hab : a ∣ b) :
    associateQ a ≤ associateQ b := by
  obtain ⟨c, rfl⟩ := hab
  have hc : c ≠ 0 := right_ne_zero_of_mul hb
  have hcq : 1 ≤ associateQ c := by
    have hne : associateQ c ≠ 0 := associateQ_eq_zero.not.mpr hc
    omega
  rw [associateQ_mul]
  exact Nat.le_mul_of_pos_right _ hcq

/-- Every Gaussian prime class has integer norm at least two. -/
theorem two_le_associateQ_of_prime {p : GaussianClass} (hp : Prime p) :
    2 ≤ associateQ p := by
  obtain ⟨z, rfl⟩ := Associates.mk_surjective p
  exact two_le_q_of_prime (Associates.prime_mk.mp hp)

@[simp] theorem gaussianSupportProduct_empty : gaussianSupportProduct ∅ = 1 := by
  simp [gaussianSupportProduct]

/-- A product of genuine prime classes is nonzero. -/
theorem gaussianSupportProduct_ne_zero {d : Finset GaussianClass}
    (hd : GaussianPrimeSupport d) : gaussianSupportProduct d ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun p hp => (hd p hp).ne_zero)

/-- Normalized factorization recovers a prime support without repetitions. -/
theorem normalizedFactors_gaussianSupportProduct {d : Finset GaussianClass}
    (hd : GaussianPrimeSupport d) : normalizedFactors (gaussianSupportProduct d) = d.val := by
  simpa [gaussianSupportProduct] using
    (normalizedFactors_prod_of_prime (m := d.val) (fun p hp => hd p hp))

/-- Every genuine finite prime support gives a squarefree Gaussian class. -/
theorem gaussianSupportProduct_squarefree {d : Finset GaussianClass}
    (hd : GaussianPrimeSupport d) : Squarefree (gaussianSupportProduct d) := by
  rw [squarefree_iff_nodup_normalizedFactors (gaussianSupportProduct_ne_zero hd),
    normalizedFactors_gaussianSupportProduct hd]
  exact d.nodup

/-- Actual prime supports are recovered from their products. -/
theorem gaussianPrimeSupport_product {d : Finset GaussianClass}
    (hd : GaussianPrimeSupport d) : gaussianPrimeSupport (gaussianSupportProduct d) = d := by
  simp [gaussianPrimeSupport, normalizedFactors_gaussianSupportProduct hd]

/-- The prime support of every class consists of genuine prime classes. -/
theorem gaussianPrimeSupport_prime (a : GaussianClass) :
    GaussianPrimeSupport (gaussianPrimeSupport a) := by
  intro p hp
  exact prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)

/-- The product of the prime support of a squarefree class is the class itself. -/
theorem gaussianSupportProduct_primeSupport {a : GaussianClass} (ha : Squarefree a) :
    gaussianSupportProduct (gaussianPrimeSupport a) = a := by
  have hn := (squarefree_iff_nodup_normalizedFactors ha.ne_zero).mp ha
  have hv : (normalizedFactors a).toFinset.val = normalizedFactors a := by
    exact Multiset.dedup_eq_self.mpr hn
  change (∏ p ∈ (normalizedFactors a).toFinset, p) = a
  simpa only [Finset.prod_eq_multiset_prod, Multiset.map_id', hv] using
    (associated_iff_eq.mp (prod_normalizedFactors ha.ne_zero))

/-- Two actual squarefree support products agree exactly when their supports agree. -/
theorem gaussianSupportProduct_injective {d e : Finset GaussianClass}
    (hd : GaussianPrimeSupport d) (he : GaussianPrimeSupport e) :
    gaussianSupportProduct d = gaussianSupportProduct e ↔ d = e := by
  constructor
  · intro h
    have := congrArg gaussianPrimeSupport h
    simpa [gaussianPrimeSupport_product hd, gaussianPrimeSupport_product he] using this
  · rintro rfl
    rfl

/-- Divisibility of squarefree products is exactly containment of prime supports. -/
theorem gaussianSupportProduct_dvd_iff {d e : Finset GaussianClass}
    (hd : GaussianPrimeSupport d) (he : GaussianPrimeSupport e) :
    gaussianSupportProduct d ∣ gaussianSupportProduct e ↔ d ⊆ e := by
  rw [dvd_iff_normalizedFactors_le_normalizedFactors
    (gaussianSupportProduct_ne_zero hd) (gaussianSupportProduct_ne_zero he),
    normalizedFactors_gaussianSupportProduct hd, normalizedFactors_gaussianSupportProduct he]
  exact Finset.val_le_iff

/-- The support product has precisely the product norm used in the finite algebra. -/
theorem associateQ_gaussianSupportProduct (d : Finset GaussianClass) :
    associateQ (gaussianSupportProduct d) = ∏ p ∈ d, associateQ p := by
  exact map_prod associateQHom (fun p : GaussianClass => p) d

/-- Real norm compatibility with `supportNorm`. -/
theorem supportNorm_gaussian (d : Finset GaussianClass) :
    supportNorm (fun p => (associateQ p : ℝ)) d =
      (associateQ (gaussianSupportProduct d) : ℝ) := by
  rw [associateQ_gaussianSupportProduct]
  simp [supportNorm]

/-- Union of supports gives exactly the common-multiple divisor condition. -/
theorem gaussianSupportProduct_union_dvd_iff {d e : Finset GaussianClass}
    (hd : GaussianPrimeSupport d) (he : GaussianPrimeSupport e) (z : GaussianClass) :
    gaussianSupportProduct (d ∪ e) ∣ z ↔
      gaussianSupportProduct d ∣ z ∧ gaussianSupportProduct e ∣ z := by
  by_cases hz : z = 0
  · simp [hz]
  have hu : GaussianPrimeSupport (d ∪ e) := by
    intro p hp
    exact (Finset.mem_union.mp hp).elim (hd p) (he p)
  rw [dvd_iff_normalizedFactors_le_normalizedFactors
      (gaussianSupportProduct_ne_zero hu) hz,
    dvd_iff_normalizedFactors_le_normalizedFactors
      (gaussianSupportProduct_ne_zero hd) hz,
    dvd_iff_normalizedFactors_le_normalizedFactors
      (gaussianSupportProduct_ne_zero he) hz,
    normalizedFactors_gaussianSupportProduct hu,
    normalizedFactors_gaussianSupportProduct hd,
    normalizedFactors_gaussianSupportProduct he]
  constructor
  · intro h
    exact ⟨(Finset.val_le_iff.mpr Finset.subset_union_left).trans h,
      (Finset.val_le_iff.mpr Finset.subset_union_right).trans h⟩
  · rintro ⟨hdz, hez⟩
    exact (Multiset.le_iff_subset (d ∪ e).nodup).mpr (by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact Multiset.subset_of_le hdz hp
      · exact Multiset.subset_of_le hez hp)

/-- The norm-truncated squarefree divisor population, represented by prime supports. -/
def gaussianSieveSupports (R : ℕ) : Finset (Finset GaussianClass) :=
  (squarefreeAssociateQBall R).image gaussianPrimeSupport

/-- The support truncation contains exactly the genuine squarefree products of bounded norm. -/
@[simp] theorem mem_gaussianSieveSupports {R : ℕ} {d : Finset GaussianClass} :
    d ∈ gaussianSieveSupports R ↔
      GaussianPrimeSupport d ∧ associateQ (gaussianSupportProduct d) ≤ R := by
  constructor
  · intro hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hq, _, hs⟩ := mem_squarefreeAssociateQBall.mp ha
    exact ⟨gaussianPrimeSupport_prime a, by rwa [gaussianSupportProduct_primeSupport hs]⟩
  · rintro ⟨hd, hq⟩
    apply Finset.mem_image.mpr
    refine ⟨gaussianSupportProduct d, ?_, gaussianPrimeSupport_product hd⟩
    exact mem_squarefreeAssociateQBall.mpr
      ⟨hq, gaussianSupportProduct_ne_zero hd, gaussianSupportProduct_squarefree hd⟩

/-- Norm truncation is downward closed under actual divisor containment. -/
theorem gaussianSieveSupports_downward (R : ℕ) :
    ∀ u ∈ gaussianSieveSupports R, ∀ d, d ⊆ u → d ∈ gaussianSieveSupports R := by
  intro u hu d hdu
  obtain ⟨hup, huq⟩ := mem_gaussianSieveSupports.mp hu
  have hdp : GaussianPrimeSupport d := fun p hp => hup p (hdu hp)
  exact mem_gaussianSieveSupports.mpr ⟨hdp,
    (associateQ_le_of_dvd (gaussianSupportProduct_ne_zero hup)
      ((gaussianSupportProduct_dvd_iff hdp hup).mpr hdu)).trans huq⟩

/-- The empty support is present as soon as the norm cutoff includes one. -/
theorem empty_mem_gaussianSieveSupports {R : ℕ} (hR : 1 ≤ R) :
    ∅ ∈ gaussianSieveSupports R := by
  simp only [mem_gaussianSieveSupports, gaussianSupportProduct_empty, associateQ_one]
  exact ⟨by simp [GaussianPrimeSupport], hR⟩

/-- All prime norms in the sieve family are strictly greater than one. -/
theorem gaussianSieveSupports_prime_norms (R : ℕ) :
    ∀ d ∈ gaussianSieveSupports R, ∀ p ∈ d, 1 < (associateQ p : ℝ) := by
  intro d hd p hp
  have hq := two_le_associateQ_of_prime ((mem_gaussianSieveSupports.mp hd).1 p hp)
  exact_mod_cast (show 1 < associateQ p by omega)

/-- The actual support family has the same finite cardinality as the squarefree class population. -/
theorem card_gaussianSieveSupports (R : ℕ) :
    (gaussianSieveSupports R).card = (squarefreeAssociateQBall R).card := by
  apply Finset.card_image_iff.mpr
  intro a ha b hb hab
  have hsa := (mem_squarefreeAssociateQBall.mp ha).2.2
  have hsb := (mem_squarefreeAssociateQBall.mp hb).2.2
  have h := congrArg gaussianSupportProduct hab
  simpa only [gaussianSupportProduct_primeSupport hsa,
    gaussianSupportProduct_primeSupport hsb] using h

/-- The containing square gives the required linear bound on the sieve support size. -/
theorem card_gaussianSieveSupports_le (R : ℕ) (hR : 1 ≤ R) :
    (gaussianSieveSupports R).card ≤ 9 * R := by
  rw [card_gaussianSieveSupports]
  exact card_squarefreeAssociateQBall_le R hR

/-- The Gaussian Selberg denominator, with all divisors and norms now concrete. -/
def gaussianSelbergG (R : ℕ) : ℝ :=
  ∑ r ∈ gaussianSieveSupports R, (supportPhi (fun p => (associateQ p : ℝ)) r)⁻¹

/-- The denominator is positive for every nontrivial norm cutoff. -/
theorem gaussianSelbergG_pos {R : ℕ} (hR : 1 ≤ R) : 0 < gaussianSelbergG R := by
  exact support_normalizing_sum_pos _ _
    ⟨∅, empty_mem_gaussianSieveSupports hR⟩ (gaussianSieveSupports_prime_norms R)

/-- Actual Gaussian norm truncation satisfies the exact Selberg quadratic identity. -/
theorem gaussian_selberg_quadratic_value {R : ℕ} (hR : 1 ≤ R) :
    let N : GaussianClass → ℝ := fun p => (associateQ p : ℝ)
    let D := gaussianSieveSupports R
    let y := fun r => (-1 : ℝ) ^ r.card / (supportPhi N r * gaussianSelbergG R)
    (∑ d ∈ D, ∑ e ∈ D,
      supportSelbergWeight N D y d * supportSelbergWeight N D y e /
        (associateQ (gaussianSupportProduct (d ∪ e)) : ℝ)) = 1 / gaussianSelbergG R := by
  dsimp only
  simp_rw [← supportNorm_gaussian]
  exact support_optimal_quadratic_value_of_prime_norms _ _
    ⟨∅, empty_mem_gaussianSieveSupports hR⟩
    (gaussianSieveSupports_downward R) (gaussianSieveSupports_prime_norms R)

end

end FreshGaussian
end AxleModule16
-- END ORIGINAL MODULE FreshGaussian.GaussianSieve

-- BEGIN ORIGINAL MODULE FreshGaussian.GaussianSieveDenominator
section AxleModule17

/-!
A lower bound for the Gaussian Selberg denominator.  A finite square-times-
squarefree decomposition replaces the infinite Euler-product comparison: the
square factor has uniformly bounded reciprocal norm mass by the elementary
three-quarters budget.
-/

open scoped BigOperators

namespace FreshGaussian

noncomputable section

attribute [local instance] Classical.decEq Classical.propDecidable

/-- Every nonzero Gaussian class has a canonical representative. -/
theorem exists_canonical_mk {a : GaussianClass} (ha : a ≠ 0) :
    ∃ z : GaussianInt, Canonical z ∧ Associates.mk z = a := by
  obtain ⟨w, rfl⟩ := Associates.mk_surjective a
  have hw : w ≠ 0 := by simpa using ha
  obtain ⟨z, hz, hwz⟩ := exists_canonical_associate hw
  exact ⟨z, hz, Associates.mk_eq_mk_iff_associated.mpr hwz.symm⟩

/-- The unique canonical representative, with zero fixed. -/
def canonicalClassRep (a : GaussianClass) : GaussianInt :=
  if ha : a ≠ 0 then Classical.choose (exists_canonical_mk ha) else 0

theorem canonicalClassRep_canonical {a : GaussianClass} (ha : a ≠ 0) :
    Canonical (canonicalClassRep a) := by
  simp only [canonicalClassRep, dite_eq_left ha]
  exact (Classical.choose_spec (exists_canonical_mk ha)).1

theorem mk_canonicalClassRep {a : GaussianClass} (ha : a ≠ 0) :
    Associates.mk (canonicalClassRep a) = a := by
  simp only [canonicalClassRep, dite_eq_left ha]
  exact (Classical.choose_spec (exists_canonical_mk ha)).2

theorem q_canonicalClassRep {a : GaussianClass} (ha : a ≠ 0) :
    q (canonicalClassRep a) = associateQ a := by
  rw [← associateQ_mk, mk_canonicalClassRep ha]

/-- The full finite nonunit reciprocal-square budget on actual classes. -/
theorem finite_associate_nonunit_reciprocal_budget (F : Finset GaussianClass)
    (hzero : ∀ a ∈ F, a ≠ 0) (hone : ∀ a ∈ F, a ≠ 1) :
    (∑ a ∈ F, 1 / (associateQ a : ℝ) ^ 2) ≤ (3 / 4 : ℝ) := by
  have hinj : Set.InjOn canonicalClassRep (F : Set GaussianClass) := by
    intro a ha b hb hab
    have h := congrArg Associates.mk hab
    simpa [mk_canonicalClassRep (hzero a ha), mk_canonicalClassRep (hzero b hb)] using h
  have hsum : (∑ a ∈ F, 1 / (associateQ a : ℝ) ^ 2) =
      ∑ z ∈ F.image canonicalClassRep, 1 / (q z : ℝ) ^ 2 := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl (fun a ha => by rw [q_canonicalClassRep (hzero a ha)])
  rw [hsum]
  apply finite_canonical_nonunit_reciprocal_budget
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact canonicalClassRep_canonical (hzero a ha)
  · intro z hz hu
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    apply hone a ha
    rw [← mk_canonicalClassRep (hzero a ha)]
    exact Associates.mk_eq_one.mpr hu

/-- Including the unit adds exactly one to the uniform reciprocal-square budget. -/
theorem finite_associate_reciprocal_square_le (F : Finset GaussianClass)
    (hzero : ∀ a ∈ F, a ≠ 0) :
    (∑ a ∈ F, 1 / (associateQ a : ℝ) ^ 2) ≤ (7 / 4 : ℝ) := by
  have htail := finite_associate_nonunit_reciprocal_budget (F.erase 1)
    (fun a ha => hzero a (Finset.mem_of_mem_erase ha))
    (fun a ha => (Finset.mem_erase.mp ha).1)
  by_cases h1 : (1 : GaussianClass) ∈ F
  · rw [← Finset.sum_erase_add _ _ h1]
    simp only [associateQ_one, Nat.cast_one, one_pow, div_one]
    linarith
  · have hf : F.erase 1 = F := Finset.erase_eq_of_notMem h1
    rw [hf] at htail
    linarith

/-- The finite population of nonzero Gaussian associate classes. -/
def nonzeroAssociateQBall (R : ℕ) : Finset GaussianClass := (associateQBall R).erase 0

@[simp] theorem mem_nonzeroAssociateQBall {a : GaussianClass} {R : ℕ} :
    a ∈ nonzeroAssociateQBall R ↔ a ≠ 0 ∧ associateQ a ≤ R := by
  simp [nonzeroAssociateQBall]

/-- Choose the square factor in the standard square-times-squarefree decomposition. -/
def gaussianSquarePart (a : GaussianClass) : GaussianClass :=
  Classical.choose (exists_sq_mul_squarefree a)

/-- Choose the squarefree factor in the same decomposition. -/
def gaussianSquarefreePart (a : GaussianClass) : GaussianClass :=
  Classical.choose (Classical.choose_spec (exists_sq_mul_squarefree a))

theorem gaussianSquareParts_spec (a : GaussianClass) :
    gaussianSquarePart a ^ 2 * gaussianSquarefreePart a = a ∧
      Squarefree (gaussianSquarefreePart a) :=
  Classical.choose_spec (Classical.choose_spec (exists_sq_mul_squarefree a))

/-- The factor-pair assignment is injective, because its product is the original class. -/
theorem gaussianSquareParts_injective : Function.Injective
    (fun a => (gaussianSquarePart a, gaussianSquarefreePart a)) := by
  intro a b hab
  calc
    a = gaussianSquarePart a ^ 2 * gaussianSquarefreePart a := (gaussianSquareParts_spec a).1.symm
    _ = gaussianSquarePart b ^ 2 * gaussianSquarefreePart b := by
      have he : gaussianSquarePart a = gaussianSquarePart b := congrArg Prod.fst hab
      have hr : gaussianSquarefreePart a = gaussianSquarefreePart b := congrArg Prod.snd hab
      rw [he, hr]
    _ = b := (gaussianSquareParts_spec b).1

/-- Both selected factors stay below the original norm cutoff. -/
theorem gaussianSquareParts_mem {a : GaussianClass} {R : ℕ}
    (ha : a ∈ nonzeroAssociateQBall R) :
    (gaussianSquarePart a, gaussianSquarefreePart a) ∈
      nonzeroAssociateQBall R ×ˢ squarefreeAssociateQBall R := by
  obtain ⟨ha0, haq⟩ := mem_nonzeroAssociateQBall.mp ha
  obtain ⟨heq, hsf⟩ := gaussianSquareParts_spec a
  have he0 : gaussianSquarePart a ≠ 0 := by
    intro h
    simp [h] at heq
    exact ha0 heq.symm
  have hd0 : gaussianSquarefreePart a ≠ 0 := hsf.ne_zero
  have hedvd : gaussianSquarePart a ∣ a := by
    refine ⟨gaussianSquarePart a * gaussianSquarefreePart a, ?_⟩
    calc
      a = gaussianSquarePart a ^ 2 * gaussianSquarefreePart a := heq.symm
      _ = gaussianSquarePart a * (gaussianSquarePart a * gaussianSquarefreePart a) := by
        rw [pow_two, mul_assoc]
  have hddvd : gaussianSquarefreePart a ∣ a := by
    refine ⟨gaussianSquarePart a ^ 2, ?_⟩
    exact heq.symm.trans (mul_comm _ _)
  exact Finset.mem_product.mpr
    ⟨mem_nonzeroAssociateQBall.mpr ⟨he0, (associateQ_le_of_dvd ha0 hedvd).trans haq⟩,
      mem_squarefreeAssociateQBall.mpr
        ⟨(associateQ_le_of_dvd ha0 hddvd).trans haq, hd0, hsf⟩⟩

@[simp] theorem associateQ_pow (a : GaussianClass) (n : ℕ) :
    associateQ (a ^ n) = associateQ a ^ n := map_pow associateQHom a n

/-- The selected factors split the reciprocal norm exactly. -/
theorem reciprocal_gaussianSquareParts (a : GaussianClass) :
    1 / (associateQ a : ℝ) =
      (1 / (associateQ (gaussianSquarePart a) : ℝ) ^ 2) *
        (1 / (associateQ (gaussianSquarefreePart a) : ℝ)) := by
  conv_lhs => rw [← (gaussianSquareParts_spec a).1]
  rw [associateQ_mul, associateQ_pow, Nat.cast_mul, Nat.cast_pow, one_div_mul_one_div]

/-- Summing the square decomposition gives a genuine finite Gaussian lower bound.
No prime-density or Euler-product result is assumed. -/
theorem gaussian_harmonic_le_squarefree_reciprocal (R : ℕ) :
    (∑ a ∈ nonzeroAssociateQBall R, 1 / (associateQ a : ℝ)) ≤
      (7 / 4 : ℝ) * ∑ r ∈ squarefreeAssociateQBall R, 1 / (associateQ r : ℝ) := by
  let f := fun a => (gaussianSquarePart a, gaussianSquarefreePart a)
  let w : GaussianClass × GaussianClass → ℝ := fun x =>
    (1 / (associateQ x.1 : ℝ) ^ 2) * (1 / (associateQ x.2 : ℝ))
  have hinj : Set.InjOn f (nonzeroAssociateQBall R : Set GaussianClass) :=
    gaussianSquareParts_injective.injOn
  have hsub : (nonzeroAssociateQBall R).image f ⊆
      nonzeroAssociateQBall R ×ˢ squarefreeAssociateQBall R := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact gaussianSquareParts_mem ha
  calc
    _ = ∑ x ∈ (nonzeroAssociateQBall R).image f, w x := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl (fun a _ => reciprocal_gaussianSquareParts a)
    _ ≤ ∑ x ∈ nonzeroAssociateQBall R ×ˢ squarefreeAssociateQBall R, w x := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by dsimp [w]; positivity)
    _ = (∑ a ∈ nonzeroAssociateQBall R, 1 / (associateQ a : ℝ) ^ 2) *
        ∑ r ∈ squarefreeAssociateQBall R, 1 / (associateQ r : ℝ) := by
      rw [Finset.sum_product]
      simp only [w, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right
        (finite_associate_reciprocal_square_le _
          (fun a ha => (mem_nonzeroAssociateQBall.mp ha).1))
      exact Finset.sum_nonneg (fun _ _ => by positivity)

/-- Euler factors are smaller than the corresponding prime norms. -/
theorem supportPhi_le_supportNorm {d : Finset GaussianClass}
    (hd : GaussianPrimeSupport d) :
    supportPhi (fun p => (associateQ p : ℝ)) d ≤
      supportNorm (fun p => (associateQ p : ℝ)) d := by
  apply Finset.prod_le_prod₀
  · intro p hp
    have h := two_le_associateQ_of_prime (hd p hp)
    have : (1 : ℝ) ≤ (associateQ p : ℝ) := by exact_mod_cast (show 1 ≤ associateQ p by omega)
    linarith
  · intro p _
    linarith

/-- The squarefree reciprocal norm sum is bounded by the concrete Selberg denominator. -/
theorem squarefree_reciprocal_le_gaussianSelbergG (R : ℕ) :
    (∑ a ∈ squarefreeAssociateQBall R, 1 / (associateQ a : ℝ)) ≤ gaussianSelbergG R := by
  have hinj : Set.InjOn gaussianPrimeSupport (squarefreeAssociateQBall R : Set GaussianClass) := by
    intro a ha b hb hab
    have hsa := (mem_squarefreeAssociateQBall.mp ha).2.2
    have hsb := (mem_squarefreeAssociateQBall.mp hb).2.2
    have h := congrArg gaussianSupportProduct hab
    simpa only [gaussianSupportProduct_primeSupport hsa,
      gaussianSupportProduct_primeSupport hsb] using h
  unfold gaussianSelbergG gaussianSieveSupports
  rw [Finset.sum_image hinj]
  apply Finset.sum_le_sum
  intro a ha
  have hsa := (mem_squarefreeAssociateQBall.mp ha).2.2
  have hp := gaussianPrimeSupport_prime a
  have hpos : 0 < supportPhi (fun p => (associateQ p : ℝ)) (gaussianPrimeSupport a) := by
    apply support_phi_pos
    intro p hpa
    have hq := two_le_associateQ_of_prime (hp p hpa)
    exact_mod_cast (show 1 < associateQ p by omega)
  rw [← one_div]
  apply one_div_le_one_div_of_le hpos
  calc
    _ ≤ supportNorm (fun p => (associateQ p : ℝ)) (gaussianPrimeSupport a) :=
      supportPhi_le_supportNorm hp
    _ = (associateQ a : ℝ) := by
      rw [supportNorm_gaussian, gaussianSupportProduct_primeSupport hsa]

/-- The finite full Gaussian harmonic sum is controlled by the Selberg denominator. -/
theorem gaussian_harmonic_le_selbergG (R : ℕ) :
    (∑ a ∈ nonzeroAssociateQBall R, 1 / (associateQ a : ℝ)) ≤
      (7 / 4 : ℝ) * gaussianSelbergG R := by
  exact (gaussian_harmonic_le_squarefree_reciprocal R).trans
    (mul_le_mul_of_nonneg_left (squarefree_reciprocal_le_gaussianSelbergG R) (by norm_num))

/-- Canonical representatives inject into the full nonzero associate population. -/
theorem canonical_harmonic_le_associate_harmonic (R : ℕ) :
    (∑ z ∈ canonicalQBall R, 1 / (q z : ℝ)) ≤
      ∑ a ∈ nonzeroAssociateQBall R, 1 / (associateQ a : ℝ) := by
  have hinj : Set.InjOn Associates.mk (canonicalQBall R : Set GaussianInt) := by
    intro z hz w hw hzw
    exact canonical_eq_of_associated (mem_canonicalQBall.mp hz).2
      (mem_canonicalQBall.mp hw).2 (Associates.mk_eq_mk_iff_associated.mp hzw)
  have hsub : (canonicalQBall R).image Associates.mk ⊆ nonzeroAssociateQBall R := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hzq, hzc⟩ := mem_canonicalQBall.mp hz
    exact mem_nonzeroAssociateQBall.mpr ⟨by simpa using hzc.ne_zero, hzq⟩
  calc
    _ = ∑ a ∈ (canonicalQBall R).image Associates.mk, 1 / (associateQ a : ℝ) := by
      rw [Finset.sum_image hinj]
      rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-- The concrete Selberg denominator dominates a fixed positive multiple of every available shell harmonic sum. -/
theorem harmonic_le_gaussianSelbergG (M R : ℕ) (hMR : 2 * M ^ 2 ≤ R) :
    (4 / 7 : ℝ) * (harmonic M : ℝ) ≤ gaussianSelbergG R := by
  have h := (harmonic_le_sum_canonicalQBall_reciprocal M R hMR).trans
    ((canonical_harmonic_le_associate_harmonic R).trans (gaussian_harmonic_le_selbergG R))
  linarith

/-- A finite logarithmic lower bound, with arbitrary shell cutoff. -/
theorem log_shell_le_gaussianSelbergG (M R : ℕ) (hMR : 2 * M ^ 2 ≤ R) :
    (4 / 7 : ℝ) * Real.log (M + 1 : ℕ) ≤ gaussianSelbergG R := by
  exact (mul_le_mul_of_nonneg_left (log_add_one_le_harmonic M) (by norm_num)).trans
    (harmonic_le_gaussianSelbergG M R hMR)

/-- The shell cutoff supplies the logarithmic denominator required by the angular sieve. -/
theorem log_le_gaussianSelbergG (R : ℕ) (hR : 4 ≤ R) :
    (1 / 7 : ℝ) * Real.log R ≤ gaussianSelbergG R := by
  let M := Nat.sqrt (R / 2)
  have hMR : 2 * M ^ 2 ≤ R := by
    have hs : M ^ 2 ≤ R / 2 := Nat.sqrt_le' _
    exact (Nat.mul_le_mul_left 2 hs).trans (Nat.mul_div_le R 2)
  have hupper : R < 2 * (M + 1) ^ 2 := by
    have hs : R / 2 < (M + 1) ^ 2 := Nat.lt_succ_sqrt' _
    have := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).mp hs
    simpa [Nat.mul_comm] using this
  have hlog : Real.log (R : ℝ) ≤ Real.log 2 + 2 * Real.log (M + 1 : ℕ) := by
    have hpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
    have hbound : (R : ℝ) ≤ 2 * (M + 1 : ℕ) ^ 2 := by exact_mod_cast hupper.le
    have h := Real.log_le_log hpos hbound
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
    exact h
  have hlog2 : 2 * Real.log 2 ≤ Real.log (R : ℝ) := by
    have h : Real.log (4 : ℝ) ≤ Real.log (R : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hR)
    have heq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rwa [heq] at h
  have hden := log_shell_le_gaussianSelbergG M R hMR
  linarith

end

end FreshGaussian
end AxleModule17
-- END ORIGINAL MODULE FreshGaussian.GaussianSieveDenominator

-- BEGIN ORIGINAL MODULE FreshGaussian.SieveWeights
section AxleModule18

namespace FreshGaussian

open scoped BigOperators

section Weights

variable {π : Type*} [DecidableEq π]

/-- Reciprocal Euler mass above a fixed squarefree support. -/
noncomputable def upperSupportMass (N : π → ℝ)
    (D : Finset (Finset π)) (r : Finset π) : ℝ :=
  ∑ u ∈ D.filter (fun u => r ⊆ u), (supportPhi N u)⁻¹

theorem upperSupportMass_nonneg (N : π → ℝ) (D : Finset (Finset π))
    (hN : ∀ u ∈ D, ∀ p ∈ u, 1 < N p) (r : Finset π) :
    0 ≤ upperSupportMass N D r := by
  apply Finset.sum_nonneg
  intro u hu
  exact inv_nonneg.mpr (support_phi_pos N u (hN u (Finset.mem_filter.mp hu).1)).le

/-- Deleting one required prime from a downward-closed family increases its
reciprocal mass by at least that prime's norm. -/
theorem upperSupportMass_insert_le (N : π → ℝ) (D : Finset (Finset π))
    (hclosed : ∀ u ∈ D, ∀ d, d ⊆ u → d ∈ D)
    (hN : ∀ u ∈ D, ∀ p ∈ u, 1 < N p)
    (r : Finset π) (p : π) (hpr : p ∉ r) :
    N p * upperSupportMass N D (insert p r) ≤ upperSupportMass N D r := by
  classical
  let U := D.filter (fun u => r ⊆ u)
  let A := U.filter (fun u => p ∈ u)
  let B := U.filter (fun u => p ∉ u)
  let w := fun u => (supportPhi N u)⁻¹
  have hA : A = D.filter (fun u => insert p r ⊆ u) := by
    ext u
    simp only [A, U, Finset.mem_filter, Finset.insert_subset_iff]
    tauto
  have hAD : ∀ u ∈ A, u ∈ D := by
    intro u hu
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
  have herase : ∀ u ∈ A, u.erase p ∈ B := by
    intro u hu
    obtain ⟨huU, _⟩ := Finset.mem_filter.mp hu
    obtain ⟨huD, hru⟩ := Finset.mem_filter.mp huU
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨hclosed u huD _ (Finset.erase_subset _ _), ?_⟩,
      Finset.notMem_erase _ _⟩
    intro a ha
    exact Finset.mem_erase.mpr ⟨fun hap => hpr (hap ▸ ha), hru ha⟩
  have hinj : Set.InjOn (fun u : Finset π => u.erase p) A := by
    intro u hu v hv huv
    have hpU := (Finset.mem_filter.mp hu).2
    have hpV := (Finset.mem_filter.mp hv).2
    calc
      u = insert p (u.erase p) := (Finset.insert_erase hpU).symm
      _ = insert p (v.erase p) := congrArg (fun s => insert p s) huv
      _ = v := Finset.insert_erase hpV
  have hsubset : A.image (fun u => u.erase p) ⊆ B := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact herase v hv
  have hweight : ∀ u ∈ A, w (u.erase p) = (N p - 1) * w u := by
    intro u hu
    have hpU := (Finset.mem_filter.mp hu).2
    have hprod : supportPhi N (u.erase p) * (N p - 1) = supportPhi N u :=
      Finset.prod_erase_mul _ _ hpU
    have hu0 := (support_phi_pos N u (hN u (hAD u hu))).ne'
    have he0 := (support_phi_pos N (u.erase p)
      (fun a ha => hN u (hAD u hu) a ((Finset.mem_erase.mp ha).2))).ne'
    dsimp only [w]
    field_simp
    exact hprod.symm
  have hmass : (N p - 1) * (∑ u ∈ A, w u) ≤ ∑ u ∈ B, w u := by
    calc
      _ = ∑ u ∈ A, w (u.erase p) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun u hu => (hweight u hu).symm)
      _ = ∑ u ∈ A.image (fun u => u.erase p), w u := by
        symm
        exact Finset.sum_image hinj
      _ ≤ ∑ u ∈ B, w u := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
        intro u hu _
        obtain ⟨huU, _⟩ := Finset.mem_filter.mp hu
        have huD := (Finset.mem_filter.mp huU).1
        exact inv_nonneg.mpr (support_phi_pos N u (hN u huD)).le
  have hsplit : (∑ u ∈ A, w u) + (∑ u ∈ B, w u) = upperSupportMass N D r := by
    change (∑ u ∈ U.filter (fun u => p ∈ u), w u) +
      (∑ u ∈ U.filter (fun u => p ∉ u), w u) = ∑ u ∈ U, w u
    have hsplit_generic (s : Finset (Finset π)) :
        (∑ u ∈ s.filter (fun u => p ∈ u), w u) +
          (∑ u ∈ s.filter (fun u => p ∉ u), w u) = ∑ u ∈ s, w u := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hp : p ∈ u <;> simp [hp]
    exact hsplit_generic U
  have hmA : (∑ u ∈ A, w u) = upperSupportMass N D (insert p r) := by
    rw [hA]
    rfl
  rw [← hmA, ← hsplit]
  nlinarith

/-- Iterating prime deletion gives the mass inequality behind the bound on
the Selberg coefficients. This is valid for every downward-closed family. -/
theorem support_norm_mul_upperMass_le (N : π → ℝ) (D : Finset (Finset π))
    (hclosed : ∀ u ∈ D, ∀ d, d ⊆ u → d ∈ D)
    (hN : ∀ u ∈ D, ∀ p ∈ u, 1 < N p) (d : Finset π)
    (hd : d ∈ D) :
    supportNorm N d * upperSupportMass N D d ≤ ∑ u ∈ D, (supportPhi N u)⁻¹ := by
  classical
  induction d using Finset.induction_on with
  | empty => simp [supportNorm, upperSupportMass]
  | @insert p d hp ih =>
      have hdD := hclosed _ hd d (Finset.subset_insert _ _)
      have hnorm := (support_norm_pos N d
        (fun a ha => lt_trans zero_lt_one (hN d hdD a ha))).le
      have hstep := mul_le_mul_of_nonneg_left
        (upperSupportMass_insert_le N D hclosed hN d p hp) hnorm
      have hih := ih hdD
      change (∏ a ∈ insert p d, N a) * upperSupportMass N D (insert p d) ≤ _
      rw [Finset.prod_insert hp]
      dsimp only [supportNorm] at hstep hih
      nlinarith

theorem supportMobius_abs (d u : Finset π) :
    |supportMobius d u| = if d ⊆ u then 1 else 0 := by
  by_cases h : d ⊆ u <;> simp [supportMobius, h, abs_pow]

/-- The normalized finite Selberg coefficients are bounded by one. This
discharges the weight hypothesis in the finite counting error estimate. -/
theorem support_optimal_weight_abs_le_one (N : π → ℝ) (D : Finset (Finset π))
    (hclosed : ∀ u ∈ D, ∀ d, d ⊆ u → d ∈ D)
    (hN : ∀ u ∈ D, ∀ p ∈ u, 1 < N p) {d : Finset π} (hd : d ∈ D) :
    let G := ∑ u ∈ D, (supportPhi N u)⁻¹
    let y := fun u => (-1 : ℝ) ^ u.card / (supportPhi N u * G)
    |supportSelbergWeight N D y d| ≤ 1 := by
  classical
  let G := ∑ u ∈ D, (supportPhi N u)⁻¹
  let y := fun u : Finset π => (-1 : ℝ) ^ u.card / (supportPhi N u * G)
  have hG : 0 < G := support_normalizing_sum_pos N D ⟨d, hd⟩ hN
  have hnorm : 0 ≤ supportNorm N d :=
    (support_norm_pos N d (fun p hp => lt_trans zero_lt_one (hN d hd p hp))).le
  change |supportSelbergWeight N D y d| ≤ 1
  have hsum : |∑ u ∈ D, supportMobius d u * y u| ≤ upperSupportMass N D d / G := by
    calc
      _ ≤ ∑ u ∈ D, |supportMobius d u * y u| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u ∈ D, if d ⊆ u then (supportPhi N u)⁻¹ / G else 0 := by
        apply Finset.sum_congr rfl
        intro u hu
        have hphi : 0 < supportPhi N u := support_phi_pos N u (hN u hu)
        rw [abs_mul, supportMobius_abs]
        by_cases hdu : d ⊆ u
        · simp only [hdu, ite_true, one_mul, y, abs_div, abs_pow, abs_neg,
            abs_one, one_pow, abs_mul, abs_of_pos hphi, abs_of_pos hG]
          field_simp
        · simp [hdu]
      _ = upperSupportMass N D d / G := by
        rw [upperSupportMass, Finset.sum_div, Finset.sum_filter]
  calc
    |supportSelbergWeight N D y d| =
        supportNorm N d * |∑ u ∈ D, supportMobius d u * y u| := by
      rw [supportSelbergWeight, abs_mul, abs_of_nonneg hnorm]
    _ ≤ supportNorm N d * (upperSupportMass N D d / G) :=
      mul_le_mul_of_nonneg_left hsum hnorm
    _ = (supportNorm N d * upperSupportMass N D d) / G := by ring
    _ ≤ G / G := div_le_div_of_nonneg_right
      (support_norm_mul_upperMass_le N D hclosed hN d hd) hG.le
    _ = 1 := div_self hG.ne'

end Weights

end FreshGaussian
end AxleModule18
-- END ORIGINAL MODULE FreshGaussian.SieveWeights

-- BEGIN ORIGINAL MODULE FreshGaussian.GaussianSieveUpper
section AxleModule19

/-!
# The actual finite Gaussian Selberg upper sieve

All arithmetic inputs are discharged for Gaussian integers.  The only input
is a lattice-point count for the concrete finite population; the lattice
geometry module supplies that estimate for enclosing rectangles.
-/

open scoped BigOperators

namespace FreshGaussian

noncomputable section

attribute [local instance] Classical.decEq Classical.propDecidable

/-- The normalized transform used by the actual Gaussian sieve. -/
def gaussianSelbergY (R : ℕ) (d : Finset GaussianClass) : ℝ :=
  (-1 : ℝ) ^ d.card /
    (supportPhi (fun p => (associateQ p : ℝ)) d * gaussianSelbergG R)

/-- The explicit Gaussian Selberg weights, defined by finite divisor inversion. -/
def gaussianSelbergWeight (R : ℕ) (d : Finset GaussianClass) : ℝ :=
  supportSelbergWeight (fun p => (associateQ p : ℝ))
    (gaussianSieveSupports R) (gaussianSelbergY R) d

theorem gaussianSelbergWeight_empty {R : ℕ} (hR : 1 ≤ R) :
    gaussianSelbergWeight R ∅ = 1 := by
  exact support_optimal_unit_weight _ _ (ne_of_gt (gaussianSelbergG_pos hR))

/-- The bound on every explicit Gaussian sieve coefficient is proved, not assumed. -/
theorem gaussianSelbergWeight_abs_le_one {R : ℕ} {d : Finset GaussianClass}
    (hd : d ∈ gaussianSieveSupports R) : |gaussianSelbergWeight R d| ≤ 1 := by
  exact support_optimal_weight_abs_le_one _ _ (gaussianSieveSupports_downward R)
    (gaussianSieveSupports_prime_norms R) hd

/-- A prime above the cutoff has only the empty supported prime divisor. -/
theorem gaussian_prime_support_divisor_eq_empty {R : ℕ} {d : Finset GaussianClass}
    (hd : d ∈ gaussianSieveSupports R) {p : GaussianInt} (hp : Prime p)
    (hpR : R < q p) (hdp : gaussianSupportProduct d ∣ Associates.mk p) : d = ∅ := by
  obtain ⟨hdprime, hdq⟩ := mem_gaussianSieveSupports.mp hd
  have hpc : Prime (Associates.mk p) := Associates.prime_mk.mpr hp
  rcases hpc.irreducible.dvd_iff.mp hdp with hu | ha
  · have heq : gaussianSupportProduct d = gaussianSupportProduct ∅ := by
      rw [gaussianSupportProduct_empty]
      exact (Associates.isUnit_iff_eq_one _).mp hu
    exact (gaussianSupportProduct_injective hdprime (by simp [GaussianPrimeSupport])).mp heq
  · have heq : Associates.mk p = gaussianSupportProduct d := associated_iff_eq.mp ha
    have hnorm : q p ≤ R := by
      rw [← associateQ_mk, heq]
      exact hdq
    omega

/-- The divisor-weight sum at every prime above the truncation is exactly one. -/
theorem gaussian_prime_selberg_divisor_sum {R : ℕ} (hR : 1 ≤ R)
    {p : GaussianInt} (hp : Prime p) (hpR : R < q p) :
    (∑ d ∈ gaussianSieveSupports R,
      if gaussianSupportProduct d ∣ Associates.mk p then gaussianSelbergWeight R d else 0) = 1 := by
  rw [Finset.sum_eq_single ∅]
  · simp [gaussianSelbergWeight_empty hR]
  · intro d hd hdne
    have hndvd : ¬ gaussianSupportProduct d ∣ Associates.mk p :=
      fun h => hdne (gaussian_prime_support_divisor_eq_empty hd hp hpR h)
    simp [hndvd]
  · intro h
    exact (h (empty_mem_gaussianSieveSupports hR)).elim

/-- The only geometric input needed by the sieve is a uniform count of Gaussian multiples. -/
theorem gaussian_selberg_upper_bound
    (S Ω : Finset GaussianInt) (R : ℕ) (hR : 1 ≤ R) (X E : ℝ)
    (hSΩ : S ⊆ Ω) (hprime : ∀ p ∈ S, Prime p) (hcut : ∀ p ∈ S, R < q p)
    (hcount : ∀ m : GaussianInt, m ≠ 0 →
      |((Ω.filter fun z => m ∣ z).card : ℝ) - X / (q m : ℝ)| ≤ E) :
    (S.card : ℝ) ≤ X / gaussianSelbergG R +
      ((gaussianSieveSupports R).card : ℝ) ^ 2 * E := by
  let N : GaussianClass → ℝ := fun p => (associateQ p : ℝ)
  let D := gaussianSieveSupports R
  have hnorm : ∀ d ∈ D, supportNorm N d ≠ 0 := by
    intro d hd
    exact ne_of_gt (support_norm_pos N d (fun p hp =>
      lt_trans zero_lt_one (gaussianSieveSupports_prime_norms R d hd p hp)))
  have hpaircount : ∀ d ∈ D, ∀ e ∈ D,
      |((Ω.filter fun z => gaussianSupportProduct d ∣ Associates.mk z ∧
          gaussianSupportProduct e ∣ Associates.mk z).card : ℝ) -
        X / supportNorm N (d ∪ e)| ≤ E := by
    intro d hd e he
    have hdp := (mem_gaussianSieveSupports.mp hd).1
    have hep := (mem_gaussianSieveSupports.mp he).1
    have hup : GaussianPrimeSupport (d ∪ e) := by
      intro p hp
      exact (Finset.mem_union.mp hp).elim (hdp p) (hep p)
    have hu0 := gaussianSupportProduct_ne_zero hup
    let m := canonicalClassRep (gaussianSupportProduct (d ∪ e))
    have hm0 : m ≠ 0 := (canonicalClassRep_canonical hu0).ne_zero
    have hmk : Associates.mk m = gaussianSupportProduct (d ∪ e) := mk_canonicalClassRep hu0
    have hf : (Ω.filter fun z => gaussianSupportProduct d ∣ Associates.mk z ∧
        gaussianSupportProduct e ∣ Associates.mk z) = (Ω.filter fun z => m ∣ z) := by
      ext z
      simp only [Finset.mem_filter]
      rw [← gaussianSupportProduct_union_dvd_iff hdp hep, ← hmk, Associates.mk_dvd_mk]
    rw [hf]
    have hq : supportNorm N (d ∪ e) = (q m : ℝ) := by
      rw [supportNorm_gaussian, ← hmk, associateQ_mk]
    rw [hq]
    exact hcount m hm0
  have hbound := finite_selberg_upper_bound S Ω D D hSΩ
    (fun d z => gaussianSupportProduct d ∣ Associates.mk z)
    (gaussianSelbergWeight R) (supportPhi N) (supportIncidence N)
    (fun d e => supportNorm N (d ∪ e)) (gaussianSelbergY R) X E
    (fun p hp => gaussian_prime_selberg_divisor_sum hR (hprime p hp) (hcut p hp))
    (fun d hd => gaussianSelbergWeight_abs_le_one hd) hpaircount
    (fun d hd e he => support_closed_lcm_kernel N D (gaussianSieveSupports_downward R) hnorm hd he)
    (fun r hr => support_selberg_weight_transform N D
      (gaussianSieveSupports_downward R) hnorm (gaussianSelbergY R) hr)
  have hdiagonal : (∑ r ∈ D, supportPhi N r * gaussianSelbergY R r ^ 2) =
      1 / gaussianSelbergG R := by
    apply selberg_normalized_diagonal D (supportPhi N) (fun r => (-1 : ℝ) ^ r.card)
    · intro r hr
      exact ne_of_gt (support_phi_pos N r (gaussianSieveSupports_prime_norms R r hr))
    · intro r _
      exact support_mobius_sign_sq r
    · exact ne_of_gt (gaussianSelbergG_pos hR)
  rw [hdiagonal] at hbound
  simpa only [div_eq_mul_inv, one_mul] using hbound

/-- The full logarithmic finite upper sieve with absolute arithmetic constants. -/
theorem gaussian_selberg_log_upper_bound
    (S Ω : Finset GaussianInt) (R : ℕ) (hR : 4 ≤ R) (X E : ℝ) (hX : 0 ≤ X)
    (hSΩ : S ⊆ Ω) (hprime : ∀ p ∈ S, Prime p) (hcut : ∀ p ∈ S, R < q p)
    (hcount : ∀ m : GaussianInt, m ≠ 0 →
      |((Ω.filter fun z => m ∣ z).card : ℝ) - X / (q m : ℝ)| ≤ E) :
    (S.card : ℝ) ≤ 7 * X / Real.log R + 81 * (R : ℝ) ^ 2 * E := by
  have hR1 : 1 ≤ R := by omega
  have hlog : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hmain : X / gaussianSelbergG R ≤ 7 * X / Real.log R := by
    have hden := log_le_gaussianSelbergG R hR
    calc
      _ ≤ X / ((1 / 7 : ℝ) * Real.log R) :=
        div_le_div_of_nonneg_left hX (by positivity) hden
      _ = 7 * X / Real.log R := by ring
  have hE : 0 ≤ E := (abs_nonneg _).trans (hcount 1 one_ne_zero)
  have hcard : ((gaussianSieveSupports R).card : ℝ) ^ 2 ≤ 81 * (R : ℝ) ^ 2 := by
    have hc : ((gaussianSieveSupports R).card : ℝ) ≤ 9 * (R : ℝ) := by
      exact_mod_cast card_gaussianSieveSupports_le R hR1
    nlinarith [show (0 : ℝ) ≤ (gaussianSieveSupports R).card by positivity,
      show (0 : ℝ) ≤ R by positivity]
  exact (gaussian_selberg_upper_bound S Ω R hR1 X E hSΩ hprime hcut hcount).trans
    (add_le_add hmain (mul_le_mul_of_nonneg_right hcard hE))

end

end FreshGaussian
end AxleModule19
-- END ORIGINAL MODULE FreshGaussian.GaussianSieveUpper

-- BEGIN ORIGINAL MODULE FreshGaussian.GaussianSieveScale
section AxleModule20

/-! The real-parameter choice of the finite Gaussian sieve cutoff. -/

open scoped BigOperators

namespace FreshGaussian

attribute [local instance] Classical.propDecidable

/-- A norm cutoff of order `T^(1/8)` with elementary quantitative bounds. -/
theorem exists_gaussian_sieve_cutoff (T : ℝ) (hT : 65536 ≤ T) :
    ∃ R : ℕ, 4 ≤ R ∧ (R : ℝ) < T ∧
      Real.log T ≤ 16 * Real.log R ∧
      (R : ℝ) ^ 2 * Real.sqrt T ≤ T ^ (3 / 4 : ℝ) := by
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  let x := T ^ (1 / 8 : ℝ)
  let R := ⌊x⌋₊
  have hx0 : 0 < x := Real.rpow_pos_of_pos hT0 _
  have hx4 : 4 ≤ x := by
    change 4 ≤ T ^ (1 / 8 : ℝ)
    rw [one_div]
    apply (Real.le_rpow_inv_iff_of_pos (by norm_num : (0 : ℝ) ≤ 4) hT0.le
      (by norm_num : (0 : ℝ) < 8)).mpr
    norm_num [show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast]
    exact hT
  have hR4 : 4 ≤ R := (Nat.le_floor_iff hx0.le).mpr hx4
  have hRx : (R : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxR : x ≤ 2 * (R : ℝ) := by
    have h := Nat.lt_floor_add_one x
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
    dsimp [R] at hR1 ⊢
    linarith
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hRT : (R : ℝ) < T := by
    have hxT : x < T := by
      simpa [x] using (Real.rpow_lt_rpow_of_exponent_lt hT1 (by norm_num : (1 / 8 : ℝ) < 1))
    exact hRx.trans_lt hxT
  have hlog : Real.log T ≤ 16 * Real.log R := by
    have h1 := Real.log_le_log hx0 hxR
    rw [Real.log_mul (by norm_num) (ne_of_gt hR0), Real.log_rpow hT0] at h1
    have h2 : Real.log 2 ≤ Real.log (R : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ R by omega))
    linarith
  have hx2 : x ^ 2 = T ^ (1 / 4 : ℝ) := by
    dsimp [x]
    rw [← Real.rpow_mul_natCast hT0.le]
    norm_num
  have hpow : x ^ 2 * Real.sqrt T = T ^ (3 / 4 : ℝ) := by
    rw [hx2, Real.sqrt_eq_rpow, ← Real.rpow_add hT0]
    norm_num
  refine ⟨R, hR4, hRT, hlog, ?_⟩
  calc
    (R : ℝ) ^ 2 * Real.sqrt T ≤ x ^ 2 * Real.sqrt T := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg T)
      nlinarith
    _ = _ := hpow

/-- A real-parameter Gaussian upper sieve.  Its only remaining hypothesis is the
lattice discrepancy, at the exact finite population being sieved. -/
theorem gaussian_selberg_scaled_upper_bound
    (S Ω : Finset GaussianInt) (T X K : ℝ) (hT : 65536 ≤ T) (hX : 0 ≤ X)
    (hSΩ : S ⊆ Ω) (hprime : ∀ p ∈ S, Prime p)
    (hband : ∀ p ∈ S, T ≤ (q p : ℝ))
    (hcount : ∀ m : GaussianInt, m ≠ 0 →
      |((Ω.filter fun z => m ∣ z).card : ℝ) - X / (q m : ℝ)| ≤ K * Real.sqrt T) :
    (S.card : ℝ) ≤ 112 * X / Real.log T + 81 * K * T ^ (3 / 4 : ℝ) := by
  obtain ⟨R, hR, hRT, hlogcmp, hpow⟩ := exists_gaussian_sieve_cutoff T hT
  have hT0 : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hlogR : 0 < Real.log (R : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hcut : ∀ p ∈ S, R < q p := by
    intro p hp
    have h := hRT.trans_le (hband p hp)
    exact_mod_cast h
  have hK : 0 ≤ K := by
    have hE := (abs_nonneg _).trans (hcount 1 one_ne_zero)
    exact nonneg_of_mul_nonneg_left hE (Real.sqrt_pos.mpr hT0)
  have hmain : 7 * X / Real.log R ≤ 112 * X / Real.log T := by
    apply (div_le_div_iff₀ hlogR hlogT).mpr
    nlinarith [mul_nonneg hX (sub_nonneg.mpr hlogcmp)]
  have herr : 81 * (R : ℝ) ^ 2 * (K * Real.sqrt T) ≤
      81 * K * T ^ (3 / 4 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 81 * K by positivity)
    nlinarith
  exact (gaussian_selberg_log_upper_bound S Ω R hR X (K * Real.sqrt T) hX
    hSΩ hprime hcut hcount).trans (add_le_add hmain herr)

end FreshGaussian
end AxleModule20
-- END ORIGINAL MODULE FreshGaussian.GaussianSieveScale

-- BEGIN ORIGINAL MODULE FreshGaussian.LatticeRegionsCells
section AxleModule21

/-!
# Elementary planar regions for the angular sieve

The half-open unit cells below give exact finite area identities. They are
centered at Gaussian integers; their boundaries are assigned by floor, so no
null-set or boundary convention is hidden in the finite count.
-/

open Set MeasureTheory
open scoped BigOperators

namespace FreshGaussian

/-- A half-open axis-parallel rectangle in the complex plane. -/
def complexRectangle (a b : ℂ) : Set ℂ :=
  {z | a.re ≤ z.re ∧ z.re < b.re ∧ a.im ≤ z.im ∧ z.im < b.im}

theorem measurableSet_complexRectangle (a b : ℂ) :
    MeasurableSet (complexRectangle a b) := by
  have h₁ : MeasurableSet {z : ℂ | a.re ≤ z.re} :=
    measurableSet_le measurable_const Complex.continuous_re.measurable
  have h₂ : MeasurableSet {z : ℂ | z.re < b.re} :=
    measurableSet_lt Complex.continuous_re.measurable measurable_const
  have h₃ : MeasurableSet {z : ℂ | a.im ≤ z.im} :=
    measurableSet_le measurable_const Complex.continuous_im.measurable
  have h₄ : MeasurableSet {z : ℂ | z.im < b.im} :=
    measurableSet_lt Complex.continuous_im.measurable measurable_const
  simpa only [complexRectangle, ofPred_and, inter_assoc] using h₁.inter (h₂.inter (h₃.inter h₄))

theorem volume_complexRectangle (a b : ℂ) :
    volume (complexRectangle a b) =
      ENNReal.ofReal (b.re - a.re) * ENNReal.ofReal (b.im - a.im) := by
  have hset : complexRectangle a b = Complex.measurableEquivRealProd ⁻¹'
      (Ico a.re b.re ×ˢ Ico a.im b.im) := by
    ext z
    simp only [complexRectangle, mem_ofPred_eq, mem_preimage,
      mem_prod, mem_Ico, Complex.measurableEquivRealProd_apply]
    tauto
  rw [hset, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
    Real.volume_Ico]

/-- The centered half-open unit cell based at a Gaussian integer. -/
noncomputable def gaussianCell (z : GaussianInt) : Set ℂ :=
  complexRectangle ((z : ℂ) - (1 + Complex.I) / 2)
    ((z : ℂ) + (1 + Complex.I) / 2)

theorem mem_gaussianCell_iff (z : GaussianInt) (w : ℂ) :
    w ∈ gaussianCell z ↔
      (z.re : ℝ) - 1 / 2 ≤ w.re ∧ w.re < (z.re : ℝ) + 1 / 2 ∧
      (z.im : ℝ) - 1 / 2 ≤ w.im ∧ w.im < (z.im : ℝ) + 1 / 2 := by
  simp [gaussianCell, complexRectangle]

@[measurability] theorem measurableSet_gaussianCell (z : GaussianInt) :
    MeasurableSet (gaussianCell z) := measurableSet_complexRectangle _ _

@[simp] theorem volume_gaussianCell (z : GaussianInt) : volume (gaussianCell z) = 1 := by
  rw [gaussianCell, volume_complexRectangle]
  norm_num

/-- Rounding to the nearest Gaussian integer, ties going upward. -/
noncomputable def gaussianRound (w : ℂ) : GaussianInt :=
  ⟨⌊w.re + 1 / 2⌋, ⌊w.im + 1 / 2⌋⟩

theorem mem_gaussianCell_round (w : ℂ) : w ∈ gaussianCell (gaussianRound w) := by
  rw [mem_gaussianCell_iff]
  have hr₁ := Int.floor_le (w.re + 1 / 2)
  have hr₂ := Int.lt_floor_add_one (w.re + 1 / 2)
  have hi₁ := Int.floor_le (w.im + 1 / 2)
  have hi₂ := Int.lt_floor_add_one (w.im + 1 / 2)
  change (⌊w.re + 1 / 2⌋ : ℝ) - 1 / 2 ≤ w.re ∧
    w.re < (⌊w.re + 1 / 2⌋ : ℝ) + 1 / 2 ∧
    (⌊w.im + 1 / 2⌋ : ℝ) - 1 / 2 ≤ w.im ∧
    w.im < (⌊w.im + 1 / 2⌋ : ℝ) + 1 / 2
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem gaussianRound_eq_of_mem_cell {z : GaussianInt} {w : ℂ}
    (hw : w ∈ gaussianCell z) : gaussianRound w = z := by
  rw [mem_gaussianCell_iff] at hw
  apply Zsqrtd.ext
  · exact Int.floor_eq_iff.mpr ⟨by linarith [hw.1], by linarith [hw.2.1]⟩
  · exact Int.floor_eq_iff.mpr ⟨by linarith [hw.2.2.1], by linarith [hw.2.2.2]⟩

theorem gaussianCell_pairwiseDisjoint : Pairwise (fun z v => Disjoint (gaussianCell z) (gaussianCell v)) := by
  intro z v hne
  apply Set.disjoint_left.mpr
  intro w hwz hwv
  exact hne ((gaussianRound_eq_of_mem_cell hwz).symm.trans
    (gaussianRound_eq_of_mem_cell hwv))

/-- The exact area of any finite collection of Gaussian unit cells. -/
theorem volume_biUnion_gaussianCell (S : Finset GaussianInt) :
    volume (⋃ z ∈ S, gaussianCell z) = S.card := by
  rw [measure_biUnion_finset (fun z _ v _ hne => gaussianCell_pairwiseDisjoint hne)
    (fun z _ => measurableSet_gaussianCell z)]
  simp

/-- A centered unit square lies within Euclidean distance one of its center. -/
theorem norm_sub_le_one_of_mem_gaussianCell {z : GaussianInt} {w : ℂ}
    (hw : w ∈ gaussianCell z) : ‖w - (z : ℂ)‖ ≤ 1 := by
  rw [mem_gaussianCell_iff] at hw
  have hr : |w.re - (z.re : ℝ)| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith [hw.1, hw.2.1]
  have hi : |w.im - (z.im : ℝ)| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith [hw.2.2.1, hw.2.2.2]
  have hrsq := sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mpr hr
  have hisq := sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mpr hi
  have hnorm : ‖w - (z : ℂ)‖ ^ 2 =
      (w.re - (z.re : ℝ)) ^ 2 + (w.im - (z.im : ℝ)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, pow_two]
  rw [sq_abs] at hrsq hisq
  nlinarith [norm_nonneg (w - (z : ℂ))]

end FreshGaussian
end AxleModule21
-- END ORIGINAL MODULE FreshGaussian.LatticeRegionsCells

-- BEGIN ORIGINAL MODULE FreshGaussian.LatticeRegions
section AxleModule22

/-!
# Rotated rectangles and exact lattice main terms

The angular sieve can use a thin rotated rectangle containing its sector.
This avoids polar integration while retaining an exact area term for the
signed Selberg weights.
-/

open Set MeasureTheory
open scoped BigOperators

namespace FreshGaussian

/-- A rectangle, expressed in orthonormal coordinates. -/
def rotatedRectangle (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) : Set ℂ :=
  e ⁻¹' complexRectangle a b

theorem measurableSet_rotatedRectangle (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) :
    MeasurableSet (rotatedRectangle e a b) :=
  (measurableSet_complexRectangle a b).preimage e.continuous.measurable

theorem volume_rotatedRectangle (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) :
    volume (rotatedRectangle e a b) =
      ENNReal.ofReal (b.re - a.re) * ENNReal.ofReal (b.im - a.im) := by
  rw [rotatedRectangle, e.measurePreserving.measure_preimage
    (measurableSet_complexRectangle a b).nullMeasurableSet, volume_complexRectangle]

private theorem re_sub_le_of_norm_sub_le {z w : ℂ} {r : ℝ}
    (h : ‖z - w‖ ≤ r) : |z.re - w.re| ≤ r := by
  simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (z - w)).trans h

private theorem im_sub_le_of_norm_sub_le {z w : ℂ} {r : ℝ}
    (h : ‖z - w‖ ≤ r) : |z.im - w.im| ≤ r := by
  simpa only [Complex.sub_im] using (Complex.abs_im_le_norm (z - w)).trans h

/-- Every occupied cell is contained in the rectangle expanded by one in
both orthonormal coordinates. -/
theorem gaussianCell_subset_expanded_rotatedRectangle
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) {z : GaussianInt}
    (hz : (z : ℂ) ∈ rotatedRectangle e a b) :
    gaussianCell z ⊆ rotatedRectangle e (a - (1 + Complex.I)) (b + (1 + Complex.I)) := by
  intro w hw
  have hdist : ‖e w - e (z : ℂ)‖ ≤ 1 := by
    simpa only [← map_sub, e.norm_map] using norm_sub_le_one_of_mem_gaussianCell hw
  have hr := (abs_le.mp (re_sub_le_of_norm_sub_le hdist))
  have hi := (abs_le.mp (im_sub_le_of_norm_sub_le hdist))
  change a.re ≤ (e (z : ℂ)).re ∧ (e (z : ℂ)).re < b.re ∧
    a.im ≤ (e (z : ℂ)).im ∧ (e (z : ℂ)).im < b.im at hz
  change (a - (1 + Complex.I)).re ≤ (e w).re ∧
    (e w).re < (b + (1 + Complex.I)).re ∧
    (a - (1 + Complex.I)).im ≤ (e w).im ∧
    (e w).im < (b + (1 + Complex.I)).im
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, add_zero, zero_add]
  constructor
  · linarith [hz.1]
  constructor
  · linarith [hz.2.1]
  constructor <;> linarith [hz.2.2.1, hz.2.2.2]

/-- Conversely, a point in the contracted rectangle belongs to a cell whose
center belongs to the original half-open rectangle. -/
theorem gaussianRound_mem_rotatedRectangle_of_mem_contracted
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) {w : ℂ}
    (hw : w ∈ rotatedRectangle e (a + (1 + Complex.I)) (b - (1 + Complex.I))) :
    ((gaussianRound w : GaussianInt) : ℂ) ∈ rotatedRectangle e a b := by
  have hdist : ‖e w - e ((gaussianRound w : GaussianInt) : ℂ)‖ ≤ 1 := by
    simpa only [← map_sub, e.norm_map] using
      norm_sub_le_one_of_mem_gaussianCell (mem_gaussianCell_round w)
  have hr := (abs_le.mp (re_sub_le_of_norm_sub_le hdist))
  have hi := (abs_le.mp (im_sub_le_of_norm_sub_le hdist))
  change (a + (1 + Complex.I)).re ≤ (e w).re ∧
    (e w).re < (b - (1 + Complex.I)).re ∧
    (a + (1 + Complex.I)).im ≤ (e w).im ∧
    (e w).im < (b - (1 + Complex.I)).im at hw
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, add_zero, zero_add] at hw
  change a.re ≤ _ ∧ _ < b.re ∧ a.im ≤ _ ∧ _ < b.im
  constructor
  · linarith [hw.1]
  constructor
  · linarith [hw.2.1]
  constructor <;> linarith [hw.2.2.1, hw.2.2.2]

/-- Area packing, with leading coefficient exactly one. -/
theorem card_le_expanded_rectangle_area
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) (S : Finset GaussianInt)
    (ha : a.re ≤ b.re) (hb : a.im ≤ b.im)
    (hS : ∀ z ∈ S, (z : ℂ) ∈ rotatedRectangle e a b) :
    (S.card : ℝ) ≤ (b.re - a.re + 2) * (b.im - a.im + 2) := by
  have hsubset : (⋃ z ∈ S, gaussianCell z) ⊆
      rotatedRectangle e (a - (1 + Complex.I)) (b + (1 + Complex.I)) := by
    intro w hw
    obtain ⟨z, hz, hw⟩ := mem_iUnion₂.mp hw
    exact gaussianCell_subset_expanded_rotatedRectangle e a b (hS z hz) hw
  have hvol := measure_mono (μ := volume) hsubset
  rw [volume_biUnion_gaussianCell, volume_rotatedRectangle] at hvol
  have hwidth : (b + (1 + Complex.I)).re - (a - (1 + Complex.I)).re =
      b.re - a.re + 2 := by simp; ring
  have hheight : (b + (1 + Complex.I)).im - (a - (1 + Complex.I)).im =
      b.im - a.im + 2 := by simp; ring
  rw [hwidth, hheight, ← ENNReal.ofReal_mul (by linarith)] at hvol
  have hnonneg : 0 ≤ (b.re - a.re + 2) * (b.im - a.im + 2) := by positivity
  have hvol' : ENNReal.ofReal (S.card : ℝ) ≤
      ENNReal.ofReal ((b.re - a.re + 2) * (b.im - a.im + 2)) := by simpa using hvol
  exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hvol'

/-- The contracted rectangle is covered by cells centered at all the lattice
points of the original rectangle. -/
theorem contracted_rectangle_area_le_card
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) (S : Finset GaussianInt)
    (ha : 2 ≤ b.re - a.re) (_hb : 2 ≤ b.im - a.im)
    (hS : ∀ z : GaussianInt, (z : ℂ) ∈ rotatedRectangle e a b → z ∈ S) :
    (b.re - a.re - 2) * (b.im - a.im - 2) ≤ (S.card : ℝ) := by
  have hsubset : rotatedRectangle e (a + (1 + Complex.I)) (b - (1 + Complex.I)) ⊆
      (⋃ z ∈ S, gaussianCell z) := by
    intro w hw
    exact mem_iUnion₂.mpr ⟨gaussianRound w,
      hS _ (gaussianRound_mem_rotatedRectangle_of_mem_contracted e a b hw),
      mem_gaussianCell_round w⟩
  have hvol := measure_mono (μ := volume) hsubset
  rw [volume_biUnion_gaussianCell, volume_rotatedRectangle] at hvol
  have hwidth : (b - (1 + Complex.I)).re - (a + (1 + Complex.I)).re =
      b.re - a.re - 2 := by simp; ring
  have hheight : (b - (1 + Complex.I)).im - (a + (1 + Complex.I)).im =
      b.im - a.im - 2 := by simp; ring
  rw [hwidth, hheight, ← ENNReal.ofReal_mul (by linarith)] at hvol
  have hvol' : ENNReal.ofReal ((b.re - a.re - 2) * (b.im - a.im - 2)) ≤
      ENNReal.ofReal (S.card : ℝ) := by simpa using hvol
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol'

/-- Uniform discrepancy for every rotated rectangle in the unit Gaussian
lattice. Both boundary conventions are explicit in `complexRectangle`. -/
theorem abs_card_sub_rectangle_area_le
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) (S : Finset GaussianInt)
    (ha : a.re ≤ b.re) (hb : a.im ≤ b.im)
    (hS : ∀ z : GaussianInt, z ∈ S ↔ (z : ℂ) ∈ rotatedRectangle e a b) :
    |(S.card : ℝ) - (b.re - a.re) * (b.im - a.im)| ≤
      2 * ((b.re - a.re) + (b.im - a.im)) + 4 := by
  have hu := card_le_expanded_rectangle_area e a b S ha hb (fun z hz => (hS z).mp hz)
  have hcard : (0 : ℝ) ≤ S.card := by positivity
  rw [abs_le]
  constructor
  · by_cases hr : 2 ≤ b.re - a.re
    · by_cases hi : 2 ≤ b.im - a.im
      · have hl := contracted_rectangle_area_le_card e a b S hr hi
          (fun z hz => (hS z).mpr hz)
        nlinarith only [hl]
      · have hh : 0 ≤ b.im - a.im := sub_nonneg.mpr hb
        have hw : 0 ≤ b.re - a.re := sub_nonneg.mpr ha
        have : (b.re - a.re) * (b.im - a.im) ≤ 2 * (b.re - a.re) := by
          nlinarith only [hi, hw]
        linarith only [hcard, this, hh]
    · have hh : 0 ≤ b.im - a.im := sub_nonneg.mpr hb
      have hw : 0 ≤ b.re - a.re := sub_nonneg.mpr ha
      have : (b.re - a.re) * (b.im - a.im) ≤ 2 * (b.im - a.im) := by
        nlinarith only [hr, hh]
      linarith only [hcard, this, hw]
  · nlinarith only [hu]

/-- Bounded disks contain finitely many Gaussian integers, by the two
coordinate bounds. -/
theorem finite_gaussian_norm_le (R : ℝ) :
    {z : GaussianInt | ‖(z : ℂ)‖ ≤ R}.Finite := by
  let M : ℤ := ⌈R⌉
  have hR : R ≤ (M : ℝ) := Int.le_ceil R
  have hfinite : (Icc (-M) M ×ˢ Icc (-M) M : Set (ℤ × ℤ)).Finite :=
    (finite_Icc _ _).prod (finite_Icc _ _)
  apply (hfinite.image (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt))).subset
  intro z hz
  have hr : |(z.re : ℝ)| ≤ (M : ℝ) := by
    simpa only [GaussianInt.toComplex_def₂] using (Complex.abs_re_le_norm (z : ℂ)).trans (hz.trans hR)
  have hi : |(z.im : ℝ)| ≤ (M : ℝ) := by
    simpa only [GaussianInt.toComplex_def₂] using (Complex.abs_im_le_norm (z : ℂ)).trans (hz.trans hR)
  have hr' : -M ≤ z.re ∧ z.re ≤ M := by exact_mod_cast abs_le.mp hr
  have hi' : -M ≤ z.im ∧ z.im ≤ M := by exact_mod_cast abs_le.mp hi
  exact ⟨(z.re, z.im), ⟨hr', hi'⟩, rfl⟩

/-- A rotated rectangle contains finitely many Gaussian integers. -/
theorem finite_gaussian_rotatedRectangle (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) :
    {z : GaussianInt | (z : ℂ) ∈ rotatedRectangle e a b}.Finite := by
  apply (finite_gaussian_norm_le (|a.re| + |b.re| + |a.im| + |b.im|)).subset
  intro z hz
  change a.re ≤ (e (z : ℂ)).re ∧ (e (z : ℂ)).re < b.re ∧
    a.im ≤ (e (z : ℂ)).im ∧ (e (z : ℂ)).im < b.im at hz
  have hr : |(e (z : ℂ)).re| ≤ |a.re| + |b.re| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le a.re, abs_nonneg b.re]
    · linarith [le_abs_self b.re, abs_nonneg a.re]
  have hi : |(e (z : ℂ)).im| ≤ |a.im| + |b.im| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le a.im, abs_nonneg b.im]
    · linarith [le_abs_self b.im, abs_nonneg a.im]
  have hn := Complex.norm_le_abs_re_add_abs_im (e (z : ℂ))
  rw [e.norm_map] at hn
  change ‖(z : ℂ)‖ ≤ _
  linarith

/-- The actual finite set of Gaussian lattice points in a rotated rectangle. -/
noncomputable def rectanglePoints (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) : Finset GaussianInt :=
  (finite_gaussian_rotatedRectangle e a b).toFinset

@[simp] theorem mem_rectanglePoints (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) (z : GaussianInt) :
    z ∈ rectanglePoints e a b ↔ (z : ℂ) ∈ rotatedRectangle e a b :=
  Set.Finite.mem_toFinset _

/-- An unconditional count of the actual finite point set. -/
theorem abs_card_rectanglePoints_sub_area_le
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ)
    (ha : a.re ≤ b.re) (hb : a.im ≤ b.im) :
    |((rectanglePoints e a b).card : ℝ) - (b.re - a.re) * (b.im - a.im)| ≤
      2 * ((b.re - a.re) + (b.im - a.im)) + 4 :=
  abs_card_sub_rectangle_area_le e a b (rectanglePoints e a b) ha hb
    (mem_rectanglePoints e a b)

end FreshGaussian
end AxleModule22
-- END ORIGINAL MODULE FreshGaussian.LatticeRegions

-- BEGIN ORIGINAL MODULE FreshGaussian.LatticeRegionsMultiples
section AxleModule23

/-! # The rectangle discrepancy for every Gaussian principal lattice -/

open Set

namespace FreshGaussian

attribute [local instance] Classical.propDecidable

/-- Multiplication by a complex number of norm one, as a real linear isometry. -/
noncomputable def complexUnitIsometry (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  let hne : u ≠ 0 := by intro h; simp [h] at hu
  { DistribMulAction.toLinearEquiv ℝ ℂ (Units.mk0 u hne) with
    norm_map' := fun z => by
      change ‖u * z‖ = ‖z‖
      rw [norm_mul, hu, one_mul] }

@[simp] theorem complexUnitIsometry_apply (u : ℂ) (hu : ‖u‖ = 1) (z : ℂ) :
    complexUnitIsometry u hu z = u * z := rfl

private theorem norm_div_norm_eq_one {u : ℂ} (hu : u ≠ 0) :
    ‖u / (‖u‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hu)]

/-- Divide Gaussian multiplication by its dilation factor. -/
noncomputable def gaussianMulIsometry (d : GaussianInt) (hd : d ≠ 0) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  complexUnitIsometry ((d : ℂ) / (‖(d : ℂ)‖ : ℂ))
    (norm_div_norm_eq_one (by
      intro h
      apply hd
      exact GaussianInt.toComplex_injective (by simpa only [map_zero] using h)))

@[simp] theorem gaussianMulIsometry_apply (d : GaussianInt) (hd : d ≠ 0) (w : ℂ) :
    gaussianMulIsometry d hd w = (d : ℂ) * w / (‖(d : ℂ)‖ : ℂ) := by
  simp only [gaussianMulIsometry, complexUnitIsometry_apply]
  ring

private theorem map_div_ofReal (e : ℂ ≃ₗᵢ[ℝ] ℂ) (z : ℂ) (s : ℝ) :
    e (z / (s : ℂ)) = e z / (s : ℂ) := by
  simpa only [Complex.real_smul, div_eq_mul_inv, Complex.ofReal_inv, mul_comm] using
    e.map_smul (s⁻¹ : ℝ) z

/-- Pulling a rectangle back by `d` divides its lengths by `|d|` and rotates
its orthonormal coordinates. -/
theorem mul_mem_rotatedRectangle_iff
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) (d : GaussianInt) (hd : d ≠ 0) (w : GaussianInt) :
    ((d * w : GaussianInt) : ℂ) ∈ rotatedRectangle e a b ↔
      (w : ℂ) ∈ rotatedRectangle ((gaussianMulIsometry d hd).trans e)
        (a / (‖(d : ℂ)‖ : ℂ)) (b / (‖(d : ℂ)‖ : ℂ)) := by
  have hs : 0 < ‖(d : ℂ)‖ := lt_of_lt_of_le (by norm_num) (one_le_complex_norm hd)
  have he : ((gaussianMulIsometry d hd).trans e) (w : ℂ) =
      e (((d * w : GaussianInt) : ℂ)) / (‖(d : ℂ)‖ : ℂ) := by
    simp only [LinearIsometryEquiv.trans_apply, gaussianMulIsometry_apply, map_div_ofReal,
      map_mul]
  change a.re ≤ _ ∧ _ < b.re ∧ a.im ≤ _ ∧ _ < b.im ↔ _
  simp only [rotatedRectangle, mem_preimage, complexRectangle, mem_ofPred_eq, he,
    Complex.div_ofReal_re, Complex.div_ofReal_im,
    div_le_div_iff_of_pos_right hs, div_lt_div_iff_of_pos_right hs]

/-- Gaussian multiplication is a bijection from the pulled-back rectangle
onto the multiples of `d` in the original rectangle. -/
theorem card_filter_dvd_rectanglePoints
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) (d : GaussianInt) (hd : d ≠ 0) :
    ((rectanglePoints e a b).filter (fun z => d ∣ z)).card =
      (rectanglePoints ((gaussianMulIsometry d hd).trans e)
        (a / (‖(d : ℂ)‖ : ℂ)) (b / (‖(d : ℂ)‖ : ℂ))).card := by
  classical
  symm
  apply Finset.card_bij (fun w _ => d * w)
  · intro w hw
    simp only [Finset.mem_filter, mem_rectanglePoints] at hw ⊢
    exact ⟨(mul_mem_rotatedRectangle_iff e a b d hd w).mpr hw, dvd_mul_right d w⟩
  · intro w _ v _ h
    exact mul_left_cancel₀ hd h
  · intro z hz
    simp only [Finset.mem_filter, mem_rectanglePoints] at hz
    obtain ⟨w, rfl⟩ := hz.2
    exact ⟨w, (mem_rectanglePoints _ _ _ _).mpr
      ((mul_mem_rotatedRectangle_iff e a b d hd w).mp hz.1), rfl⟩

/-- The exact-area discrepancy required by signed sieve weights. The
constant is independent of the nonzero Gaussian divisor `d`. -/
theorem abs_card_filter_dvd_rectanglePoints_sub_area_div_q_le
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) (d : GaussianInt) (hd : d ≠ 0)
    (ha : a.re ≤ b.re) (hb : a.im ≤ b.im) :
    |(((rectanglePoints e a b).filter (fun z => d ∣ z)).card : ℝ) -
      (b.re - a.re) * (b.im - a.im) / (q d : ℝ)| ≤
      2 * ((b.re - a.re) + (b.im - a.im)) + 4 := by
  have hs : 0 < ‖(d : ℂ)‖ := lt_of_lt_of_le (by norm_num) (one_le_complex_norm hd)
  have hsa : (a / (‖(d : ℂ)‖ : ℂ)).re ≤ (b / (‖(d : ℂ)‖ : ℂ)).re := by
    simpa only [Complex.div_ofReal_re] using div_le_div_of_nonneg_right ha hs.le
  have hsb : (a / (‖(d : ℂ)‖ : ℂ)).im ≤ (b / (‖(d : ℂ)‖ : ℂ)).im := by
    simpa only [Complex.div_ofReal_im] using div_le_div_of_nonneg_right hb hs.le
  have hcount := abs_card_rectanglePoints_sub_area_le
    ((gaussianMulIsometry d hd).trans e)
    (a / (‖(d : ℂ)‖ : ℂ)) (b / (‖(d : ℂ)‖ : ℂ)) hsa hsb
  simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, ← sub_div] at hcount
  have hmain : ((b.re - a.re) / ‖(d : ℂ)‖) * ((b.im - a.im) / ‖(d : ℂ)‖) =
      (b.re - a.re) * (b.im - a.im) / (q d : ℝ) := by
    rw [q_cast, Complex.normSq_eq_norm_sq]
    field_simp
  rw [hmain, ← card_filter_dvd_rectanglePoints e a b d hd] at hcount
  have hwidth : (b.re - a.re) / ‖(d : ℂ)‖ ≤ b.re - a.re :=
    div_le_self (sub_nonneg.mpr ha) (one_le_complex_norm hd)
  have hheight : (b.im - a.im) / ‖(d : ℂ)‖ ≤ b.im - a.im :=
    div_le_self (sub_nonneg.mpr hb) (one_le_complex_norm hd)
  exact hcount.trans (by linarith)

end FreshGaussian
end AxleModule23
-- END ORIGINAL MODULE FreshGaussian.LatticeRegionsMultiples

-- BEGIN ORIGINAL MODULE FreshGaussian.LatticeRegionsStrips
section AxleModule24

/-! # Thin rectangular containers for angular and tube counts -/

open Set

namespace FreshGaussian

attribute [local instance] Classical.propDecidable

/-- A finite rotated rectangle containing the closed strip cut out of the
disk of radius `R`. The added unit margin gives strict half-open membership
also for points on the boundary. -/
noncomputable def stripRectanglePoints (e : ℂ ≃ₗᵢ[ℝ] ℂ) (R h : ℝ) : Finset GaussianInt :=
  rectanglePoints e ⟨-R - 1, -h - 1⟩ ⟨R + 1, h + 1⟩

/-- Every Gaussian point in the disk and transverse strip lies in the
specified finite rectangular container. -/
theorem mem_stripRectanglePoints_of_norm_le
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (R h : ℝ) (z : GaussianInt)
    (hnorm : ‖(z : ℂ)‖ ≤ R) (hstrip : |(e (z : ℂ)).im| ≤ h) :
    z ∈ stripRectanglePoints e R h := by
  have hr : |(e (z : ℂ)).re| ≤ R := by
    exact (Complex.abs_re_le_norm _).trans (by simpa only [e.norm_map] using hnorm)
  rw [abs_le] at hr hstrip
  rw [stripRectanglePoints, mem_rectanglePoints]
  change -R - 1 ≤ (e (z : ℂ)).re ∧ (e (z : ℂ)).re < R + 1 ∧
    -h - 1 ≤ (e (z : ℂ)).im ∧ (e (z : ℂ)).im < h + 1
  constructor
  · linarith [hr.1]
  constructor
  · linarith [hr.2]
  constructor <;> linarith [hstrip.1, hstrip.2]

/-- Norm-squared bounds give the usual square-root radius without any
assumption about prime factorization. -/
theorem complex_norm_le_sqrt_of_q_le {z : GaussianInt} {X : ℝ}
    (hX : 0 ≤ X) (hz : (q z : ℝ) ≤ X) : ‖(z : ℂ)‖ ≤ Real.sqrt X := by
  have hs := Real.sq_sqrt hX
  have hn : ‖(z : ℂ)‖ ^ 2 ≤ X := by
    simpa only [q_cast, Complex.normSq_eq_norm_sq] using hz
  nlinarith [norm_nonneg (z : ℂ), Real.sqrt_nonneg X]

/-- The exact main term and uniform divisor error for the strip container.
This is the geometric input to the finite angular Selberg sieve. -/
theorem abs_card_filter_dvd_stripRectanglePoints_sub_area_div_q_le
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (R h : ℝ) (d : GaussianInt) (hd : d ≠ 0)
    (hR : 0 ≤ R) (hh : 0 ≤ h) :
    |(((stripRectanglePoints e R h).filter (fun z => d ∣ z)).card : ℝ) -
      4 * (R + 1) * (h + 1) / (q d : ℝ)| ≤ 4 * (R + h) + 12 := by
  have hcount := abs_card_filter_dvd_rectanglePoints_sub_area_div_q_le e
    ⟨-R - 1, -h - 1⟩ ⟨R + 1, h + 1⟩ d hd (by dsimp; linarith) (by dsimp; linarith)
  change |(((stripRectanglePoints e R h).filter (fun z => d ∣ z)).card : ℝ) -
    ((R + 1) - (-R - 1)) * ((h + 1) - (-h - 1)) / (q d : ℝ)| ≤
    2 * (((R + 1) - (-R - 1)) + ((h + 1) - (-h - 1))) + 4 at hcount
  have harea : ((R + 1) - (-R - 1)) * ((h + 1) - (-h - 1)) =
      4 * (R + 1) * (h + 1) := by ring
  have herr : 2 * (((R + 1) - (-R - 1)) + ((h + 1) - (-h - 1))) + 4 =
      4 * (R + h) + 12 := by ring
  simpa only [harea, herr] using hcount

/-- The unit enlargement costs only a perimeter-sized area. -/
theorem strip_rectangle_area_le (R h : ℝ) (hhR : h ≤ R) :
    4 * (R + 1) * (h + 1) ≤ 4 * h * R + 8 * R + 4 := by
  nlinarith

end FreshGaussian
end AxleModule24
-- END ORIGINAL MODULE FreshGaussian.LatticeRegionsStrips

-- BEGIN ORIGINAL MODULE FreshGaussian.GaussianSieveRectangles
section AxleModule25

/-!
# Unconditional Gaussian prime counts in rectangles and thin strips

These estimates combine the concrete arithmetic sieve with the proved
Gaussian fundamental-cell discrepancy. No counting or sieve hypothesis is
left in the statements.
-/

namespace FreshGaussian

/-- The finite Gaussian prime sieve in any rotated rectangle of controlled perimeter. -/
theorem gaussian_primes_rectangle_upper_bound
    (S : Finset GaussianInt) (e : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) (T L : ℝ)
    (hT : 65536 ≤ T) (ha : a.re ≤ b.re) (hb : a.im ≤ b.im)
    (hS : ∀ p ∈ S, (p : ℂ) ∈ rotatedRectangle e a b)
    (hprime : ∀ p ∈ S, Prime p) (hband : ∀ p ∈ S, T ≤ (q p : ℝ))
    (hsize : (b.re - a.re) + (b.im - a.im) ≤ L * Real.sqrt T) :
    (S.card : ℝ) ≤
      112 * ((b.re - a.re) * (b.im - a.im)) / Real.log T +
        81 * (2 * L + 4) * T ^ (3 / 4 : ℝ) := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hsqrt : 1 ≤ Real.sqrt T := by
    simpa using Real.sqrt_le_sqrt hT1
  apply gaussian_selberg_scaled_upper_bound S (rectanglePoints e a b) T
    ((b.re - a.re) * (b.im - a.im)) (2 * L + 4) hT
    (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
    (fun p hp => (mem_rectanglePoints e a b p).mpr (hS p hp)) hprime hband
  intro m hm
  exact (abs_card_filter_dvd_rectanglePoints_sub_area_div_q_le e a b m hm ha hb).trans
    (by nlinarith)

/-- Large parameters have logarithm at least one. -/
theorem one_le_log_of_gaussian_sieve_threshold {T : ℝ} (hT : 65536 ≤ T) :
    1 ≤ Real.log T := by
  have htwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hfour : 1 ≤ Real.log (4 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith
  exact hfour.trans (Real.log_le_log (by norm_num) (by linarith))

/-- A uniform thin-strip upper bound for actual Gaussian primes in a norm band.
The strip can be rotated arbitrarily and includes its boundary. -/
theorem gaussian_primes_strip_upper_bound
    (S : Finset GaussianInt) (e : ℂ ≃ₗᵢ[ℝ] ℂ) (T h : ℝ)
    (hT : 65536 ≤ T) (hh : 0 ≤ h) (hhT : h ≤ Real.sqrt (2 * T))
    (hprime : ∀ p ∈ S, Prime p)
    (hband : ∀ p ∈ S, T ≤ (q p : ℝ) ∧ (q p : ℝ) ≤ 2 * T)
    (hstrip : ∀ p ∈ S, |(e (p : ℂ)).im| ≤ h) :
    (S.card : ℝ) ≤ 4096 * (h * Real.sqrt T / Real.log T + T ^ (3 / 4 : ℝ)) := by
  have hT0 : 0 ≤ T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hsqrt : 1 ≤ Real.sqrt T := by simpa using Real.sqrt_le_sqrt hT1
  have hrad : Real.sqrt (2 * T) ≤ 2 * Real.sqrt T := by
    calc
      _ ≤ Real.sqrt (4 * T) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * Real.sqrt T := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hX : 0 ≤ 4 * (Real.sqrt (2 * T) + 1) * (h + 1) := by positivity
  have hS : S ⊆ stripRectanglePoints e (Real.sqrt (2 * T)) h := by
    intro p hp
    exact mem_stripRectanglePoints_of_norm_le e _ h p
      (complex_norm_le_sqrt_of_q_le (by positivity) (hband p hp).2) (hstrip p hp)
  have hcount := gaussian_selberg_scaled_upper_bound S
    (stripRectanglePoints e (Real.sqrt (2 * T)) h) T
    (4 * (Real.sqrt (2 * T) + 1) * (h + 1)) 28 hT hX hS hprime
    (fun p hp => (hband p hp).1) (by
      intro m hm
      exact (abs_card_filter_dvd_stripRectanglePoints_sub_area_div_q_le e
        (Real.sqrt (2 * T)) h m hm (Real.sqrt_nonneg _) hh).trans (by nlinarith))
  have hlog1 := one_le_log_of_gaussian_sieve_threshold hT
  have hlog : 0 < Real.log T := by linarith
  have harea : 4 * (Real.sqrt (2 * T) + 1) * (h + 1) ≤
      12 * (h + 1) * Real.sqrt T := by
    nlinarith [mul_nonneg (show 0 ≤ h + 1 by linarith)
      (show 0 ≤ 3 * Real.sqrt T - (Real.sqrt (2 * T) + 1) by linarith)]
  have hmain : 112 * (4 * (Real.sqrt (2 * T) + 1) * (h + 1)) / Real.log T ≤
      1344 * (h * Real.sqrt T / Real.log T) + 1344 * (Real.sqrt T / Real.log T) := by
    calc
      _ ≤ 112 * (12 * (h + 1) * Real.sqrt T) / Real.log T := by gcongr
      _ = _ := by ring
  have hsqrtpow : Real.sqrt T ≤ T ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have hmargin : Real.sqrt T / Real.log T ≤ T ^ (3 / 4 : ℝ) :=
    (div_le_self (Real.sqrt_nonneg T) hlog1).trans hsqrtpow
  have hnonneg : 0 ≤ h * Real.sqrt T / Real.log T :=
    div_nonneg (mul_nonneg hh (Real.sqrt_nonneg T)) hlog.le
  have hpow0 : 0 ≤ T ^ (3 / 4 : ℝ) := Real.rpow_nonneg hT0 _
  nlinarith only [hcount, hmain, hmargin, hnonneg, hpow0]

end FreshGaussian
end AxleModule25
-- END ORIGINAL MODULE FreshGaussian.GaussianSieveRectangles

-- BEGIN ORIGINAL MODULE FreshGaussian.SquareLatticeCount
section AxleModule26

/-!
Fundamental-cell counting for a translated square. The leading area coefficient
is one, as required for the finite three-quarters prime-square budget.
-/

open Set MeasureTheory Classical
open scoped BigOperators

namespace FreshGaussian

/-- Complex multiplication scales area by the squared complex norm. -/
theorem volume_complex_mul (d : ℂ) (s : Set ℂ) :
    volume ((fun w : ℂ => d * w) '' s) =
      ENNReal.ofReal (Complex.normSq d) * volume s := by
  change volume (((Algebra.lmul ℝ ℂ) d) '' s) = _
  rw [Measure.addHaar_image_linearMap, ← Algebra.norm_apply,
    Algebra.norm_complex_apply, abs_of_nonneg (Complex.normSq_nonneg d)]

/-- A finite population in a rotated and scaled unit lattice is counted by
its disjoint fundamental cells inside an expanded axis-parallel square. -/
theorem card_mul_in_square_area_le (S : Finset GaussianInt) (d a : ℂ) (H : ℝ)
    (hH : 0 ≤ H)
    (hS : ∀ z ∈ S, d * (z : ℂ) ∈ complexRectangle a (a + ⟨H, H⟩)) :
    Complex.normSq d * (S.card : ℝ) ≤ (H + 2 * ‖d‖) ^ 2 := by
  let r := ‖d‖
  let U := ⋃ z ∈ S, gaussianCell z
  have hsub : (fun w : ℂ => d * w) '' U ⊆
      complexRectangle (a - ⟨r, r⟩) (a + ⟨H + r, H + r⟩) := by
    rintro w ⟨v, hv, rfl⟩
    obtain ⟨z, hz, hv⟩ := mem_iUnion₂.mp hv
    have hcenter := hS z hz
    have hdist : ‖d * v - d * (z : ℂ)‖ ≤ r := by
      rw [← mul_sub, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg d)
        (norm_sub_le_one_of_mem_gaussianCell hv)
    have hr := (Complex.abs_re_le_norm (d * v - d * (z : ℂ))).trans hdist
    have hi := (Complex.abs_im_le_norm (d * v - d * (z : ℂ))).trans hdist
    rw [abs_le] at hr hi
    simp only [complexRectangle, mem_ofPred_eq, Complex.add_re, Complex.add_im] at hcenter
    simp only [complexRectangle, mem_ofPred_eq, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im]
    simp only [Complex.sub_re, Complex.sub_im] at hr hi
    constructor
    · linarith [hcenter.1, hr.1]
    constructor
    · linarith [hcenter.2.1, hr.2]
    constructor
    · linarith [hcenter.2.2.1, hi.1]
    · linarith [hcenter.2.2.2, hi.2]
  have hmeasure : volume ((fun w : ℂ => d * w) '' U) ≤
      volume (complexRectangle (a - ⟨r, r⟩) (a + ⟨H + r, H + r⟩)) :=
    measure_mono hsub
  rw [volume_complex_mul, volume_biUnion_gaussianCell, volume_complexRectangle] at hmeasure
  have hr : 0 ≤ r := norm_nonneg d
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im] at hmeasure
  have hwidth : a.re + (H + r) - (a.re - r) = H + 2 * r := by ring
  have hheight : a.im + (H + r) - (a.im - r) = H + 2 * r := by ring
  rw [hwidth, hheight] at hmeasure
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hmeasure
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Complex.normSq_nonneg d),
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity : 0 ≤ H + 2 * r)] at ht
  simpa only [pow_two] using ht

/-- Division by the fundamental area gives the square-lattice estimate. -/
theorem card_mul_in_square_le (S : Finset GaussianInt) (d a : ℂ) (hd : d ≠ 0) (H : ℝ)
    (hH : 0 ≤ H)
    (hS : ∀ z ∈ S, d * (z : ℂ) ∈ complexRectangle a (a + ⟨H, H⟩)) :
    (S.card : ℝ) ≤ H ^ 2 / ‖d‖ ^ 2 + 4 * H / ‖d‖ + 4 := by
  have hr : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have harea := card_mul_in_square_area_le S d a H hH hS
  rw [Complex.normSq_eq_norm_sq] at harea
  calc
    (S.card : ℝ) ≤ (H + 2 * ‖d‖) ^ 2 / ‖d‖ ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by nlinarith [harea])
    _ = H ^ 2 / ‖d‖ ^ 2 + 4 * H / ‖d‖ + 4 := by
      field_simp
      ring

/-- The actual square-divisibility population in any finite set of sites
inside a translated half-open square satisfies the paper's uniform bound. -/
theorem card_sq_dvd_in_rectangle_le (F : Finset GaussianInt) (p : GaussianInt)
    (hp : p ≠ 0) (a : ℂ) (H : ℝ) (hH : 0 ≤ H)
    (hF : ∀ z ∈ F, (z : ℂ) ∈ complexRectangle a (a + ⟨H, H⟩)) :
    ((F.filter fun z => p ^ 2 ∣ z).card : ℝ) ≤
      H ^ 2 / (q p : ℝ) ^ 2 + 4 * H / (q p : ℝ) + 4 := by
  classical
  let T := F.filter fun z => p ^ 2 ∣ z
  let S := T.image fun z => z / p ^ 2
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero _ hp
  have hquot : ∀ z ∈ T, p ^ 2 * (z / p ^ 2) = z := by
    intro z hz
    exact EuclideanDomain.mul_div_cancel' hp2 (Finset.mem_filter.mp hz).2
  have hcard : S.card = T.card := by
    apply Finset.card_image_iff.mpr
    intro z hz w hw heq
    calc
      z = p ^ 2 * (z / p ^ 2) := (hquot z hz).symm
      _ = p ^ 2 * (w / p ^ 2) := congrArg (p ^ 2 * ·) heq
      _ = w := hquot w hw
  have hS : ∀ z ∈ S, ((p ^ 2 : GaussianInt) : ℂ) * (z : ℂ) ∈
      complexRectangle a (a + ⟨H, H⟩) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rw [← map_mul, hquot w hw]
    exact hF w (Finset.mem_filter.mp hw).1
  have hpcast : ((p ^ 2 : GaussianInt) : ℂ) ≠ 0 := by
    exact fun h => hp2 (GaussianInt.toComplex_eq_zero.mp h)
  have hbound := card_mul_in_square_le S ((p ^ 2 : GaussianInt) : ℂ) a hpcast H hH hS
  rw [hcard, complex_norm_sq] at hbound
  exact hbound

/-- The same estimate for the image lattice of any nonzero Gaussian divisor. -/
theorem card_dvd_in_rectangle_area_le (F : Finset GaussianInt) (d : GaussianInt)
    (hd : d ≠ 0) (a : ℂ) (H : ℝ) (hH : 0 ≤ H)
    (hF : ∀ z ∈ F, (z : ℂ) ∈ complexRectangle a (a + ⟨H, H⟩)) :
    (q d : ℝ) * ((F.filter fun z => d ∣ z).card : ℝ) ≤
      (H + 2 * ‖(d : ℂ)‖) ^ 2 := by
  classical
  let T := F.filter fun z => d ∣ z
  let S := T.image fun z => z / d
  have hquot : ∀ z ∈ T, d * (z / d) = z := by
    intro z hz
    exact EuclideanDomain.mul_div_cancel' hd (Finset.mem_filter.mp hz).2
  have hcard : S.card = T.card := by
    apply Finset.card_image_iff.mpr
    intro z hz w hw heq
    calc
      z = d * (z / d) := (hquot z hz).symm
      _ = d * (w / d) := congrArg (d * ·) heq
      _ = w := hquot w hw
  have hS : ∀ z ∈ S, (d : ℂ) * (z : ℂ) ∈
      complexRectangle a (a + ⟨H, H⟩) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rw [← map_mul, hquot w hw]
    exact hF w (Finset.mem_filter.mp hw).1
  have hbound := card_mul_in_square_area_le S (d : ℂ) a H hH hS
  rw [hcard, ← q_cast] at hbound
  exact hbound

/-- The actual finite sites covered by the squares in a finite prime population. -/
noncomputable def primeSquareCover (B P : Finset GaussianInt) : Finset GaussianInt :=
  P.biUnion fun p => B.filter fun z => p ^ 2 ∣ z

@[simp] theorem mem_primeSquareCover {B P : Finset GaussianInt} {z : GaussianInt} :
    z ∈ primeSquareCover B P ↔ z ∈ B ∧ ∃ p ∈ P, p ^ 2 ∣ z := by
  simp only [primeSquareCover, Finset.mem_biUnion, Finset.mem_filter]
  tauto

/-- The finite small-prime cover estimate, with the exact leading density
coefficient `3/4`, uniformly over the translated square. -/
theorem card_small_prime_sq_cover_le (B P : Finset GaussianInt) (a : ℂ) (H : ℝ)
    (hH : 0 ≤ H)
    (hB : ∀ z ∈ B, (z : ℂ) ∈ complexRectangle a (a + ⟨H, H⟩))
    (hcanonical : ∀ p ∈ P, Canonical p) (hprime : ∀ p ∈ P, Prime p)
    (R : ℕ) (hbound : ∀ p ∈ P, q p ≤ R) :
    ((primeSquareCover B P).card : ℝ) ≤
      (3 / 4 : ℝ) * H ^ 2 + 4 * H * (2 + Real.log (R : ℝ)) + 4 * (P.card : ℝ) := by
  have hcard : (primeSquareCover B P).card ≤ ∑ p ∈ P, (B.filter fun z => p ^ 2 ∣ z).card :=
    Finset.card_biUnion_le
  have hcard' : ((primeSquareCover B P).card : ℝ) ≤
      ∑ p ∈ P, ((B.filter fun z => p ^ 2 ∣ z).card : ℝ) := by exact_mod_cast hcard
  have hsum : (∑ p ∈ P, ((B.filter fun z => p ^ 2 ∣ z).card : ℝ)) ≤
      ∑ p ∈ P, (H ^ 2 / (q p : ℝ) ^ 2 + 4 * H / (q p : ℝ) + 4) := by
    apply Finset.sum_le_sum
    intro p hp
    exact card_sq_dvd_in_rectangle_le B p (hprime p hp).ne_zero a H hH hB
  have heq : (∑ p ∈ P, (H ^ 2 / (q p : ℝ) ^ 2 + 4 * H / (q p : ℝ) + 4)) =
      H ^ 2 * (∑ p ∈ P, 1 / (q p : ℝ) ^ 2) +
        4 * H * (∑ p ∈ P, 1 / (q p : ℝ)) + 4 * (P.card : ℝ) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum, div_eq_mul_inv, one_mul,
      Finset.sum_const, nsmul_eq_mul]
    ring
  rw [heq] at hsum
  have hdensity := mul_le_mul_of_nonneg_left
    (finite_canonical_prime_reciprocal_budget P hcanonical hprime) (sq_nonneg H)
  have hharmonic := mul_le_mul_of_nonneg_left
    (finite_canonical_reciprocal_two_add_log_le P R hcanonical hbound)
    (by positivity : 0 ≤ 4 * H)
  nlinarith

/-- Every actual centered block is contained in its defining half-open square. -/
theorem blockSites_subset_complexRectangle (H : ℕ) (a : LatticeVertex) :
    ∀ z ∈ blockSites H a, (z : ℂ) ∈
      complexRectangle ⟨blockLower H a.1, blockLower H a.2⟩
        (⟨blockLower H a.1, blockLower H a.2⟩ + ⟨(H : ℝ), (H : ℝ)⟩) := by
  intro z hz
  obtain ⟨hx₁, hx₂, hy₁, hy₂⟩ := (mem_blockSites H a z).mp hz
  simp only [complexRectangle, mem_ofPred_eq, Complex.add_re, Complex.add_im,
    ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
  exact ⟨by exact_mod_cast hx₁, by exact_mod_cast hx₂,
    by exact_mod_cast hy₁, by exact_mod_cast hy₂⟩

/-- The uniform small-prime budget for every actual block. -/
theorem card_block_small_prime_sq_cover_le (H R : ℕ) (a : LatticeVertex) :
    ((primeSquareCover (blockSites H a) (canonicalPrimesLE R)).card : ℝ) ≤
      (3 / 4 : ℝ) * (H : ℝ) ^ 2 +
        4 * (H : ℝ) * (2 + Real.log (R : ℝ)) +
        4 * ((canonicalPrimesLE R).card : ℝ) := by
  apply card_small_prime_sq_cover_le (blockSites H a) (canonicalPrimesLE R)
    ⟨blockLower H a.1, blockLower H a.2⟩ (H : ℝ) (by positivity)
    (blockSites_subset_complexRectangle H a)
  · intro p hp
    exact (mem_canonicalPrimesLE.mp hp).2.1
  · intro p hp
    exact (mem_canonicalPrimesLE.mp hp).2.2
  · intro p hp
    exact (mem_canonicalPrimesLE.mp hp).1

/-- The finite small-prime budget at arbitrary block and norm cutoffs. -/
noncomputable def blockSmallPrimeBudget (H R : ℕ) : ℝ :=
  (3 / 4 : ℝ) * (H : ℝ) ^ 2 + 4 * (H : ℝ) * (2 + Real.log (R : ℝ)) +
    4 * ((canonicalPrimesLE R).card : ℝ)

/-- The cutoff in the final boundary argument. -/
def smallPrimeCutoff (H : ℕ) : ℕ := 16 * H ^ 2

noncomputable def smallPrimeBudget (H : ℕ) : ℝ :=
  blockSmallPrimeBudget H (smallPrimeCutoff H)

/-- The actual cover estimate for a finite union of blocks. -/
theorem card_blocks_small_prime_sq_cover_le (H R : ℕ) (A : Finset LatticeVertex) :
    ((primeSquareCover (A.biUnion (blockSites H)) (canonicalPrimesLE R)).card : ℝ) ≤
      (A.card : ℝ) * blockSmallPrimeBudget H R := by
  have heq : primeSquareCover (A.biUnion (blockSites H)) (canonicalPrimesLE R) =
      A.biUnion fun a => primeSquareCover (blockSites H a) (canonicalPrimesLE R) := by
    ext z
    simp only [mem_primeSquareCover, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨a, ha, hz⟩, p, hp, hd⟩
      exact ⟨a, ha, hz, p, hp, hd⟩
    · rintro ⟨a, ha, hz, p, hp, hd⟩
      exact ⟨⟨a, ha, hz⟩, p, hp, hd⟩
  rw [heq]
  have hc : (A.biUnion fun a => primeSquareCover (blockSites H a) (canonicalPrimesLE R)).card ≤
      ∑ a ∈ A, (primeSquareCover (blockSites H a) (canonicalPrimesLE R)).card :=
    Finset.card_biUnion_le
  have hc' : ((A.biUnion fun a => primeSquareCover (blockSites H a) (canonicalPrimesLE R)).card : ℝ) ≤
      ∑ a ∈ A, ((primeSquareCover (blockSites H a) (canonicalPrimesLE R)).card : ℝ) := by
    exact_mod_cast hc
  calc
    _ ≤ ∑ a ∈ A, ((primeSquareCover (blockSites H a) (canonicalPrimesLE R)).card : ℝ) := hc'
    _ ≤ ∑ _a ∈ A, blockSmallPrimeBudget H R :=
      Finset.sum_le_sum fun a _ => card_block_small_prime_sq_cover_le H R a
    _ = (A.card : ℝ) * blockSmallPrimeBudget H R := by simp

/-- Algebraic specialization of an actual global prime count to the small-prime
budget. This bridge does not assert a prime count; its final input is supplied by
the angular sieve. -/
theorem smallPrimeBudget_div_sq_le_of_prime_count (H : ℕ) (hH : 0 < H) (CP : ℝ)
    (hcount : ((canonicalPrimesLE (smallPrimeCutoff H)).card : ℝ) ≤
      CP * (smallPrimeCutoff H : ℝ) / Real.log (smallPrimeCutoff H : ℝ)) :
    smallPrimeBudget H / (H : ℝ) ^ 2 ≤
      (3 / 4 : ℝ) + 4 * (2 + Real.log (smallPrimeCutoff H : ℝ)) / (H : ℝ) +
        64 * CP / Real.log (smallPrimeCutoff H : ℝ) := by
  have hHr : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hQ : (smallPrimeCutoff H : ℝ) = 16 * (H : ℝ) ^ 2 := by
    simp only [smallPrimeCutoff, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  have hlarge : 1 < (smallPrimeCutoff H : ℝ) := by
    have hOne : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    rw [hQ]
    nlinarith
  have hlog : Real.log (smallPrimeCutoff H : ℝ) ≠ 0 := (Real.log_pos hlarge).ne'
  apply (div_le_iff₀ (sq_pos_of_pos hHr)).mpr
  have hcount' := mul_le_mul_of_nonneg_left hcount (by norm_num : (0 : ℝ) ≤ 4)
  rw [hQ] at hcount'
  have heq : ((3 / 4 : ℝ) +
      4 * (2 + Real.log (smallPrimeCutoff H : ℝ)) / (H : ℝ) +
      64 * CP / Real.log (smallPrimeCutoff H : ℝ)) * (H : ℝ) ^ 2 =
      (3 / 4 : ℝ) * (H : ℝ) ^ 2 + 4 * (H : ℝ) * (2 + Real.log (smallPrimeCutoff H : ℝ)) +
      4 * (CP * (16 * (H : ℝ) ^ 2) / Real.log (smallPrimeCutoff H : ℝ)) := by
    field_simp
    ring
  rw [heq]
  unfold smallPrimeBudget blockSmallPrimeBudget
  rw [hQ]
  linarith

end FreshGaussian
end AxleModule26
-- END ORIGINAL MODULE FreshGaussian.SquareLatticeCount

-- BEGIN ORIGINAL MODULE FreshGaussian.PrimeCountSieve
section AxleModule27

/-!
# Actual global and dyadic Gaussian prime counts

The bounds below are consequences of the proved finite Gaussian Selberg sieve
and fundamental-cell discrepancy. They count actual Gaussian primes and retain
one absolute constant for every real parameter at least two.
-/

open Set
open scoped BigOperators

namespace FreshGaussian

attribute [local instance] Classical.propDecidable

/-- A convenient shared absolute constant; numerical optimization is irrelevant
to the qualitative argument. -/
def gaussianPrimeCountConstant : ℝ := 2097152

/-- The elementary logarithm versus power comparison used to absorb the sieve
remainder. -/
theorem log_le_four_rpow_quarter {T : ℝ} (hT : 0 < T) :
    Real.log T ≤ 4 * T ^ (1 / 4 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hT (1 / 4 : ℝ))
  rw [Real.log_rpow hT] at h
  linarith

theorem rpow_three_quarters_le_four_div_log {T : ℝ} (hT : 1 < T) :
    T ^ (3 / 4 : ℝ) ≤ 4 * T / Real.log T := by
  have hT0 : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos hT
  apply (le_div_iff₀ hlog).mpr
  have hp : 0 ≤ T ^ (3 / 4 : ℝ) := Real.rpow_nonneg hT0.le _
  have h := mul_le_mul_of_nonneg_left (log_le_four_rpow_quarter hT0) hp
  have hid : T ^ (3 / 4 : ℝ) * T ^ (1 / 4 : ℝ) = T := by
    rw [← Real.rpow_add hT0]
    norm_num
  nlinarith

/-- The containing integer square bounds any finite norm population, without
needing an associate or primality hypothesis. -/
theorem card_finite_gaussian_q_le_real (S : Finset GaussianInt) (X : ℝ)
    (hX : 1 ≤ X) (hS : ∀ z ∈ S, (q z : ℝ) ≤ X) :
    (S.card : ℝ) ≤ 9 * X := by
  have hX0 : 0 ≤ X := by linarith
  have hfloor : 1 ≤ ⌊X⌋₊ := (Nat.le_floor_iff hX0).mpr (by simpa using hX)
  have hsub : S ⊆ gaussianQBall ⌊X⌋₊ := by
    intro z hz
    exact mem_gaussianQBall.mpr ((Nat.le_floor_iff hX0).mpr (hS z hz))
  have hc := (Finset.card_le_card hsub).trans (card_gaussianQBall_le ⌊X⌋₊ hfloor)
  have hc' : (S.card : ℝ) ≤ 9 * (⌊X⌋₊ : ℝ) := by exact_mod_cast hc
  exact hc'.trans (by nlinarith [Nat.floor_le hX0])

/-- The full-width strip sieve gives an actual Gaussian prime band bound for
large parameters. This includes primes on the coordinate axes. -/
theorem card_finite_gaussian_prime_band_large_le
    (S : Finset GaussianInt) (T : ℝ) (hT : 65536 ≤ T)
    (hprime : ∀ p ∈ S, Prime p)
    (hband : ∀ p ∈ S, T ≤ (q p : ℝ) ∧ (q p : ℝ) ≤ 2 * T) :
    (S.card : ℝ) ≤ 24576 * T / Real.log T := by
  have hT0 : 0 ≤ T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hcount := gaussian_primes_strip_upper_bound S (LinearIsometryEquiv.refl ℝ ℂ)
    T (Real.sqrt (2 * T)) hT (Real.sqrt_nonneg _) le_rfl hprime hband (by
      intro p hp
      exact (Complex.abs_im_le_norm (p : ℂ)).trans
        (complex_norm_le_sqrt_of_q_le (by positivity) (hband p hp).2))
  have hrad : Real.sqrt (2 * T) ≤ 2 * Real.sqrt T := by
    calc
      _ ≤ Real.sqrt (4 * T) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * Real.sqrt T := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hmain : Real.sqrt (2 * T) * Real.sqrt T / Real.log T ≤ 2 * T / Real.log T := by
    apply div_le_div_of_nonneg_right _ hlog.le
    nlinarith [Real.sq_sqrt hT0, Real.sqrt_nonneg T,
      mul_le_mul_of_nonneg_right hrad (Real.sqrt_nonneg T)]
  have herr := rpow_three_quarters_le_four_div_log (show 1 < T by linarith)
  calc
    (S.card : ℝ) ≤ 4096 * (Real.sqrt (2 * T) * Real.sqrt T / Real.log T + T ^ (3 / 4 : ℝ)) := hcount
    _ ≤ 4096 * (2 * T / Real.log T + 4 * T / Real.log T) := by gcongr
    _ = 24576 * T / Real.log T := by ring

/-- A uniform actual prime-band bound for every real parameter at least two. -/
theorem card_finite_gaussian_prime_band_le
    (S : Finset GaussianInt) (T : ℝ) (hT : 2 ≤ T)
    (hprime : ∀ p ∈ S, Prime p)
    (hband : ∀ p ∈ S, T ≤ (q p : ℝ) ∧ (q p : ℝ) ≤ 2 * T) :
    (S.card : ℝ) ≤ gaussianPrimeCountConstant * T / Real.log T := by
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  by_cases hlarge : 65536 ≤ T
  · exact (card_finite_gaussian_prime_band_large_le S T hlarge hprime hband).trans
      (by unfold gaussianPrimeCountConstant; gcongr; norm_num)
  have hcrude := card_finite_gaussian_q_le_real S (2 * T) (by linarith)
    (fun p hp => (hband p hp).2)
  have hlogle : Real.log T ≤ 65536 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < T by linarith)
    linarith
  apply (le_div_iff₀ hlog).mpr
  have hmul := mul_le_mul_of_nonneg_right hcrude hlog.le
  have hmul' := mul_le_mul_of_nonneg_left hlogle (show 0 ≤ 18 * T by linarith)
  unfold gaussianPrimeCountConstant
  nlinarith

/-- A direct global sieve bound. Primes below `sqrt X` are counted crudely;
the remaining primes are sieved in one finite containing square. -/
theorem card_finite_gaussian_primes_norm_large_le
    (S : Finset GaussianInt) (X : ℝ) (hX : 65536 ≤ X)
    (hprime : ∀ p ∈ S, Prime p) (hbound : ∀ p ∈ S, (q p : ℝ) ≤ X) :
    (S.card : ℝ) ≤ 8308 * X / Real.log X := by
  have hX0 : 0 < X := by linarith
  have hX1 : 1 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos hX1
  have hroot : 1 ≤ Real.sqrt X := by simpa using Real.sqrt_le_sqrt hX1.le
  have hsqrt : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX0.le
  obtain ⟨R, hR, _, hlogcmp, hRpower⟩ := exists_gaussian_sieve_cutoff X hX
  have hlogR : 0 < Real.log (R : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hpowlt : X ^ (3 / 4 : ℝ) < X := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num : (3 / 4 : ℝ) < 1)
  have hRsq : (R : ℝ) ^ 2 < X := by
    have hm := mul_le_mul_of_nonneg_left hroot (sq_nonneg (R : ℝ))
    nlinarith
  have hRroot : (R : ℝ) < Real.sqrt X := by nlinarith
  let Shi := S.filter fun p => Real.sqrt X ≤ (q p : ℝ)
  let Slo := S.filter fun p => ¬ Real.sqrt X ≤ (q p : ℝ)
  have hcard : (Shi.card : ℝ) + (Slo.card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not
      (s := S) (fun p => Real.sqrt X ≤ (q p : ℝ))
  have hlo : (Slo.card : ℝ) ≤ 9 * Real.sqrt X := by
    apply card_finite_gaussian_q_le_real Slo (Real.sqrt X) hroot
    intro p hp
    exact (lt_of_not_ge (Finset.mem_filter.mp hp).2).le
  have hshi : Shi ⊆ stripRectanglePoints (LinearIsometryEquiv.refl ℝ ℂ)
      (Real.sqrt X) (Real.sqrt X) := by
    intro p hp
    have hn := complex_norm_le_sqrt_of_q_le hX0.le (hbound p (Finset.mem_filter.mp hp).1)
    exact mem_stripRectanglePoints_of_norm_le (LinearIsometryEquiv.refl ℝ ℂ)
      _ _ p hn ((Complex.abs_im_le_norm (p : ℂ)).trans hn)
  have harea : 4 * (Real.sqrt X + 1) * (Real.sqrt X + 1) ≤ 16 * X := by nlinarith
  have hcount := gaussian_selberg_log_upper_bound Shi
    (stripRectanglePoints (LinearIsometryEquiv.refl ℝ ℂ) (Real.sqrt X) (Real.sqrt X))
    R hR (4 * (Real.sqrt X + 1) * (Real.sqrt X + 1)) (20 * Real.sqrt X)
    (by positivity) hshi
    (fun p hp => hprime p (Finset.mem_filter.mp hp).1)
    (by intro p hp; exact_mod_cast hRroot.trans_le (Finset.mem_filter.mp hp).2)
    (by
      intro m hm
      exact (abs_card_filter_dvd_stripRectanglePoints_sub_area_div_q_le
        (LinearIsometryEquiv.refl ℝ ℂ) (Real.sqrt X) (Real.sqrt X) m hm
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (by nlinarith))
  have hmain : 7 * (4 * (Real.sqrt X + 1) * (Real.sqrt X + 1)) / Real.log R ≤
      1792 * X / Real.log X := by
    apply (div_le_div_iff₀ hlogR hlog).mpr
    have hm := mul_le_mul_of_nonneg_left hlogcmp (show 0 ≤ X by linarith)
    have hm' := mul_le_mul_of_nonneg_right harea hlog.le
    nlinarith
  have herr : 81 * (R : ℝ) ^ 2 * (20 * Real.sqrt X) ≤ 6480 * X / Real.log X := by
    have hm := mul_le_mul_of_nonneg_left hRpower (by norm_num : (0 : ℝ) ≤ 1620)
    have hp := mul_le_mul_of_nonneg_left
      (rpow_three_quarters_le_four_div_log hX1) (by norm_num : (0 : ℝ) ≤ 1620)
    calc
      81 * (R : ℝ) ^ 2 * (20 * Real.sqrt X) = 1620 * ((R : ℝ) ^ 2 * Real.sqrt X) := by ring
      _ ≤ 1620 * X ^ (3 / 4 : ℝ) := hm
      _ ≤ 1620 * (4 * X / Real.log X) := hp
      _ = 6480 * X / Real.log X := by ring
  have hlower : 9 * Real.sqrt X ≤ 36 * X / Real.log X := by
    apply (le_div_iff₀ hlog).mpr
    have hquarter : X ^ (1 / 4 : ℝ) ≤ Real.sqrt X := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hX1.le (by norm_num)
    have hlogbound : Real.log X ≤ 4 * Real.sqrt X :=
      (log_le_four_rpow_quarter hX0).trans (by linarith)
    have hm := mul_le_mul_of_nonneg_left hlogbound (Real.sqrt_nonneg X)
    nlinarith
  calc
    (S.card : ℝ) = (Shi.card : ℝ) + (Slo.card : ℝ) := hcard.symm
    _ ≤ (1792 * X / Real.log X + 6480 * X / Real.log X) + 36 * X / Real.log X :=
      add_le_add (hcount.trans (add_le_add hmain herr)) (hlo.trans hlower)
    _ = 8308 * X / Real.log X := by ring

/-- The actual global Gaussian prime count, with one absolute constant and no
sieve or lattice hypothesis in the statement. -/
theorem card_finite_gaussian_primes_norm_le
    (S : Finset GaussianInt) (X : ℝ) (hX : 2 ≤ X)
    (hprime : ∀ p ∈ S, Prime p) (hbound : ∀ p ∈ S, (q p : ℝ) ≤ X) :
    (S.card : ℝ) ≤ gaussianPrimeCountConstant * X / Real.log X := by
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  by_cases hlarge : 65536 ≤ X
  · exact (card_finite_gaussian_primes_norm_large_le S X hlarge hprime hbound).trans
      (by unfold gaussianPrimeCountConstant; gcongr; norm_num)
  have hcrude := card_finite_gaussian_q_le_real S X (by linarith) hbound
  have hlogle : Real.log X ≤ 65536 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < X by linarith)
    linarith
  apply (le_div_iff₀ hlog).mpr
  have hmul := mul_le_mul_of_nonneg_right hcrude hlog.le
  have hmul' := mul_le_mul_of_nonneg_left hlogle (show 0 ≤ 9 * X by linarith)
  unfold gaussianPrimeCountConstant
  nlinarith

/-- The paper's actual canonical prime counting function at real cutoffs. -/
theorem card_canonicalPrimesLEReal_sieve_le (X : ℝ) (hX : 2 ≤ X) :
    ((canonicalPrimesLEReal X).card : ℝ) ≤ gaussianPrimeCountConstant * X / Real.log X := by
  apply card_finite_gaussian_primes_norm_le (canonicalPrimesLEReal X) X hX
  · intro p hp
    exact ((mem_canonicalPrimesLEReal (by linarith)).mp hp).2.2
  · intro p hp
    exact ((mem_canonicalPrimesLEReal (by linarith)).mp hp).1

theorem card_canonicalPrimesLE_sieve_le (R : ℕ) (hR : 2 ≤ R) :
    ((canonicalPrimesLE R).card : ℝ) ≤
      gaussianPrimeCountConstant * (R : ℝ) / Real.log (R : ℝ) := by
  apply card_finite_gaussian_primes_norm_le (canonicalPrimesLE R) (R : ℝ) (by exact_mod_cast hR)
  · intro p hp
    exact (mem_canonicalPrimesLE.mp hp).2.2
  · intro p hp
    exact_mod_cast (mem_canonicalPrimesLE.mp hp).1

theorem card_canonicalPrimesBandReal_sieve_le (T : ℝ) (hT : 2 ≤ T) :
    ((canonicalPrimesBandReal T).card : ℝ) ≤ gaussianPrimeCountConstant * T / Real.log T := by
  apply card_finite_gaussian_prime_band_le (canonicalPrimesBandReal T) T hT
  · intro p hp
    exact ((mem_canonicalPrimesBandReal (by linarith)).mp hp).2.1
  · intro p hp
    have h := (mem_canonicalPrimesBandReal (by linarith)).mp hp
    exact ⟨h.2.2.1, h.2.2.2.le⟩

/-- The logarithm of two has a convenient elementary positive lower bound. -/
theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h
  exact h

/-- The dyadic prime-band bound used by the local tube incidence estimate. -/
theorem card_finite_gaussian_prime_dyadic_band_le
    (S : Finset GaussianInt) (s : ℕ) (hs : 1 ≤ s)
    (hprime : ∀ p ∈ S, Prime p)
    (hband : ∀ p ∈ S, (2 : ℝ) ^ s ≤ (q p : ℝ) ∧ (q p : ℝ) ≤ (2 : ℝ) ^ (s + 1)) :
    (S.card : ℝ) ≤ (2 * gaussianPrimeCountConstant) * (2 : ℝ) ^ s / (s : ℝ) := by
  have hT : (2 : ℝ) ≤ (2 : ℝ) ^ s := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hs
  have hlog : 0 < Real.log ((2 : ℝ) ^ s) := Real.log_pos (by linarith)
  have hsr : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hlogcmp : (s : ℝ) ≤ 2 * Real.log ((2 : ℝ) ^ s) := by
    rw [Real.log_pow]
    have hm := mul_le_mul_of_nonneg_left half_le_log_two (by positivity : (0 : ℝ) ≤ s)
    nlinarith
  have hcount := card_finite_gaussian_prime_band_le S ((2 : ℝ) ^ s) hT hprime (by
    intro p hp
    have h := hband p hp
    exact ⟨h.1, by simpa [pow_succ, mul_comm] using h.2⟩)
  exact hcount.trans (by
    apply (div_le_div_iff₀ hlog hsr).mpr
    have hm := mul_le_mul_of_nonneg_left hlogcmp
      (show 0 ≤ gaussianPrimeCountConstant * (2 : ℝ) ^ s by unfold gaussianPrimeCountConstant; positivity)
    nlinarith)

/-- The small-prime head budget now has its unconditional asymptotic-form
upper bound, with the actual proved Gaussian prime counting constant. -/
theorem smallPrimeBudget_div_sq_le (H : ℕ) (hH : 0 < H) :
    smallPrimeBudget H / (H : ℝ) ^ 2 ≤
      (3 / 4 : ℝ) + 4 * (2 + Real.log (smallPrimeCutoff H : ℝ)) / (H : ℝ) +
        64 * gaussianPrimeCountConstant / Real.log (smallPrimeCutoff H : ℝ) := by
  apply smallPrimeBudget_div_sq_le_of_prime_count H hH gaussianPrimeCountConstant
  apply card_canonicalPrimesLE_sieve_le
  dsimp [smallPrimeCutoff]
  nlinarith

end FreshGaussian
end AxleModule27
-- END ORIGINAL MODULE FreshGaussian.PrimeCountSieve

-- BEGIN ORIGINAL MODULE FreshGaussian.FiniteCover
section AxleModule28

/-!
# Finite covering and the final choice of scale

These are the finite combinatorial and numerical steps of the supplied paper.
The analytic estimate for the small-prime cover, the tube estimate, and the
boundary certificate remain explicit hypotheses when they are used.
-/

open scoped BigOperators
open Filter

namespace FreshGaussian

/-- The number of points after the first in a finite incidence set. -/
def predCard {α : Type*} (s : Finset α) : ℕ := s.card - 1

/-- This includes the empty-set case. -/
theorem card_le_one_add_predCard {α : Type*} (s : Finset α) :
    s.card ≤ 1 + predCard s := by
  unfold predCard
  omega

/-- Repeated incidences and one possible initial point per index account for
all incidences. The indices need not represent primes. -/
theorem sum_card_le_card_add_sum_predCard {ι α : Type*}
    (F : Finset ι) (X : ι → Finset α) :
    (∑ i ∈ F, (X i).card) ≤ F.card + ∑ i ∈ F, predCard (X i) := by
  calc
    (∑ i ∈ F, (X i).card) ≤ ∑ i ∈ F, (1 + predCard (X i)) := by
      exact Finset.sum_le_sum fun i _ => card_le_one_add_predCard (X i)
    _ = F.card + ∑ i ∈ F, predCard (X i) := by simp [Finset.sum_add_distrib]

/-- The concrete finite-union bound used for the large-prime range. -/
theorem card_biUnion_le_card_add_sum_predCard {ι α : Type*} [DecidableEq α]
    (F : Finset ι) (X : ι → Finset α) :
    (F.biUnion X).card ≤ F.card + ∑ i ∈ F, predCard (X i) :=
  Finset.card_biUnion_le.trans (sum_card_le_card_add_sum_predCard F X)

/-- A bound for the number of indices and a bound for repeat incidences give
an actual cardinality bound for their union. -/
theorem card_biUnion_le_linear {ι α : Type*} [DecidableEq α]
    (F : Finset ι) (X : ι → Finset α) (c C L : ℝ)
    (hindices : (F.card : ℝ) ≤ c * L)
    (hrepeats : (∑ i ∈ F, (predCard (X i) : ℝ)) ≤ C * L) :
    ((F.biUnion X).card : ℝ) ≤ (c + C) * L := by
  have hcount : ((F.biUnion X).card : ℝ) ≤
      (F.card : ℝ) + ∑ i ∈ F, (predCard (X i) : ℝ) := by
    exact_mod_cast card_biUnion_le_card_add_sum_predCard F X
  linarith

/-- The numerical obstruction in the last display of the paper. -/
theorem finite_cover_inequalities_impossible (b H A K L : ℝ)
    (hb : 0 < b) (hK : 0 ≤ K)
    (hcover : b * H ^ 2 ≤ b * A + K * L)
    (hlength : L ≤ 4 * H * b)
    (hscale : A + 4 * K * H < H ^ 2) : False := by
  have htail := mul_le_mul_of_nonneg_left hlength hK
  have hstrict := mul_lt_mul_of_pos_left hscale hb
  nlinarith

/-- A fully finite covering contradiction: `S` covers the small-prime sites,
and the finite union of the `X i` covers the others. No disjointness of the
incidence sets is assumed. -/
theorem finite_cover_impossible {ι α : Type*} [DecidableEq α]
    (U S : Finset α) (F : Finset ι) (X : ι → Finset α)
    (b H : ℕ) (A c C L : ℝ)
    (hb : 0 < b) (hK : 0 ≤ c + C)
    (hsize : U.card = b * H ^ 2)
    (hcover : U ⊆ S ∪ F.biUnion X)
    (hsmall : (S.card : ℝ) ≤ (b : ℝ) * A)
    (hindices : (F.card : ℝ) ≤ c * L)
    (hrepeats : (∑ i ∈ F, (predCard (X i) : ℝ)) ≤ C * L)
    (hlength : L ≤ 4 * (H : ℝ) * b)
    (hscale : A + 4 * (c + C) * H < (H : ℝ) ^ 2) : False := by
  have hcard : U.card ≤ S.card + (F.biUnion X).card :=
    (Finset.card_le_card hcover).trans (Finset.card_union_le S (F.biUnion X))
  have hcardR : (U.card : ℝ) ≤ (S.card : ℝ) + ((F.biUnion X).card : ℝ) := by
    exact_mod_cast hcard
  have hsizeR : (U.card : ℝ) = (b : ℝ) * (H : ℝ) ^ 2 := by
    exact_mod_cast hsize
  have htail := card_biUnion_le_linear F X c C L hindices hrepeats
  apply finite_cover_inequalities_impossible (b : ℝ) (H : ℝ) A (c + C) L
    (by exact_mod_cast hb) hK _ hlength hscale
  linarith

/-- A quantified form of the paper's small-cover ratio estimate. -/
def HasSmallCoverRatio (A : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → 4 ≤ H →
    A H / (H : ℝ) ^ 2 ≤ (3 / 4 : ℝ) + δ

/-- The actual dyadic parameter selection. Its only small-prime hypothesis
is the quantified ratio estimate; `K` may be taken to be `C_T + 9`. -/
theorem exists_dyadic_scale (A : ℕ → ℝ) (K : ℝ) (J₀ : ℕ)
    (hsmall : HasSmallCoverRatio A) :
    ∃ k : ℕ, 2 ≤ k ∧ J₀ ≤ 2 * k + 4 ∧
      A (2 ^ k) + 4 * K * (2 ^ k : ℕ) < ((2 ^ k : ℕ) : ℝ) ^ 2 := by
  obtain ⟨H₀, hH₀⟩ := hsmall (1 / 8) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (32 * K)
  let k := max H₀ (max J₀ (max 2 N))
  have hkH₀ : H₀ ≤ k := le_max_left _ _
  have hkJ₀ : J₀ ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hk2 : 2 ≤ k := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hkN : N ≤ k := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hkpow : k < 2 ^ k := k.lt_two_pow_self
  have hH₀pow : H₀ ≤ 2 ^ k := hkH₀.trans hkpow.le
  have hfour : 4 ≤ 2 ^ k := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2
  have hHpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hlarge : 32 * K < ((2 ^ k : ℕ) : ℝ) := by
    have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
    have hkp : (k : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hkpow
    linarith
  have hratio := hH₀ (2 ^ k) hH₀pow hfour
  have hbudget : A (2 ^ k) ≤ (7 / 8 : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ 2 := by
    have := (div_le_iff₀ (sq_pos_of_pos hHpos)).mp hratio
    norm_num at this ⊢
    exact this
  have hproduct := mul_lt_mul_of_pos_right hlarge hHpos
  refine ⟨k, hk2, by omega, ?_⟩
  nlinarith

/-- The selected block size is even, as required by the block construction. -/
theorem dyadic_scale_even {k : ℕ} (hk : 1 ≤ k) : Even (2 ^ k) := by
  cases k with
  | zero => omega
  | succ k =>
      refine ⟨2 ^ k, ?_⟩
      rw [pow_succ]
      omega

/-- The tube cutoff at this scale is itself exactly dyadic. -/
theorem dyadic_cutoff_identity (k : ℕ) :
    16 * (2 ^ k : ℕ) ^ 2 = 2 ^ (2 * k + 4) := by
  calc
    16 * (2 ^ k : ℕ) ^ 2 = (2 : ℕ) ^ (k * 2) * 2 ^ 4 := by
      rw [pow_mul]
      norm_num
      omega
    _ = 2 ^ (k * 2 + 4) := (pow_add 2 (k * 2) 4).symm
    _ = 2 ^ (2 * k + 4) := by rw [Nat.mul_comm k 2]

/-- The particular error term displayed in the paper. -/
noncomputable def smallCoverError (C H : ℝ) : ℝ :=
  4 * (2 + Real.log (16 * H ^ 2)) / H + 64 * C / Real.log (16 * H ^ 2)

/-- The explicit error tends to zero. This is a numerical theorem and has
no prime-counting assumptions. -/
theorem smallCoverError_tendsto (C : ℝ) :
    Tendsto (smallCoverError C) atTop (nhds 0) := by
  have hlog : Tendsto (fun H : ℝ => Real.log H / H) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hconst : Tendsto (fun H : ℝ => (4 * (2 + Real.log 16)) / H)
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hfirst : Tendsto (fun H : ℝ => 4 * (2 + Real.log (16 * H ^ 2)) / H)
      atTop (nhds 0) := by
    have h := hconst.add (hlog.const_mul 8)
    simp only [mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    rw [Real.log_mul (by norm_num) (pow_pos hH 2).ne', Real.log_pow]
    ring
  have hQ : Tendsto (fun H : ℝ => 16 * H ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop (by norm_num)
  have hsecond : Tendsto (fun H : ℝ => 64 * C / Real.log (16 * H ^ 2))
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hQ)
  change Tendsto (fun H : ℝ => 4 * (2 + Real.log (16 * H ^ 2)) / H +
    64 * C / Real.log (16 * H ^ 2)) atTop (nhds 0)
  simpa using hfirst.add hsecond

/-- The displayed error estimate implies the quantified ratio hypothesis. -/
theorem hasSmallCoverRatio_of_error_bound (A : ℕ → ℝ) (C : ℝ)
    (hA : ∀ H : ℕ, 4 ≤ H →
      A H / (H : ℝ) ^ 2 ≤ (3 / 4 : ℝ) + smallCoverError C H) :
    HasSmallCoverRatio A := by
  intro δ hδ
  have he := (smallCoverError_tendsto C).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun H : ℕ => (H : ℝ)) atTop atTop)
  have hlt : ∀ᶠ H : ℕ in atTop, smallCoverError C H < δ :=
    he.eventually (gt_mem_nhds hδ)
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.1 hlt
  refine ⟨H₀, fun H hH hfour => ?_⟩
  exact (hA H hfour).trans (by linarith [hH₀ H hH])

end FreshGaussian
end AxleModule28
-- END ORIGINAL MODULE FreshGaussian.FiniteCover

-- BEGIN ORIGINAL MODULE FreshGaussian.ParameterChoice
section AxleModule29

/-! The final dyadic scale is selected from the actual Gaussian small-prime
budget and the unconditional prime-counting theorem. -/

namespace FreshGaussian

/-- The actual small-prime budget satisfies the quantified ratio estimate. -/
theorem smallPrimeBudget_hasSmallCoverRatio : HasSmallCoverRatio smallPrimeBudget := by
  apply hasSmallCoverRatio_of_error_bound smallPrimeBudget gaussianPrimeCountConstant
  intro H hH
  have h := smallPrimeBudget_div_sq_le H (by omega)
  simpa only [smallCoverError, smallPrimeCutoff, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow, add_assoc] using h

/-- The single dyadic block scale used in the final covering contradiction. -/
theorem exists_smallPrimeBudget_dyadic_scale (CT : ℝ) (J₀ : ℕ) :
    ∃ k : ℕ, 2 ≤ k ∧ J₀ ≤ 2 * k + 4 ∧
      smallPrimeBudget (2 ^ k) + 4 * (CT + 9) * (2 ^ k : ℕ) <
        ((2 ^ k : ℕ) : ℝ) ^ 2 :=
  exists_dyadic_scale smallPrimeBudget (CT + 9) J₀ smallPrimeBudget_hasSmallCoverRatio

end FreshGaussian
end AxleModule29
-- END ORIGINAL MODULE FreshGaussian.ParameterChoice

-- BEGIN ORIGINAL MODULE FreshGaussian.MainAssembly
section AxleModule30

namespace FreshGaussian

open scoped BigOperators

/-- The precise finite tube estimate needed by the covering argument. -/
def LargePrimeTubeBound (CT : ℝ) (J₀ : ℕ) : Prop :=
  ∀ J : ℕ, J₀ ≤ J → ∀ N : ℕ, 1 ≤ N → ∀ f : UnitMeshCurve N,
    ∀ W : ℝ, 0 ≤ W → W ≤ Real.sqrt ((2 : ℝ) ^ J) / 4 →
    ∀ F : Finset GaussianInt, ∀ X : GaussianInt → Finset GaussianInt,
    (∀ p ∈ F, Canonical p ∧ Prime p ∧ (2 : ℝ) ^ J ≤ (q p : ℝ)) →
    (∀ p ∈ F, ∀ z ∈ X p, p ^ 2 ∣ z) →
    (∀ p ∈ F, ∀ z ∈ X p, (z : ℂ) ∈ curveTube f W) →
    (∑ p ∈ F, (((X p).card - 1 : ℕ) : ℝ)) ≤ CT * (N : ℝ)

/-- All geometric and arithmetic ingredients are actual theorems here.
The single explicit input is the finite tube estimate, supplied separately. -/
theorem main_of_largePrimeTubeBound (CT : ℝ) (hCT : 0 < CT) (J₀ : ℕ)
    (htube : LargePrimeTubeBound CT J₀) : MainStatement := by
  classical
  obtain ⟨k, hk, hJ, hparam⟩ := exists_smallPrimeBudget_dyadic_scale CT J₀
  let H : ℕ := 2 ^ k
  have hH : 4 ≤ H := by
    dsimp [H]
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have heven : Even H := dyadic_scale_even (k := k) (by omega)
  have hQNat : smallPrimeCutoff H = 2 ^ (2 * k + 4) := by
    simpa only [smallPrimeCutoff, H] using dyadic_cutoff_identity k
  have hQreal : (2 : ℝ) ^ (2 * k + 4) = (smallPrimeCutoff H : ℝ) := by
    exact_mod_cast hQNat.symm
  have hwidth : (H : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ (2 * k + 4)) / 4 := by
    rw [hQreal]
    have heq : (smallPrimeCutoff H : ℝ) = (4 * (H : ℝ)) ^ 2 := by
      simp only [smallPrimeCutoff, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      ring
    rw [heq, Real.sqrt_sq (by positivity)]
    norm_num
  have hInfinite : (goodBlockComponent H).Infinite := by
    intro hfinite
    obtain ⟨L, f, B, hB, _hbad, hsize, hLlower, hLupper, hUtube, hUbad⟩ :=
      finite_goodBlockComponent_boundary_certificate H hH heven hfinite
    let U := B.biUnion (blockSites H)
    let Q := smallPrimeCutoff H
    let P := (canonicalPrimesLE L).filter (fun p => Q ≤ q p)
    let X := fun p : GaussianInt => U.filter (fun z => p ^ 2 ∣ z)
    let S := primeSquareCover U (canonicalPrimesLE Q)
    have hL : 1 ≤ L := by omega
    have hP : ∀ p ∈ P, Canonical p ∧ Prime p ∧
        (2 : ℝ) ^ (2 * k + 4) ≤ (q p : ℝ) := by
      intro p hp
      obtain ⟨hpL, hpQ⟩ := Finset.mem_filter.mp hp
      have hp' := mem_canonicalPrimesLE.mp hpL
      refine ⟨hp'.2.1, hp'.2.2, ?_⟩
      rw [hQreal]
      exact_mod_cast hpQ
    have hlattice : ∀ p ∈ P, ∀ z ∈ X p, p ^ 2 ∣ z := by
      intro p _ z hz
      exact (Finset.mem_filter.mp hz).2
    have htubex : ∀ p ∈ P, ∀ z ∈ X p, (z : ℂ) ∈ curveTube f H := by
      intro p _ z hz
      exact hUtube z (Finset.mem_filter.mp hz).1
    have hrepeats := htube (2 * k + 4) hJ L hL f H (by positivity)
      hwidth P X hP hlattice htubex
    have hindices : (P.card : ℝ) ≤ 9 * (L : ℝ) := by
      have hc : P.card ≤ (canonicalPrimesLE L).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      exact_mod_cast hc.trans (card_canonicalPrimesLE_le L hL)
    have hcover : U ⊆ S ∪ P.biUnion X := by
      intro z hz
      have hzb := hUbad z hz
      obtain ⟨p, hpL, hpdvd⟩ := exists_mem_canonicalPrimesLE_sq_dvd hzb.1 hzb.2.1 hzb.2.2.2
      by_cases hpQ : q p ≤ Q
      · apply Finset.mem_union.mpr
        left
        apply mem_primeSquareCover.mpr
        refine ⟨hz, p, ?_, hpdvd⟩
        have hp' := mem_canonicalPrimesLE.mp hpL
        exact mem_canonicalPrimesLE.mpr ⟨hpQ, hp'.2.1, hp'.2.2⟩
      · apply Finset.mem_union.mpr
        right
        apply Finset.mem_biUnion.mpr
        exact ⟨p, Finset.mem_filter.mpr ⟨hpL, by omega⟩,
          Finset.mem_filter.mpr ⟨hz, hpdvd⟩⟩
    have hsmall : (S.card : ℝ) ≤ (B.card : ℝ) * smallPrimeBudget H := by
      exact card_blocks_small_prime_sq_cover_le H Q B
    have hLupper' : (L : ℝ) ≤ 4 * (H : ℝ) * (B.card : ℝ) := by
      exact_mod_cast hLupper
    have hscale : smallPrimeBudget H + 4 * (9 + CT) * (H : ℝ) < (H : ℝ) ^ 2 := by
      simpa only [H, add_comm CT 9] using hparam
    exact finite_cover_impossible U S P X B.card H (smallPrimeBudget H) 9 CT L
      (Finset.card_pos.mpr hB) (by linarith) hsize hcover hsmall hindices hrepeats hLupper' hscale
  refine ⟨3 * H, by omega, ?_⟩
  exact percolates_of_infinite_goodBlockComponent H hH hInfinite

end FreshGaussian
end AxleModule30
-- END ORIGINAL MODULE FreshGaussian.MainAssembly

-- BEGIN ORIGINAL MODULE FreshGaussian.IntegerGrids
section AxleModule31

/-!
# The paper's two integer dyadic grids

Only nonnegative levels occur.  A recursive integer offset avoids introducing
rational endpoints; `three_mul_gridOffset` identifies it with the formula in
the paper.  Grid labels `0` and `1` give the two grids used there.
-/

namespace FreshGaussian

/-- The integer length of a cell at nonnegative level `n`. -/
def dyadicScale (n : ℕ) : ℤ := 2 ^ n

/-- Integer version of `j * (((-2)^n - 1) / 3)`. -/
def gridOffset : ℕ → ℤ → ℤ
  | 0, _ => 0
  | n + 1, j => gridOffset n j - j * (-2) ^ n

/-- The `m`th endpoint of the level `n` grid labelled by `j`. -/
def gridEndpoint (n : ℕ) (j m : ℤ) : ℤ :=
  gridOffset n j + m * dyadicScale n

/-- A closed cell of an integer dyadic grid. -/
def gridCell (n : ℕ) (j m : ℤ) : Set ℝ :=
  Set.Icc (gridEndpoint n j m : ℝ) (gridEndpoint n j (m + 1) : ℝ)

@[simp] theorem dyadicScale_zero : dyadicScale 0 = 1 := rfl

@[simp] theorem dyadicScale_succ (n : ℕ) :
    dyadicScale (n + 1) = 2 * dyadicScale n := by
  simp [dyadicScale, pow_succ, mul_comm]

theorem dyadicScale_pos (n : ℕ) : 0 < dyadicScale n := by
  exact pow_pos (by norm_num) n

@[simp] theorem gridOffset_zero (j : ℤ) : gridOffset 0 j = 0 := rfl

@[simp] theorem gridOffset_succ (n : ℕ) (j : ℤ) :
    gridOffset (n + 1) j - gridOffset n j = -j * (-2) ^ n := by
  simp only [gridOffset]
  ring

@[simp] theorem gridOffset_label_zero (n : ℕ) : gridOffset n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [gridOffset, ih]

/-- This identity proves both the explicit paper formula and its integrality. -/
theorem three_mul_gridOffset (n : ℕ) (j : ℤ) :
    3 * gridOffset n j = j * ((-2) ^ n - 1) := by
  induction n with
  | zero => simp [gridOffset]
  | succ n ih =>
    simp only [gridOffset, mul_sub, ih, pow_succ]
    ring

/-- The quotient formula is exact because the numerator is divisible by three. -/
theorem gridOffset_eq_div (n : ℕ) (j : ℤ) :
    gridOffset n j = (j * ((-2) ^ n - 1)) / 3 := by
  rw [← three_mul_gridOffset]
  omega

theorem three_dvd_offset_numerator (n : ℕ) :
    (3 : ℤ) ∣ (-2) ^ n - 1 := by
  exact ⟨gridOffset n 1, by simpa [mul_comm] using (three_mul_gridOffset n 1).symm⟩

@[simp] theorem gridEndpoint_zero_level (j m : ℤ) :
    gridEndpoint 0 j m = m := by
  simp [gridEndpoint]

@[simp] theorem gridEndpoint_label_zero (n : ℕ) (m : ℤ) :
    gridEndpoint n 0 m = m * dyadicScale n := by
  simp [gridEndpoint]

theorem gridEndpoint_step (n : ℕ) (j m : ℤ) :
    gridEndpoint n j (m + 1) - gridEndpoint n j m = dyadicScale n := by
  dsimp [gridEndpoint]
  ring

theorem gridEndpoint_strictMono (n : ℕ) (j : ℤ) :
    StrictMono (gridEndpoint n j) := by
  intro m k hmk
  dsimp [gridEndpoint]
  have h := mul_lt_mul_of_pos_right hmk (dyadicScale_pos n)
  linarith

theorem neg_two_pow (n : ℕ) :
    (-2 : ℤ) ^ n = (-1) ^ n * dyadicScale n := by
  simp [dyadicScale, ← mul_pow]

/-- Successive offsets are congruent modulo the finer cell length. -/
theorem dyadicScale_dvd_offset_step (n : ℕ) (j : ℤ) :
    dyadicScale n ∣ gridOffset (n + 1) j - gridOffset n j := by
  refine ⟨-j * (-1) ^ n, ?_⟩
  rw [gridOffset_succ, neg_two_pow]
  ring

/-- Index of the first child in the finer level. -/
def firstChildIndex (n : ℕ) (j m : ℤ) : ℤ :=
  2 * m - j * (-1) ^ n

/-- Every coarse endpoint is an endpoint of the preceding level. -/
theorem gridEndpoint_succ (n : ℕ) (j m : ℤ) :
    gridEndpoint (n + 1) j m =
      gridEndpoint n j (firstChildIndex n j m) := by
  simp only [gridEndpoint, gridOffset, dyadicScale_succ, firstChildIndex]
  rw [neg_two_pow]
  ring

theorem gridEndpoint_succ_right (n : ℕ) (j m : ℤ) :
    gridEndpoint (n + 1) j (m + 1) =
      gridEndpoint n j (firstChildIndex n j m + 2) := by
  rw [gridEndpoint_succ]
  congr 1
  simp [firstChildIndex]
  ring

/-- A level `n+1` cell is precisely the union of its two level `n` children. -/
theorem gridCell_eq_children (n : ℕ) (j m : ℤ) :
    gridCell (n + 1) j m =
      gridCell n j (firstChildIndex n j m) ∪
      gridCell n j (firstChildIndex n j m + 1) := by
  have hmid : (gridEndpoint n j (firstChildIndex n j m) : ℝ) ≤
      (gridEndpoint n j (firstChildIndex n j m + 1) : ℝ) := by
    exact_mod_cast (gridEndpoint_strictMono n j (by omega :
      firstChildIndex n j m < firstChildIndex n j m + 1)).le
  have hright : (gridEndpoint n j (firstChildIndex n j m + 1) : ℝ) ≤
      (gridEndpoint n j (firstChildIndex n j m + 2) : ℝ) := by
    exact_mod_cast (gridEndpoint_strictMono n j (by omega :
      firstChildIndex n j m + 1 < firstChildIndex n j m + 2)).le
  simp only [gridCell, gridEndpoint_succ]
  have hidx : firstChildIndex n j (m + 1) = firstChildIndex n j m + 2 := by
    simp [firstChildIndex]
    ring
  rw [hidx]
  simpa only [add_assoc, one_add_one_eq_two] using
    (Set.Icc_union_Icc_eq_Icc hmid hright).symm


/-- The second grid's representative residue in one period. -/
def secondGridResidue (n : ℕ) : ℤ :=
  if Even n then gridOffset n 1 else gridOffset n 1 + dyadicScale n

theorem three_mul_secondGridResidue_even {n : ℕ} (hn : Even n) :
    3 * secondGridResidue n = dyadicScale n - 1 := by
  simp only [secondGridResidue, ite_eq_left hn]
  rw [three_mul_gridOffset]
  simpa [dyadicScale] using congrArg (fun z : ℤ => z - 1) (hn.neg_pow (2 : ℤ))

theorem three_mul_secondGridResidue_odd {n : ℕ} (hn : Odd n) :
    3 * secondGridResidue n = 2 * dyadicScale n - 1 := by
  have hne : ¬Even n := Nat.not_even_iff_odd.mpr hn
  simp only [secondGridResidue, ite_eq_right hne, mul_add, three_mul_gridOffset, one_mul]
  have hp : (-2 : ℤ) ^ n = -dyadicScale n := by
    simpa [dyadicScale] using hn.neg_pow (2 : ℤ)
  rw [hp]
  ring

theorem secondGridResidue_even_eq {n : ℕ} (hn : Even n) :
    secondGridResidue n = (dyadicScale n - 1) / 3 := by
  have h := three_mul_secondGridResidue_even hn
  omega

theorem secondGridResidue_odd_eq {n : ℕ} (hn : Odd n) :
    secondGridResidue n = (2 * dyadicScale n - 1) / 3 := by
  have h := three_mul_secondGridResidue_odd hn
  omega

/-- The explicit even and odd residues lie between one quarter and three quarters. -/
theorem secondGridResidue_bounds {n : ℕ} (hn : 4 ≤ dyadicScale n) :
    dyadicScale n ≤ 4 * secondGridResidue n ∧
      4 * secondGridResidue n ≤ 3 * dyadicScale n := by
  rcases Nat.even_or_odd n with he | ho
  · have h := three_mul_secondGridResidue_even he
    omega
  · have h := three_mul_secondGridResidue_odd ho
    omega

/-- The chosen residue differs from the explicit offset by one period at odd levels. -/
theorem gridEndpoint_second_residue (n : ℕ) (m : ℤ) :
    ∃ k : ℤ, gridEndpoint n 1 m = secondGridResidue n + k * dyadicScale n := by
  by_cases hn : Even n
  · exact ⟨m, by simp [gridEndpoint, secondGridResidue, hn]⟩
  · refine ⟨m - 1, ?_⟩
    simp only [gridEndpoint, secondGridResidue, ite_eq_right hn]
    ring

/-- Endpoints belonging to different grids are separated by at least a quarter period. -/
theorem cross_grid_endpoint_separation {n : ℕ} (hn : 4 ≤ dyadicScale n)
    (m k : ℤ) :
    dyadicScale n ≤ 4 * |gridEndpoint n 1 k - gridEndpoint n 0 m| := by
  obtain ⟨r, hr⟩ := gridEndpoint_second_residue n k
  obtain ⟨hlo, hhi⟩ := secondGridResidue_bounds hn
  have hp := dyadicScale_pos n
  rw [hr, gridEndpoint_label_zero]
  have heq : secondGridResidue n + r * dyadicScale n - m * dyadicScale n =
      secondGridResidue n + (r - m) * dyadicScale n := by ring
  rw [heq]
  by_cases h : 0 ≤ r - m
  · have hprod : 0 ≤ (r - m) * dyadicScale n := mul_nonneg h hp.le
    have hnonneg : 0 ≤ secondGridResidue n + (r - m) * dyadicScale n := by omega
    rw [abs_of_nonneg hnonneg]
    omega
  · have hneg : r - m ≤ -1 := by omega
    have hprod : (r - m) * dyadicScale n ≤ -dyadicScale n := by
      nlinarith only [hneg, hp]
    have hnonpos : secondGridResidue n + (r - m) * dyadicScale n ≤ 0 := by omega
    rw [abs_of_nonpos hnonpos]
    omega


/-- An interval with no lattice endpoint lies strictly inside one lattice cell. -/
theorem lattice_capture_of_no_endpoint {a l x y : ℝ} (hl : 0 < l) (hxy : x ≤ y)
    (hfree : ∀ m : ℤ, a + m * l ∉ Set.Icc x y) :
    ∃ m : ℤ, a + m * l < x ∧ y < a + (m + 1) * l := by
  let m : ℤ := ⌊(x - a) / l⌋
  have hfloor : (m : ℝ) ≤ (x - a) / l := Int.floor_le _
  have hceil : (x - a) / l < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hleft : a + (m : ℝ) * l ≤ x := by
    have := (le_div_iff₀ hl).mp hfloor
    linarith
  have hright : x < a + ((m : ℝ) + 1) * l := by
    have := (div_lt_iff₀ hl).mp hceil
    nlinarith
  refine ⟨m, ?_, ?_⟩
  · by_contra hn
    have heq : a + (m : ℝ) * l = x := by linarith
    exact hfree m (by rw [heq]; exact ⟨le_rfl, hxy⟩)
  · by_contra hn
    have hle : a + ((m : ℝ) + 1) * l ≤ y := by linarith
    exact hfree (m + 1) (by push_cast; exact ⟨hright.le, hle⟩)

/-- Endpoint-free intervals are captured by a single cell of either integer grid. -/
theorem grid_capture_of_no_endpoint {n : ℕ} {j : ℤ} {x y : ℝ} (hxy : x ≤ y)
    (hfree : ∀ m : ℤ, (gridEndpoint n j m : ℝ) ∉ Set.Icc x y) :
    ∃ m : ℤ, (gridEndpoint n j m : ℝ) < x ∧
      y < (gridEndpoint n j (m + 1) : ℝ) := by
  have hl : 0 < (dyadicScale n : ℝ) := by exact_mod_cast dyadicScale_pos n
  have hfree' : ∀ m : ℤ,
      (gridOffset n j : ℝ) + (m : ℝ) * (dyadicScale n : ℝ) ∉ Set.Icc x y := by
    intro m
    simpa only [gridEndpoint, Int.cast_add, Int.cast_mul] using hfree m
  obtain ⟨m, hm⟩ := lattice_capture_of_no_endpoint hl hxy hfree'
  exact ⟨m, by simpa only [gridEndpoint, Int.cast_add, Int.cast_mul, Int.cast_one] using hm⟩

/--
The deterministic two-grid rule of the paper.  The lower scale bound alone
suffices for capture; the additional upper bound in the paper selects its scale.
-/
theorem two_grid_capture {n : ℕ} {x y d : ℝ} (hd : 2 ≤ d)
    (hlen : y - x = d) (hscale : 8 * d ≤ (dyadicScale n : ℝ)) :
    ∃ j : ℤ, (j = 0 ∨ j = 1) ∧ ∃ m : ℤ,
      (gridEndpoint n j m : ℝ) < x ∧ y < (gridEndpoint n j (m + 1) : ℝ) := by
  have hxy : x ≤ y := by linarith
  have hn : 4 ≤ dyadicScale n := by
    have hreal : (4 : ℝ) ≤ (dyadicScale n : ℝ) := by linarith
    exact_mod_cast hreal
  by_cases hzero : ∀ m : ℤ, (gridEndpoint n 0 m : ℝ) ∉ Set.Icc x y
  · exact ⟨0, Or.inl rfl, grid_capture_of_no_endpoint hxy hzero⟩
  · push Not at hzero
    obtain ⟨m, hm⟩ := hzero
    have hone : ∀ k : ℤ, (gridEndpoint n 1 k : ℝ) ∉ Set.Icc x y := by
      intro k hk
      have hsep : (dyadicScale n : ℝ) ≤
          4 * |(gridEndpoint n 1 k : ℝ) - (gridEndpoint n 0 m : ℝ)| := by
        exact_mod_cast cross_grid_endpoint_separation hn m k
      have hdist : |(gridEndpoint n 1 k : ℝ) - (gridEndpoint n 0 m : ℝ)| ≤ d := by
        apply abs_le.mpr
        constructor <;> linarith [hm.1, hm.2, hk.1, hk.2]
      linarith
    exact ⟨1, Or.inr rfl, grid_capture_of_no_endpoint hxy hone⟩


/-- Set-theoretic form of strict containment in the two-grid rule. -/
theorem two_grid_capture_set {n : ℕ} {x y d : ℝ} (hd : 2 ≤ d)
    (hlen : y - x = d) (hscale : 8 * d ≤ (dyadicScale n : ℝ)) :
    ∃ j : ℤ, (j = 0 ∨ j = 1) ∧ ∃ m : ℤ,
      Set.Icc x y ⊆ Set.Ioo (gridEndpoint n j m : ℝ)
        (gridEndpoint n j (m + 1) : ℝ) := by
  obtain ⟨j, hj, m, hl, hr⟩ := two_grid_capture hd hlen hscale
  refine ⟨j, hj, m, ?_⟩
  intro t ht
  exact ⟨lt_of_lt_of_le hl ht.1, lt_of_le_of_lt ht.2 hr⟩


/-- A nonnegative dyadic level with the scale prescribed by the paper always exists. -/
theorem exists_capture_scale {d : ℝ} (hd : 2 ≤ d) :
    ∃ n : ℕ, 8 * d ≤ (dyadicScale n : ℝ) ∧ (dyadicScale n : ℝ) < 16 * d := by
  have hcast (n : ℕ) : (dyadicScale n : ℝ) = (2 : ℝ) ^ n := by
    simp [dyadicScale]
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (by linarith : (1 : ℝ) ≤ 8 * d)
    (by norm_num : (1 : ℝ) < 2)
  by_cases heq : (2 : ℝ) ^ n = 8 * d
  · refine ⟨n, ?_, ?_⟩ <;> rw [hcast n] <;> linarith
  · refine ⟨n + 1, ?_, ?_⟩
    · rw [hcast]
      exact hn'.le
    · rw [hcast, pow_succ]
      have hlt : (2 : ℝ) ^ n < 8 * d := lt_of_le_of_ne hn heq
      nlinarith

/-- The covering rule with the level, grid, and cell all supplied existentially. -/
theorem exists_two_grid_capture {x y d : ℝ} (hd : 2 ≤ d) (hlen : y - x = d) :
    ∃ n : ℕ, 8 * d ≤ (dyadicScale n : ℝ) ∧ (dyadicScale n : ℝ) < 16 * d ∧
      ∃ j : ℤ, (j = 0 ∨ j = 1) ∧ ∃ m : ℤ,
        Set.Icc x y ⊆ Set.Ioo (gridEndpoint n j m : ℝ)
          (gridEndpoint n j (m + 1) : ℝ) := by
  obtain ⟨n, hn, hn'⟩ := exists_capture_scale hd
  exact ⟨n, hn, hn', two_grid_capture_set hd hlen hn⟩

end FreshGaussian
end AxleModule31
-- END ORIGINAL MODULE FreshGaussian.IntegerGrids

-- BEGIN ORIGINAL MODULE FreshGaussian.FiniteEnergy
section AxleModule32

/-!
# Finite midpoint and interpolation energy

This file independently formalizes the finite algebra in the finite interpolation
energy section of `gaussian_squarefree_qualitative.tex`.  The dyadic tree below
uses integer vertices directly and terminates at unit intervals. A recursive
deviation envelope gives a finite interpolation-energy bound from the midpoint
energy budget.
-/

namespace FreshGaussian

open scoped BigOperators
noncomputable section

/-- The parallelogram identity in the normalization used for midpoint defects. -/
theorem midpoint_parallelogram (a m b : ℂ) :
    ‖m - a‖ ^ 2 + ‖b - m‖ ^ 2 =
      ‖b - a‖ ^ 2 / 2 + 2 * ‖m - (a + b) / 2‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re,
    Complex.div_im]
  norm_num
  ring

/-- Splitting an interval of length `L` produces four times its defect energy. -/
theorem midpoint_energy_identity (a m b : ℂ) (L : ℝ) (hL : L ≠ 0) :
    ‖m - a‖ ^ 2 / (L / 2) + ‖b - m‖ ^ 2 / (L / 2) - ‖b - a‖ ^ 2 / L =
      4 * (‖m - (a + b) / 2‖ ^ 2 / L) := by
  have h := midpoint_parallelogram a m b
  have h' : 2 * (‖m - a‖ ^ 2 + ‖b - m‖ ^ 2) - ‖b - a‖ ^ 2 =
      4 * ‖m - (a + b) / 2‖ ^ 2 := by linarith
  calc
    _ = (2 * (‖m - a‖ ^ 2 + ‖b - m‖ ^ 2) - ‖b - a‖ ^ 2) / L := by
      field_simp
    _ = _ := by rw [h']; ring

/-- Endpoint energy of the integer dyadic interval `[k*2^n,(k+1)*2^n]`. -/
def dyadicEndpointEnergy (v : ℕ → ℂ) (n k : ℕ) : ℝ :=
  ‖v ((k + 1) * 2 ^ n) - v (k * 2 ^ n)‖ ^ 2 / (2 : ℝ) ^ n

/-- Defect energy at the root of an interval whose children have length `2^n`. -/
def dyadicRootDefect (v : ℕ → ℂ) (n k : ℕ) : ℝ :=
  ‖v ((2 * k + 1) * 2 ^ n) -
    (v (k * 2 ^ (n + 1)) + v ((k + 1) * 2 ^ (n + 1))) / 2‖ ^ 2 /
      (2 : ℝ) ^ (n + 1)

/-- Sum of unit-edge energies in the finite descendant tree. -/
def dyadicLeafEnergy (v : ℕ → ℂ) : ℕ → ℕ → ℝ
  | 0, k => ‖v (k + 1) - v k‖ ^ 2
  | n + 1, k => dyadicLeafEnergy v n (2 * k) + dyadicLeafEnergy v n (2 * k + 1)

/-- Sum of defect energies at all nonleaf nodes of the finite tree. -/
def dyadicDefectEnergy (v : ℕ → ℂ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, k => dyadicRootDefect v n k +
      dyadicDefectEnergy v n (2 * k) + dyadicDefectEnergy v n (2 * k + 1)

theorem dyadicEndpointEnergy_nonneg (v : ℕ → ℂ) (n k : ℕ) :
    0 ≤ dyadicEndpointEnergy v n k := by
  unfold dyadicEndpointEnergy
  positivity

theorem dyadicRootDefect_nonneg (v : ℕ → ℂ) (n k : ℕ) :
    0 ≤ dyadicRootDefect v n k := by
  unfold dyadicRootDefect
  positivity

theorem dyadicDefectEnergy_nonneg (v : ℕ → ℂ) (n k : ℕ) :
    0 ≤ dyadicDefectEnergy v n k := by
  induction n generalizing k with
  | zero => simp [dyadicDefectEnergy]
  | succ n ih =>
      exact add_nonneg (add_nonneg (dyadicRootDefect_nonneg v n k) (ih _)) (ih _)

/-- The exact one-step identity before telescoping over the finite tree. -/
theorem dyadic_energy_split (v : ℕ → ℂ) (n k : ℕ) :
    dyadicEndpointEnergy v n (2 * k) + dyadicEndpointEnergy v n (2 * k + 1) =
      dyadicEndpointEnergy v (n + 1) k + 4 * dyadicRootDefect v n k := by
  have h := midpoint_energy_identity (v (k * 2 ^ (n + 1)))
    (v ((2 * k + 1) * 2 ^ n)) (v ((k + 1) * 2 ^ (n + 1)))
    ((2 : ℝ) ^ (n + 1)) (by positivity)
  have ha : (2 * k) * 2 ^ n = k * 2 ^ (n + 1) := by
    rw [pow_succ]
    ring
  have hb : (2 * k + 1 + 1) * 2 ^ n = (k + 1) * 2 ^ (n + 1) := by
    rw [pow_succ]
    ring
  have hL : (2 : ℝ) ^ (n + 1) / 2 = (2 : ℝ) ^ n := by
    rw [pow_succ]
    ring
  unfold dyadicEndpointEnergy dyadicRootDefect
  rw [ha, hb]
  rw [hL] at h
  linarith

/-- Exact telescoping: no infinite sum or limiting operation occurs. -/
theorem dyadic_tree_energy_identity (v : ℕ → ℂ) (n k : ℕ) :
    dyadicLeafEnergy v n k =
      dyadicEndpointEnergy v n k + 4 * dyadicDefectEnergy v n k := by
  induction n generalizing k with
  | zero => simp [dyadicLeafEnergy, dyadicEndpointEnergy, dyadicDefectEnergy]
  | succ n ih =>
      simp only [dyadicLeafEnergy, dyadicDefectEnergy, ih]
      have h := dyadic_energy_split v n k
      linarith

/-- The recursively defined leaf energy is exactly a finite sum of unit edges. -/
theorem dyadic_leaf_energy_eq_sum (v : ℕ → ℂ) (n k : ℕ) :
    dyadicLeafEnergy v n k =
      ∑ i ∈ Finset.range (2 ^ n),
        ‖v (k * 2 ^ n + i + 1) - v (k * 2 ^ n + i)‖ ^ 2 := by
  induction n generalizing k with
  | zero => simp [dyadicLeafEnergy]
  | succ n ih =>
      rw [dyadicLeafEnergy, ih, ih]
      have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
      rw [hp, Finset.sum_range_add]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        have ha : 2 * k * 2 ^ n + i = k * (2 ^ n + 2 ^ n) + i := by ring
        rw [ha]
      · apply Finset.sum_congr rfl
        intro i _
        have ha : (2 * k + 1) * 2 ^ n + i = k * (2 ^ n + 2 ^ n) + (2 ^ n + i) := by
          ring
        rw [ha]

/-- The finite analogue of (E1): total midpoint energy is at most a quarter
of the energy of the unit edges. -/
theorem dyadic_defect_le_leaf_quarter (v : ℕ → ℂ) (n k : ℕ) :
    dyadicDefectEnergy v n k ≤ dyadicLeafEnergy v n k / 4 := by
  have h := dyadic_tree_energy_identity v n k
  have hn := dyadicEndpointEnergy_nonneg v n k
  linarith

/-- Unit-speed vertices give at most one unit of energy per leaf. -/
theorem dyadic_leaf_energy_le_length (v : ℕ → ℂ)
    (hv : ∀ k, ‖v (k + 1) - v k‖ ≤ 1) (n k : ℕ) :
    dyadicLeafEnergy v n k ≤ (2 : ℝ) ^ n := by
  induction n generalizing k with
  | zero =>
      simp only [dyadicLeafEnergy, pow_zero]
      have hn := norm_nonneg (v (k + 1) - v k)
      nlinarith [hv k]
  | succ n ih =>
      simp only [dyadicLeafEnergy, pow_succ]
      linarith [ih (2 * k), ih (2 * k + 1)]

theorem dyadic_defect_energy_le_length_quarter (v : ℕ → ℂ)
    (hv : ∀ k, ‖v (k + 1) - v k‖ ≤ 1) (n k : ℕ) :
    dyadicDefectEnergy v n k ≤ (2 : ℝ) ^ n / 4 := by
  have h₁ := dyadic_defect_le_leaf_quarter v n k
  have h₂ := dyadic_leaf_energy_le_length v hv n k
  linarith

/-- A unit-speed curve which stops after `N` steps has at most `N` units of
energy in any initial finite collection of unit edges. -/
theorem unit_edge_energy_sum_le_support (v : ℕ → ℂ) (N M : ℕ)
    (hv : ∀ k < N, ‖v (k + 1) - v k‖ ≤ 1)
    (hstop : ∀ k, N ≤ k → v (k + 1) = v k) :
    ∑ i ∈ Finset.range M, ‖v (i + 1) - v i‖ ^ 2 ≤ (N : ℝ) := by
  have hmin : ∀ M, (∑ i ∈ Finset.range M, ‖v (i + 1) - v i‖ ^ 2) ≤
      (min M N : ℕ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
        rw [Finset.sum_range_succ]
        by_cases hm : M < N
        · have hm' : M + 1 ≤ N := hm
          have hs : ‖v (M + 1) - v M‖ ^ 2 ≤ 1 := by
            have hn := norm_nonneg (v (M + 1) - v M)
            nlinarith [hv M hm]
          simpa only [Nat.min_eq_left hm.le, Nat.min_eq_left hm', Nat.cast_add,
            Nat.cast_one] using add_le_add ih hs
        · have hNM : N ≤ M := Nat.le_of_not_gt hm
          simpa only [hstop M hNM, sub_self, norm_zero, zero_pow (by omega : 2 ≠ 0),
            add_zero, Nat.min_eq_right hNM, Nat.min_eq_right (hNM.trans (Nat.le_succ M))]
            using ih
  exact (hmin M).trans (by exact_mod_cast Nat.min_le_right M N)

/-- The support budget applies to every finite dyadic subtree, including those
whose right endpoint lies beyond the last moving unit edge. -/
theorem dyadic_leaf_energy_le_support (v : ℕ → ℂ) (N : ℕ)
    (hv : ∀ k < N, ‖v (k + 1) - v k‖ ≤ 1)
    (hstop : ∀ k, N ≤ k → v (k + 1) = v k) (n k : ℕ) :
    dyadicLeafEnergy v n k ≤ (N : ℝ) := by
  have hsum := unit_edge_energy_sum_le_support v N (k * 2 ^ n + 2 ^ n) hv hstop
  rw [Finset.sum_range_add] at hsum
  have hp : 0 ≤ ∑ i ∈ Finset.range (k * 2 ^ n), ‖v (i + 1) - v i‖ ^ 2 := by
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [dyadic_leaf_energy_eq_sum]
  linarith

/-- The paper's `N/4` midpoint budget for a finite integer dyadic subtree. -/
theorem dyadic_defect_energy_le_support_quarter (v : ℕ → ℂ) (N : ℕ)
    (hv : ∀ k < N, ‖v (k + 1) - v k‖ ≤ 1)
    (hstop : ∀ k, N ≤ k → v (k + 1) = v k) (n k : ℕ) :
    dyadicDefectEnergy v n k ≤ (N : ℝ) / 4 := by
  have h₁ := dyadic_defect_le_leaf_quarter v n k
  have h₂ := dyadic_leaf_energy_le_support v N hv hstop n k
  linarith

/-- The chord parameter is real; no analytic limiting operation is involved. -/
def complexChord (a b : ℂ) (t : ℝ) : ℂ :=
  (1 - (t : ℂ)) * a + (t : ℂ) * b

theorem complexChord_midpoint_left (a m b : ℂ) (t : ℝ) :
    complexChord a m (2 * t) - complexChord a b t =
      ((2 * t : ℝ) : ℂ) * (m - (a + b) / 2) := by
  unfold complexChord
  push_cast
  ring

theorem complexChord_midpoint_right (a m b : ℂ) (t : ℝ) :
    complexChord m b (2 * t - 1) - complexChord a b t =
      ((2 - 2 * t : ℝ) : ℂ) * (m - (a + b) / 2) := by
  unfold complexChord
  push_cast
  ring

/-- Recursively subdividing reaches the prescribed unit-mesh chords after
exactly `n` steps. The parameter lies in `[0,1]` in applications. -/
def dyadicInterpolant (v : ℕ → ℂ) : ℕ → ℕ → ℝ → ℂ
  | 0, k, t => complexChord (v k) (v (k + 1)) t
  | n + 1, k, t =>
      if t ≤ 1 / 2 then dyadicInterpolant v n (2 * k) (2 * t)
      else dyadicInterpolant v n (2 * k + 1) (2 * t - 1)

/-- A finite envelope for every deviation from the endpoint chord. -/
def dyadicDeviationEnvelope (v : ℕ → ℂ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, k =>
      ‖v ((2 * k + 1) * 2 ^ n) -
        (v (k * 2 ^ (n + 1)) + v ((k + 1) * 2 ^ (n + 1))) / 2‖ +
      max (dyadicDeviationEnvelope v n (2 * k))
        (dyadicDeviationEnvelope v n (2 * k + 1))

theorem dyadicDeviationEnvelope_nonneg (v : ℕ → ℂ) (n k : ℕ) :
    0 ≤ dyadicDeviationEnvelope v n k := by
  induction n generalizing k with
  | zero => simp [dyadicDeviationEnvelope]
  | succ n ih =>
      exact add_nonneg (norm_nonneg _) (le_max_of_le_left (ih _))

private theorem norm_real_mul_le (z : ℂ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖(t : ℂ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  exact mul_le_of_le_one_left (norm_nonneg _) ht'

/-- The finite refinement envelope controls deviation at every real parameter. -/
theorem dyadic_interpolant_deviation_le (v : ℕ → ℂ) (n k : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖dyadicInterpolant v n k t -
      complexChord (v (k * 2 ^ n)) (v ((k + 1) * 2 ^ n)) t‖ ≤
        dyadicDeviationEnvelope v n k := by
  induction n generalizing k t with
  | zero => simp [dyadicInterpolant, dyadicDeviationEnvelope]
  | succ n ih =>
      have ha : 2 * k * 2 ^ n = k * 2 ^ (n + 1) := by rw [pow_succ]; ring
      have hb : (2 * k + 1 + 1) * 2 ^ n = (k + 1) * 2 ^ (n + 1) := by
        rw [pow_succ]
        ring
      let a := v (k * 2 ^ (n + 1))
      let m := v ((2 * k + 1) * 2 ^ n)
      let b := v ((k + 1) * 2 ^ (n + 1))
      change ‖dyadicInterpolant v (n + 1) k t - complexChord a b t‖ ≤
        ‖m - (a + b) / 2‖ +
          max (dyadicDeviationEnvelope v n (2 * k)) (dyadicDeviationEnvelope v n (2 * k + 1))
      by_cases hhalf : t ≤ 1 / 2
      · rw [dyadicInterpolant, ite_eq_left hhalf]
        have hchild := ih (2 * k) (2 * t) (by linarith) (by linarith)
        rw [ha] at hchild
        change ‖dyadicInterpolant v n (2 * k) (2 * t) - complexChord a m (2 * t)‖ ≤ _ at hchild
        have hsplit := complexChord_midpoint_left a m b t
        calc
          _ = ‖(dyadicInterpolant v n (2 * k) (2 * t) - complexChord a m (2 * t)) +
                ((2 * t : ℝ) : ℂ) * (m - (a + b) / 2)‖ := by rw [← hsplit]; congr 1; ring
          _ ≤ _ := (norm_add_le _ _).trans (by
            have hnorm := norm_real_mul_le (m - (a + b) / 2) (2 * t) (by linarith) (by linarith)
            have hmax := le_max_left (dyadicDeviationEnvelope v n (2 * k))
              (dyadicDeviationEnvelope v n (2 * k + 1))
            linarith)
      · rw [dyadicInterpolant, ite_eq_right hhalf]
        have hchild := ih (2 * k + 1) (2 * t - 1) (by linarith) (by linarith)
        rw [hb] at hchild
        change ‖dyadicInterpolant v n (2 * k + 1) (2 * t - 1) - complexChord m b (2 * t - 1)‖ ≤ _ at hchild
        have hsplit := complexChord_midpoint_right a m b t
        calc
          _ = ‖(dyadicInterpolant v n (2 * k + 1) (2 * t - 1) - complexChord m b (2 * t - 1)) +
                ((2 - 2 * t : ℝ) : ℂ) * (m - (a + b) / 2)‖ := by rw [← hsplit]; congr 1; ring
          _ ≤ _ := (norm_add_le _ _).trans (by
            have hnorm := norm_real_mul_le (m - (a + b) / 2) (2 - 2 * t) (by linarith) (by linarith)
            have hmax := le_max_right (dyadicDeviationEnvelope v n (2 * k))
              (dyadicDeviationEnvelope v n (2 * k + 1))
            linarith)

/-- The finite interpolant agrees with the original curve at every integer
vertex, including the two endpoints. -/
theorem dyadic_interpolant_at_vertex (v : ℕ → ℂ) (n k i : ℕ) (hi : i ≤ 2 ^ n) :
    dyadicInterpolant v n k ((i : ℝ) / (2 : ℝ) ^ n) = v (k * 2 ^ n + i) := by
  induction n generalizing k i with
  | zero =>
      have hi' : i = 0 ∨ i = 1 := by
        simp only [pow_zero] at hi
        omega
      rcases hi' with rfl | rfl <;> simp [dyadicInterpolant, complexChord]
  | succ n ih =>
      have hp : (0 : ℝ) < 2 ^ n := by positivity
      by_cases hleft : i ≤ 2 ^ n
      · have ht : (i : ℝ) / (2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
          rw [pow_succ, div_le_iff₀ (by positivity)]
          have hic : (i : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hleft
          nlinarith
        rw [dyadicInterpolant, ite_eq_left ht]
        have hparam : 2 * ((i : ℝ) / (2 : ℝ) ^ (n + 1)) = (i : ℝ) / (2 : ℝ) ^ n := by
          rw [pow_succ]
          ring
        rw [hparam, ih (2 * k) i hleft]
        congr 1
        rw [pow_succ]
        ring
      · have hni : 2 ^ n ≤ i := Nat.le_of_not_ge hleft
        have ht : ¬ (i : ℝ) / (2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
          rw [not_le, lt_div_iff₀ (by positivity), pow_succ]
          have hic : (2 : ℝ) ^ n < (i : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hleft
          nlinarith
        have hj : i - 2 ^ n ≤ 2 ^ n := by rw [pow_succ] at hi; omega
        rw [dyadicInterpolant, ite_eq_right ht]
        have hparam : 2 * ((i : ℝ) / (2 : ℝ) ^ (n + 1)) - 1 =
            ((i - 2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ n := by
          rw [Nat.cast_sub hni, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
          field_simp
        rw [hparam, ih (2 * k + 1) (i - 2 ^ n) hj]
        congr 1
        rw [pow_succ]
        have he : (2 * k + 1) * 2 ^ n = k * (2 ^ n * 2) + 2 ^ n := by ring
        rw [he]
        omega

/-- Maximum deviation at the finitely many integer vertices of a dyadic interval. -/
def dyadicMaxDeviation (v : ℕ → ℂ) (n k : ℕ) : ℝ :=
  (Finset.range (2 ^ n + 1)).sup' (by simp)
    (fun i => ‖v (k * 2 ^ n + i) -
      complexChord (v (k * 2 ^ n)) (v ((k + 1) * 2 ^ n))
        ((i : ℝ) / (2 : ℝ) ^ n)‖)

theorem dyadicMaxDeviation_nonneg (v : ℕ → ℂ) (n k : ℕ) :
    0 ≤ dyadicMaxDeviation v n k := by
  unfold dyadicMaxDeviation
  apply Finset.le_sup'_of_le _ (b := 0) (by simp)
  exact norm_nonneg _

theorem dyadic_max_deviation_le_envelope (v : ℕ → ℂ) (n k : ℕ) :
    dyadicMaxDeviation v n k ≤ dyadicDeviationEnvelope v n k := by
  unfold dyadicMaxDeviation
  apply Finset.sup'_le
  intro i hi
  have hin : i ≤ 2 ^ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have ht : 0 ≤ (i : ℝ) / (2 : ℝ) ^ n := by positivity
  have ht' : (i : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hin
  have h := dyadic_interpolant_deviation_le v n k ((i : ℝ) / (2 : ℝ) ^ n) ht ht'
  rwa [dyadic_interpolant_at_vertex v n k i hin] at h

/-- Sum of the squared normalized envelopes over every nonleaf interval. -/
def dyadicEnvelopeEnergy (v : ℕ → ℂ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, k =>
      dyadicDeviationEnvelope v (n + 1) k ^ 2 / (2 : ℝ) ^ (n + 1) +
        dyadicEnvelopeEnergy v n (2 * k) + dyadicEnvelopeEnergy v n (2 * k + 1)

private theorem dyadic_envelope_local_bound (v : ℕ → ℂ) (n k : ℕ) :
    3 * (dyadicDeviationEnvelope v (n + 1) k ^ 2 / (2 : ℝ) ^ (n + 1)) ≤
      12 * dyadicRootDefect v n k +
        2 * (dyadicDeviationEnvelope v n (2 * k) ^ 2 / (2 : ℝ) ^ n +
          dyadicDeviationEnvelope v n (2 * k + 1) ^ 2 / (2 : ℝ) ^ n) := by
  let d := ‖v ((2 * k + 1) * 2 ^ n) -
    (v (k * 2 ^ (n + 1)) + v ((k + 1) * 2 ^ (n + 1))) / 2‖
  let x := dyadicDeviationEnvelope v n (2 * k)
  let y := dyadicDeviationEnvelope v n (2 * k + 1)
  have hpoly : 3 * (d + max x y) ^ 2 ≤ 12 * d ^ 2 + 4 * (x ^ 2 + y ^ 2) := by
    by_cases hxy : x ≤ y
    · rw [max_eq_right hxy]
      nlinarith [sq_nonneg (3 * d - y), sq_nonneg x]
    · rw [max_eq_left (le_of_not_ge hxy)]
      nlinarith [sq_nonneg (3 * d - x), sq_nonneg y]
  change 3 * ((d + max x y) ^ 2 / (2 : ℝ) ^ (n + 1)) ≤
    12 * (d ^ 2 / (2 : ℝ) ^ (n + 1)) +
      2 * (x ^ 2 / (2 : ℝ) ^ n + y ^ 2 / (2 : ℝ) ^ n)
  calc
    _ = (3 * (d + max x y) ^ 2) / (2 : ℝ) ^ (n + 1) := by ring
    _ ≤ (12 * d ^ 2 + 4 * (x ^ 2 + y ^ 2)) / (2 : ℝ) ^ (n + 1) :=
      div_le_div_of_nonneg_right hpoly (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- The strengthened invariant absorbs the root term when the two finite
subtrees are joined. It yields a constant twelve bound on the entire tree. -/
theorem dyadic_envelope_energy_bound_strong (v : ℕ → ℂ) (n k : ℕ) :
    dyadicEnvelopeEnergy v n k +
      2 * (dyadicDeviationEnvelope v n k ^ 2 / (2 : ℝ) ^ n) ≤
        12 * dyadicDefectEnergy v n k := by
  induction n generalizing k with
  | zero => simp [dyadicEnvelopeEnergy, dyadicDeviationEnvelope, dyadicDefectEnergy]
  | succ n ih =>
      have hl := ih (2 * k)
      have hr := ih (2 * k + 1)
      have hlocal := dyadic_envelope_local_bound v n k
      simp only [dyadicEnvelopeEnergy, dyadicDefectEnergy]
      linarith

theorem dyadic_envelope_energy_le_twelve (v : ℕ → ℂ) (n k : ℕ) :
    dyadicEnvelopeEnergy v n k ≤ 12 * dyadicDefectEnergy v n k := by
  have h := dyadic_envelope_energy_bound_strong v n k
  have hn : 0 ≤ dyadicDeviationEnvelope v n k ^ 2 / (2 : ℝ) ^ n := by positivity
  linarith

/-- A complete finite-tree interpolation bound. The constant three here is a
slightly stronger bound than the paper's four, obtained from the same midpoint
energy by a recursive envelope estimate. -/
theorem dyadic_interpolation_envelope_energy_le_three_N (v : ℕ → ℂ) (N : ℕ)
    (hv : ∀ k < N, ‖v (k + 1) - v k‖ ≤ 1)
    (hstop : ∀ k, N ≤ k → v (k + 1) = v k) (n k : ℕ) :
    dyadicEnvelopeEnergy v n k ≤ 3 * (N : ℝ) := by
  have h₁ := dyadic_envelope_energy_le_twelve v n k
  have h₂ := dyadic_defect_energy_le_support_quarter v N hv hstop n k
  linarith

/-- Sum of `E_I²/|I|` for all nonleaf intervals of the finite descendant tree,
where `E_I` is the actual finite maximum over integer vertices. -/
def dyadicMaxEnergy (v : ℕ → ℂ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, k =>
      dyadicMaxDeviation v (n + 1) k ^ 2 / (2 : ℝ) ^ (n + 1) +
        dyadicMaxEnergy v n (2 * k) + dyadicMaxEnergy v n (2 * k + 1)

theorem dyadic_max_energy_le_envelope (v : ℕ → ℂ) (n k : ℕ) :
    dyadicMaxEnergy v n k ≤ dyadicEnvelopeEnergy v n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
      have hs : dyadicMaxDeviation v (n + 1) k ^ 2 ≤
          dyadicDeviationEnvelope v (n + 1) k ^ 2 :=
        (sq_le_sq₀ (dyadicMaxDeviation_nonneg v (n + 1) k)
          (dyadicDeviationEnvelope_nonneg v (n + 1) k)).2
            (dyadic_max_deviation_le_envelope v (n + 1) k)
      have hdiv := div_le_div_of_nonneg_right hs (show 0 ≤ (2 : ℝ) ^ (n + 1) by positivity)
      exact add_le_add (add_le_add hdiv (ih (2 * k))) (ih (2 * k + 1))

/-- Actual finite maximum interpolation energy is at most `3N` on every
finite dyadic descendant tree. -/
theorem dyadic_max_interpolation_energy_le_three_N (v : ℕ → ℂ) (N : ℕ)
    (hv : ∀ k < N, ‖v (k + 1) - v k‖ ≤ 1)
    (hstop : ∀ k, N ≤ k → v (k + 1) = v k) (n k : ℕ) :
    dyadicMaxEnergy v n k ≤ 3 * (N : ℝ) :=
  (dyadic_max_energy_le_envelope v n k).trans
    (dyadic_interpolation_envelope_energy_le_three_N v N hv hstop n k)

/-- In particular the finite descendant-tree version of the paper's `4N` bound. -/
theorem dyadic_max_interpolation_energy_le_four_N (v : ℕ → ℂ) (N : ℕ)
    (hv : ∀ k < N, ‖v (k + 1) - v k‖ ≤ 1)
    (hstop : ∀ k, N ≤ k → v (k + 1) = v k) (n k : ℕ) :
    dyadicMaxEnergy v n k ≤ 4 * (N : ℝ) := by
  have h := dyadic_max_interpolation_energy_le_three_N v N hv hstop n k
  linarith [h]

end
end FreshGaussian
end AxleModule32
-- END ORIGINAL MODULE FreshGaussian.FiniteEnergy

-- BEGIN ORIGINAL MODULE FreshGaussian.TreeSubset
section AxleModule33

namespace FreshGaussian

open scoped BigOperators

noncomputable def dyadicNodeTerm (v : ℕ → ℂ) (p : ℕ × ℕ) : ℝ :=
  dyadicMaxDeviation v p.1 p.2 ^ 2 / (2 : ℝ) ^ p.1

theorem dyadicNodeTerm_nonneg (v : ℕ → ℂ) (p : ℕ × ℕ) :
    0 ≤ dyadicNodeTerm v p := by unfold dyadicNodeTerm; positivity

theorem dyadicNodeTerm_zero (v : ℕ → ℂ) (k : ℕ) : dyadicNodeTerm v (0, k) = 0 := by
  have h := dyadic_max_deviation_le_envelope v 0 k
  have hn := dyadicMaxDeviation_nonneg v 0 k
  simp only [dyadicDeviationEnvelope] at h
  have hz : dyadicMaxDeviation v 0 k = 0 := by linarith
  simp [dyadicNodeTerm, hz]

def DyadicNodeInTree (T k : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1 ≤ T ∧ k * 2 ^ T ≤ p.2 * 2 ^ p.1 ∧
    (p.2 + 1) * 2 ^ p.1 ≤ (k + 1) * 2 ^ T

theorem dyadic_node_no_straddle (T k : ℕ) (p : ℕ × ℕ) (hn : p.1 ≤ T) :
    (p.2 + 1) * 2 ^ p.1 ≤ (2 * k + 1) * 2 ^ T ∨
      (2 * k + 1) * 2 ^ T ≤ p.2 * 2 ^ p.1 := by
  have he : 2 ^ T = 2 ^ (T - p.1) * 2 ^ p.1 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  rw [he]
  by_cases hj : p.2 < (2 * k + 1) * 2 ^ (T - p.1)
  · left
    have h : p.2 + 1 ≤ (2 * k + 1) * 2 ^ (T - p.1) := by omega
    simpa only [mul_assoc] using Nat.mul_le_mul_right (2 ^ p.1) h
  · right
    have h : (2 * k + 1) * 2 ^ (T - p.1) ≤ p.2 := by omega
    simpa only [mul_assoc] using Nat.mul_le_mul_right (2 ^ p.1) h

/-- Every finite set of dyadic descendants is charged at most the complete
finite-tree maximum-deviation energy. Artificial coarser roots are allowed. -/
theorem dyadic_finite_subset_energy_le_tree (v : ℕ → ℂ) (T k : ℕ)
    (F : Finset (ℕ × ℕ)) (hF : ∀ p ∈ F, DyadicNodeInTree T k p) :
    (∑ p ∈ F, dyadicNodeTerm v p) ≤ dyadicMaxEnergy v T k := by
  classical
  induction T generalizing k F with
  | zero =>
      simp only [dyadicMaxEnergy]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro p hp
      have hn : p.1 = 0 := by have := (hF p hp).1; omega
      have he : p = (0, p.2) := Prod.ext hn rfl
      rw [he, dyadicNodeTerm_zero]
  | succ T ih =>
      let R := F.filter (fun p => p.1 = T + 1)
      let U := F.filter (fun p => p.1 ≠ T + 1)
      let L := U.filter (fun p => (p.2 + 1) * 2 ^ p.1 ≤ (2 * k + 1) * 2 ^ T)
      let B := U.filter (fun p => ¬(p.2 + 1) * 2 ^ p.1 ≤ (2 * k + 1) * 2 ^ T)
      have hR : R ⊆ {(T + 1, k)} := by
        intro p hp
        obtain ⟨hpF, hn⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hlo, hhi⟩ := hF p hpF
        rw [hn] at hlo hhi
        have hpow : 0 < (2 : ℕ) ^ (T + 1) := by positivity
        have h₁ := Nat.le_of_mul_le_mul_right hlo hpow
        have h₂ := Nat.le_of_mul_le_mul_right hhi hpow
        apply Finset.mem_singleton.mpr
        exact Prod.ext hn (by omega)
      have hroot : (∑ p ∈ R, dyadicNodeTerm v p) ≤ dyadicNodeTerm v (T + 1, k) := by
        calc
          _ ≤ ∑ p ∈ {(T + 1, k)}, dyadicNodeTerm v p :=
            Finset.sum_le_sum_of_subset_of_nonneg hR
              (fun p _ _ => dyadicNodeTerm_nonneg v p)
          _ = _ := by simp
      have hL : ∀ p ∈ L, DyadicNodeInTree T (2 * k) p := by
        intro p hp
        obtain ⟨hpU, hupper⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpF, hne⟩ := Finset.mem_filter.mp hpU
        obtain ⟨hn, hlo, _⟩ := hF p hpF
        refine ⟨by omega, ?_, hupper⟩
        have he : (2 * k) * 2 ^ T = k * 2 ^ (T + 1) := by rw [pow_succ]; ring
        rwa [he]
      have hB : ∀ p ∈ B, DyadicNodeInTree T (2 * k + 1) p := by
        intro p hp
        obtain ⟨hpU, hnotleft⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpF, hne⟩ := Finset.mem_filter.mp hpU
        obtain ⟨hn, _, hhi⟩ := hF p hpF
        have hn' : p.1 ≤ T := by omega
        refine ⟨hn', (dyadic_node_no_straddle T k p hn').resolve_left hnotleft, ?_⟩
        have he : (2 * k + 1 + 1) * 2 ^ T = (k + 1) * 2 ^ (T + 1) := by
          rw [pow_succ]
          ring
        rwa [he]
      have hleft := ih (2 * k) L hL
      have hright := ih (2 * k + 1) B hB
      have hsplit₁ : (∑ p ∈ R, dyadicNodeTerm v p) +
          (∑ p ∈ U, dyadicNodeTerm v p) = ∑ p ∈ F, dyadicNodeTerm v p :=
        Finset.sum_filter_add_sum_filter_not F (fun p => p.1 = T + 1) _
      have hsplit₂ : (∑ p ∈ L, dyadicNodeTerm v p) +
          (∑ p ∈ B, dyadicNodeTerm v p) = ∑ p ∈ U, dyadicNodeTerm v p :=
        Finset.sum_filter_add_sum_filter_not U
          (fun p => (p.2 + 1) * 2 ^ p.1 ≤ (2 * k + 1) * 2 ^ T) _
      simp only [dyadicMaxEnergy]
      change (∑ p ∈ F, dyadicNodeTerm v p) ≤
        dyadicNodeTerm v (T + 1, k) + dyadicMaxEnergy v T (2 * k) +
          dyadicMaxEnergy v T (2 * k + 1)
      linarith

theorem dyadic_finite_subset_energy_le_root (v : ℕ → ℂ) (T : ℕ)
    (F : Finset (ℕ × ℕ))
    (hF : ∀ p ∈ F, p.1 ≤ T ∧ (p.2 + 1) * 2 ^ p.1 ≤ 2 ^ T) :
    (∑ p ∈ F, dyadicMaxDeviation v p.1 p.2 ^ 2 / (2 : ℝ) ^ p.1) ≤
      dyadicMaxEnergy v T 0 := by
  apply dyadic_finite_subset_energy_le_tree v T 0 F
  intro p hp
  exact ⟨(hF p hp).1, by simp, by simpa using (hF p hp).2⟩

end FreshGaussian
end AxleModule33
-- END ORIGINAL MODULE FreshGaussian.TreeSubset

-- BEGIN ORIGINAL MODULE FreshGaussian.GlobalEnergy
section AxleModule34

/-!
# Arbitrary finite families in the integer grids

The auxiliary natural dyadic tree used here may have artificial nodes above the
largest selected level.  Only its selected nodes must be cells of the original
grid.  Translating its origin to an endpoint at the largest selected level
preserves every selected cell, including cells on both sides of zero.
-/

namespace FreshGaussian

open scoped BigOperators
noncomputable section

/-- The maximum at the finitely many integer vertices of an actual grid cell. -/
def gridMaxDeviation (w : ℤ → ℂ) (n : ℕ) (j m : ℤ) : ℝ :=
  dyadicMaxDeviation (fun i => w (gridEndpoint n j m + (i : ℤ))) n 0

/-- The integer sample energy of a selected grid cell. -/
def gridMaxTerm (w : ℤ → ℂ) (j : ℤ) (p : ℕ × ℤ) : ℝ :=
  gridMaxDeviation w p.1 j p.2 ^ 2 / (2 : ℝ) ^ p.1

theorem gridMaxDeviation_nonneg (w : ℤ → ℂ) (n : ℕ) (j m : ℤ) :
    0 ≤ gridMaxDeviation w n j m :=
  dyadicMaxDeviation_nonneg _ _ _

theorem gridMaxDeviation_eq_max (w : ℤ → ℂ) (n : ℕ) (j m : ℤ) :
    gridMaxDeviation w n j m =
      (Finset.range (2 ^ n + 1)).sup' (by simp)
        (fun i => ‖w (gridEndpoint n j m + i) -
          complexChord (w (gridEndpoint n j m)) (w (gridEndpoint n j (m + 1)))
            ((i : ℝ) / (2 : ℝ) ^ n)‖) := by
  have he : gridEndpoint n j m + (2 : ℤ) ^ n = gridEndpoint n j (m + 1) := by
    have h := gridEndpoint_step n j m
    dsimp [dyadicScale] at h
    omega
  simp only [gridMaxDeviation, dyadicMaxDeviation, zero_mul, zero_add,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, add_zero, one_mul, he]

theorem grid_offset_dvd_of_le (n L : ℕ) (j : ℤ) (hn : n ≤ L) :
    dyadicScale n ∣ gridOffset L j - gridOffset n j := by
  induction L, hn using Nat.le_induction with
  | base => simp
  | succ L hn ih =>
      have hs : dyadicScale n ∣ dyadicScale L := by
        exact pow_dvd_pow (2 : ℤ) hn
      have hstep := hs.trans (dyadicScale_dvd_offset_step L j)
      have ha := hstep.add ih
      convert ha using 1; ring

theorem grid_endpoint_dvd_of_le (n L : ℕ) (j m r : ℤ) (hn : n ≤ L) :
    dyadicScale n ∣ gridEndpoint n j m - gridEndpoint L j r := by
  have hs : dyadicScale n ∣ dyadicScale L := pow_dvd_pow (2 : ℤ) hn
  have ho := grid_offset_dvd_of_le n L j hn
  have hd : dyadicScale n ∣ gridEndpoint L j r - gridOffset n j := by
    dsimp [gridEndpoint]
    convert ho.add (dvd_mul_of_dvd_right hs r) using 1; ring
  have hm : dyadicScale n ∣ gridEndpoint n j m - gridOffset n j := by
    simp only [gridEndpoint, add_sub_cancel_left]
    exact dvd_mul_left _ _
  convert hm.sub hd using 1; ring

/-- A level-`L` endpoint can be chosen to the left of any prescribed integer. -/
theorem exists_grid_endpoint_le (L : ℕ) (j b : ℤ) :
    ∃ r : ℤ, gridEndpoint L j r ≤ b := by
  refine ⟨(b - gridOffset L j) / dyadicScale L, ?_⟩
  have h := Int.ediv_mul_le (b - gridOffset L j)
    (ne_of_gt (dyadicScale_pos L))
  dsimp [gridEndpoint]
  omega

/-- The translated natural samples retain the actual finite support budget,
without charging for the stationary segment to the left of zero. -/
theorem translated_unit_energy_sum_le (w : ℤ → ℂ) (N : ℕ)
    (hv : ∀ i : ℤ, 0 ≤ i → i < N → ‖w (i + 1) - w i‖ ≤ 1)
    (hz : ∀ i : ℤ, i < 0 ∨ (N : ℤ) ≤ i → w (i + 1) = w i)
    (a : ℤ) (M : ℕ) :
    ∑ i ∈ Finset.range M, ‖w (a + i + 1) - w (a + i)‖ ^ 2 ≤ (N : ℝ) := by
  classical
  let s : Finset ℕ := (Finset.range M).filter (fun i : ℕ => 0 ≤ a + (i : ℤ) ∧ a + (i : ℤ) < N)
  have hinj : Set.InjOn (fun i : ℕ => (a + (i : ℤ)).toNat) (s : Set ℕ) := by
    intro i hi k hk hik
    have hi0 := (Finset.mem_filter.mp hi).2.1
    have hk0 := (Finset.mem_filter.mp hk).2.1
    have hh := congrArg (fun n : ℕ => (n : ℤ)) hik
    simp only [Int.toNat_of_nonneg hi0, Int.toNat_of_nonneg hk0] at hh
    omega
  have himage : s.image (fun i : ℕ => (a + (i : ℤ)).toNat) ⊆ Finset.range N := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    have hi' := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_range]
    exact_mod_cast (show (a + (i : ℤ)).toNat < N by omega)
  have hcard : s.card ≤ N := by
    have hc := Finset.card_le_card himage
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hc
    exact hc
  calc
    _ = ∑ i ∈ s, ‖w (a + i + 1) - w (a + i)‖ ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi his
      have hs : ¬ (0 ≤ a + (i : ℤ) ∧ a + (i : ℤ) < N) := by
        simpa only [s, Finset.mem_filter, hi, true_and] using his
      have hh : a + (i : ℤ) < 0 ∨ (N : ℤ) ≤ a + (i : ℤ) := by omega
      rw [hz _ hh, sub_self, norm_zero, zero_pow (by omega : 2 ≠ 0)]
    _ ≤ ∑ _i ∈ s, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      have hn := norm_nonneg (w (a + i + 1) - w (a + i))
      nlinarith [hv (a + i) hi'.1 hi'.2]
    _ = (s.card : ℝ) := by simp
    _ ≤ N := by exact_mod_cast hcard

/-- The full artificial tree uses each moving unit edge at most once. -/
theorem translated_dyadic_leaf_le_N (w : ℤ → ℂ) (N : ℕ)
    (hv : ∀ i : ℤ, 0 ≤ i → i < N → ‖w (i + 1) - w i‖ ≤ 1)
    (hz : ∀ i : ℤ, i < 0 ∨ (N : ℤ) ≤ i → w (i + 1) = w i)
    (a : ℤ) (T : ℕ) :
    dyadicLeafEnergy (fun i : ℕ => w (a + i)) T 0 ≤ (N : ℝ) := by
  simpa only [dyadic_leaf_energy_eq_sum, zero_mul, zero_add, Nat.cast_add,
    Nat.cast_one, add_assoc] using translated_unit_energy_sum_le w N hv hz a (2 ^ T)

/-- The actual finite maximum energy of the artificial tree has budget `3N`. -/
theorem translated_dyadic_max_le_three_N (w : ℤ → ℂ) (N : ℕ)
    (hv : ∀ i : ℤ, 0 ≤ i → i < N → ‖w (i + 1) - w i‖ ≤ 1)
    (hz : ∀ i : ℤ, i < 0 ∨ (N : ℤ) ≤ i → w (i + 1) = w i)
    (a : ℤ) (T : ℕ) :
    dyadicMaxEnergy (fun i : ℕ => w (a + i)) T 0 ≤ 3 * (N : ℝ) := by
  have hm := dyadic_max_energy_le_envelope (fun i : ℕ => w (a + i)) T 0
  have he := dyadic_envelope_energy_le_twelve (fun i : ℕ => w (a + i)) T 0
  have hd := dyadic_defect_le_leaf_quarter (fun i : ℕ => w (a + i)) T 0
  have hl := translated_dyadic_leaf_le_N w N hv hz a T
  linarith

/-- Natural index of a cell after translating an aligned left origin. -/
def gridNaturalIndex (a : ℤ) (j : ℤ) (p : ℕ × ℤ) : ℕ :=
  ((gridEndpoint p.1 j p.2 - a) / dyadicScale p.1).toNat

theorem gridNaturalIndex_spec (L : ℕ) (j r : ℤ) (p : ℕ × ℤ)
    (hp : p.1 ≤ L) (ha : gridEndpoint L j r ≤ gridEndpoint p.1 j p.2) :
    gridEndpoint L j r + (gridNaturalIndex (gridEndpoint L j r) j p : ℤ) *
      dyadicScale p.1 = gridEndpoint p.1 j p.2 := by
  have hd := grid_endpoint_dvd_of_le p.1 L j p.2 r hp
  have hq : 0 ≤ (gridEndpoint p.1 j p.2 - gridEndpoint L j r) / dyadicScale p.1 :=
    Int.ediv_nonneg (by omega) (dyadicScale_pos p.1).le
  simp only [gridNaturalIndex, Int.toNat_of_nonneg hq]
  have hh := Int.ediv_mul_cancel hd
  omega

theorem gridMaxDeviation_translate (w : ℤ → ℂ) (a : ℤ) (n k : ℕ) (j m : ℤ)
    (he : a + (k : ℤ) * dyadicScale n = gridEndpoint n j m) :
    gridMaxDeviation w n j m = dyadicMaxDeviation (fun i : ℕ => w (a + i)) n k := by
  unfold gridMaxDeviation dyadicMaxDeviation
  congr 1
  funext i
  have hi : gridEndpoint n j m + (i : ℤ) = a + ((k * 2 ^ n + i : ℕ) : ℤ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← he]
    dsimp [dyadicScale]
    ring
  have hleft : gridEndpoint n j m = a + ((k * 2 ^ n : ℕ) : ℤ) := by
    simpa only [dyadicScale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using he.symm
  have hright : gridEndpoint n j m + ((2 ^ n : ℕ) : ℤ) =
      a + (((k + 1) * 2 ^ n : ℕ) : ℤ) := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [← he]
    dsimp [dyadicScale]
    ring
  simp only [zero_mul, zero_add, Nat.cast_zero, add_zero, one_mul]
  rw [hright, hi, hleft]

private theorem nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      have hp : 0 < 2 ^ n := by positivity
      omega

/-- Every finite grid family embeds injectively in a finite natural tree.  The
origin is aligned only at the maximum selected level; higher artificial nodes
need not belong to the original shifted grid. -/
theorem finite_grid_family_embedding (F : Finset (ℕ × ℤ)) (j : ℤ) :
    ∃ (a : ℤ) (T : ℕ) (index : ℕ × ℤ → ℕ × ℕ),
      Set.InjOn index (F : Set (ℕ × ℤ)) ∧
      (∀ p ∈ F, (index p).1 = p.1 ∧ (index p).1 ≤ T ∧
        ((index p).2 + 1) * 2 ^ (index p).1 ≤ 2 ^ T) ∧
      (∀ (w : ℤ → ℂ) p, p ∈ F →
        gridMaxTerm w j p =
          dyadicMaxDeviation (fun i : ℕ => w (a + i)) (index p).1 (index p).2 ^ 2 /
            (2 : ℝ) ^ (index p).1) := by
  classical
  let L := F.sup Prod.fst
  let B := F.sup (fun p => (gridEndpoint p.1 j p.2).natAbs)
  obtain ⟨r, hr⟩ := exists_grid_endpoint_le L j (-(B : ℤ))
  let a := gridEndpoint L j r
  have hleft : ∀ p ∈ F, a ≤ gridEndpoint p.1 j p.2 := by
    intro p hp
    have hb := Finset.le_sup (f := fun p => (gridEndpoint p.1 j p.2).natAbs) hp
    have habs : -((gridEndpoint p.1 j p.2).natAbs : ℤ) ≤ gridEndpoint p.1 j p.2 := by
      simpa only [Int.natCast_natAbs] using neg_abs_le (gridEndpoint p.1 j p.2)
    dsimp [a]
    omega
  let K := F.sup (fun p => (gridEndpoint p.1 j (p.2 + 1) - a).toNat)
  let T := max L K
  let index : ℕ × ℤ → ℕ × ℕ := fun p => (p.1, gridNaturalIndex a j p)
  have hlevel : ∀ p ∈ F, p.1 ≤ L := fun p hp => Finset.le_sup hp
  have hspec : ∀ p ∈ F, a + ((index p).2 : ℤ) * dyadicScale p.1 =
      gridEndpoint p.1 j p.2 := by
    intro p hp
    exact gridNaturalIndex_spec L j r p (hlevel p hp) (hleft p hp)
  refine ⟨a, T, index, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    have hn : p.1 = q.1 := congrArg (fun x : ℕ × ℕ => x.1) hpq
    have hk : (index p).2 = (index q).2 := congrArg (fun x : ℕ × ℕ => x.2) hpq
    have he : gridEndpoint p.1 j p.2 = gridEndpoint q.1 j q.2 := by
      rw [← hspec p hp, ← hspec q hq, hn, hk]
    have hm : p.2 = q.2 := by
      rw [hn] at he
      exact (gridEndpoint_strictMono q.1 j).injective he
    exact Prod.ext hn hm
  · intro p hp
    refine ⟨rfl, (hlevel p hp).trans (Nat.le_max_left _ _), ?_⟩
    have hright : a + ((((index p).2 + 1) * 2 ^ p.1 : ℕ) : ℤ) =
        gridEndpoint p.1 j (p.2 + 1) := by
      have hs := hspec p hp
      have hstep := gridEndpoint_step p.1 j p.2
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      dsimp [dyadicScale] at hs hstep
      nlinarith
    have hbound := Finset.le_sup
      (f := fun p => (gridEndpoint p.1 j (p.2 + 1) - a).toNat) hp
    have heq : ((index p).2 + 1) * 2 ^ p.1 =
        (gridEndpoint p.1 j (p.2 + 1) - a).toNat := by
      have hh : ((((index p).2 + 1) * 2 ^ p.1 : ℕ) : ℤ) =
          gridEndpoint p.1 j (p.2 + 1) - a := by omega
      exact_mod_cast congrArg Int.toNat hh
    change ((index p).2 + 1) * 2 ^ p.1 ≤ 2 ^ T
    rw [heq]
    exact hbound.trans ((Nat.le_max_right L K).trans (nat_le_two_pow T))
  · intro w p hp
    unfold gridMaxTerm
    rw [gridMaxDeviation_translate w a p.1 (index p).2 j p.2 (hspec p hp)]

/-- Integer samples of the actual stopped unit-mesh curve. -/
def UnitMeshCurve.integerSamples {N : ℕ} (f : UnitMeshCurve N) (i : ℤ) : ℂ :=
  f (i : ℝ)

theorem UnitMeshCurve.integerSamples_step {N : ℕ} (f : UnitMeshCurve N)
    (i : ℤ) : ‖f.integerSamples (i + 1) - f.integerSamples i‖ ≤ 1 := by
  have h := f.one_lipschitz.dist_le_mul (i + 1 : ℝ) (i : ℝ)
  simpa only [integerSamples, Int.cast_add, Int.cast_one, dist_eq_norm,
    NNReal.coe_one, one_mul, add_sub_cancel_left, norm_one] using h

theorem UnitMeshCurve.integerSamples_stopped {N : ℕ} (f : UnitMeshCurve N)
    (i : ℤ) (hi : i < 0 ∨ (N : ℤ) ≤ i) :
    f.integerSamples (i + 1) = f.integerSamples i := by
  rcases hi with hi | hi
  · have hi0 : (i : ℝ) ≤ 0 := by exact_mod_cast hi.le
    have hi1 : ((i + 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (show i + 1 ≤ 0 by omega)
    exact (f.left_const _ hi1).trans (f.left_const _ hi0).symm
  · have hi0 : (N : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hi1 : (N : ℝ) ≤ ((i + 1 : ℤ) : ℝ) := by exact_mod_cast (show (N : ℤ) ≤ i + 1 by omega)
    exact (f.right_const _ hi1).trans (f.right_const _ hi0).symm

theorem complexChord_self (z : ℂ) (t : ℝ) : complexChord z z t = z := by
  unfold complexChord
  ring

theorem complexChord_sub (a b c d : ℂ) (t : ℝ) :
    complexChord (a - c) (b - d) t = complexChord a b t - complexChord c d t := by
  unfold complexChord
  ring

theorem complexChord_interpolate (a b : ℂ) (x y t : ℝ) :
    complexChord (complexChord a b x) (complexChord a b y) t =
      complexChord a b ((1 - t) * x + t * y) := by
  unfold complexChord
  push_cast
  ring

theorem norm_complexChord_le (a b : ℂ) (t E : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : ‖a‖ ≤ E) (hb : ‖b‖ ≤ E) :
    ‖complexChord a b t‖ ≤ E := by
  unfold complexChord
  calc
    _ ≤ ‖(1 - (t : ℂ)) * a‖ + ‖(t : ℂ) * b‖ := norm_add_le _ _
    _ = (1 - t) * ‖a‖ + t * ‖b‖ := by
      simp only [norm_mul]
      have h : (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
      rw [h, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg ht, abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
    _ ≤ (1 - t) * E + t * E :=
      add_le_add (mul_le_mul_of_nonneg_left ha (by linarith)) (mul_le_mul_of_nonneg_left hb ht)
    _ = E := by ring

/-- The stopped curve is affine on every integer unit interval, including all
stationary intervals before zero and after `N`. -/
theorem UnitMeshCurve.affine_int {N : ℕ} (f : UnitMeshCurve N) (k : ℤ) (t : ℝ)
    (hk : (k : ℝ) ≤ t) (ht : t ≤ (k : ℝ) + 1) :
    f t = complexChord (f (k : ℝ)) (f ((k : ℝ) + 1)) (t - k) := by
  by_cases hneg : k < 0
  · have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast hneg.le
    have hk1 : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast (show k + 1 ≤ 0 by omega)
    rw [f.left_const t (ht.trans hk1), f.left_const _ hk0,
      f.left_const _ hk1, complexChord_self]
  · by_cases hend : (N : ℤ) ≤ k
    · have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hend
      rw [f.right_const t (hkN.trans hk), f.right_const _ hkN,
        f.right_const _ (by linarith : (N : ℝ) ≤ (k : ℝ) + 1), complexChord_self]
    · have hk0 : 0 ≤ k := by omega
      have hkN : k.toNat < N := by omega
      have he : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk0
      have ha := f.affine_unit k.toNat hkN t (by simpa only [he] using hk)
        (by simpa only [he] using ht)
      rw [he] at ha
      rw [ha]
      simp only [complexChord, Complex.real_smul]
      push_cast
      ring

/-- Every integer vertex in the cell is controlled by the literal finite maximum. -/
theorem grid_vertex_deviation_le (w : ℤ → ℂ) (n : ℕ) (j m k : ℤ)
    (hk : gridEndpoint n j m ≤ k) (hk' : k ≤ gridEndpoint n j (m + 1)) :
    ‖w k - complexChord (w (gridEndpoint n j m)) (w (gridEndpoint n j (m + 1)))
      (((k - gridEndpoint n j m : ℤ) : ℝ) / (2 : ℝ) ^ n)‖ ≤
        gridMaxDeviation w n j m := by
  rw [gridMaxDeviation_eq_max]
  let i := (k - gridEndpoint n j m).toNat
  have hi : (i : ℤ) = k - gridEndpoint n j m := Int.toNat_of_nonneg (by omega)
  have hi' : i ≤ 2 ^ n := by
    have hs := gridEndpoint_step n j m
    dsimp [dyadicScale] at hs
    have hic : (i : ℤ) ≤ (2 : ℤ) ^ n := by omega
    exact_mod_cast hic
  have hmem : i ∈ Finset.range (2 ^ n + 1) := Finset.mem_range.mpr (by omega)
  have hh := Finset.le_sup' (s := Finset.range (2 ^ n + 1))
    (fun i => ‖w (gridEndpoint n j m + (i : ℤ)) -
      complexChord (w (gridEndpoint n j m)) (w (gridEndpoint n j (m + 1)))
        ((i : ℝ) / (2 : ℝ) ^ n)‖) hmem
  have hir : (i : ℝ) = ((k - gridEndpoint n j m : ℤ) : ℝ) := by exact_mod_cast hi
  have he : gridEndpoint n j m + (i : ℤ) = k := by omega
  simpa only [he, hir] using hh

/-- Convexity on unit pieces shows that the integer maximum controls all real
parameters in an actual shifted grid cell. -/
theorem UnitMeshCurve.grid_deviation_le {N : ℕ} (f : UnitMeshCurve N)
    (n : ℕ) (j m : ℤ) (t : ℝ) (ht : t ∈ gridCell n j m) :
    ‖f t - complexChord (f (gridEndpoint n j m : ℝ))
      (f (gridEndpoint n j (m + 1) : ℝ))
      ((t - (gridEndpoint n j m : ℝ)) / (2 : ℝ) ^ n)‖ ≤
        gridMaxDeviation f.integerSamples n j m := by
  let a := gridEndpoint n j m
  let b := gridEndpoint n j (m + 1)
  let ell : ℝ := (2 : ℝ) ^ n
  have hell : 0 < ell := by dsimp [ell]; positivity
  have hab : (b : ℝ) - (a : ℝ) = ell := by
    dsimp [b, a, ell]
    have hs := gridEndpoint_step n j m
    dsimp [dyadicScale] at hs
    exact_mod_cast hs
  have hta : (a : ℝ) ≤ t := ht.1
  have htb : t ≤ (b : ℝ) := ht.2
  by_cases heq : t = (b : ℝ)
  · have hp : ((b : ℝ) - (a : ℝ)) / ell = 1 := by rw [hab]; exact div_self hell.ne'
    change ‖f t - complexChord (f (a : ℝ)) (f (b : ℝ)) ((t - (a : ℝ)) / ell)‖ ≤ _
    rw [heq, hp]
    simp only [complexChord, Complex.ofReal_one, sub_self, zero_mul, one_mul, zero_add, norm_zero]
    exact gridMaxDeviation_nonneg _ _ _ _
  · let k : ℤ := ⌊t⌋
    have hkt : (k : ℝ) ≤ t := Int.floor_le t
    have htk : t ≤ (k : ℝ) + 1 := (Int.lt_floor_add_one t).le
    have hak : a ≤ k := Int.le_floor.mpr hta
    have hkb : k + 1 ≤ b := by
      have hlt : (k : ℝ) < (b : ℝ) := hkt.trans_lt (lt_of_le_of_ne htb heq)
      have hh : k < b := by exact_mod_cast hlt
      omega
    let l : ℝ → ℂ := fun s => complexChord (f (a : ℝ)) (f (b : ℝ)) ((s - a) / ell)
    have h0 : ‖f (k : ℝ) - l k‖ ≤ gridMaxDeviation f.integerSamples n j m := by
      simpa only [l, UnitMeshCurve.integerSamples, Int.cast_sub] using
        grid_vertex_deviation_le f.integerSamples n j m k hak (by omega)
    have h1 : ‖f ((k : ℝ) + 1) - l ((k : ℝ) + 1)‖ ≤
        gridMaxDeviation f.integerSamples n j m := by
      simpa only [l, UnitMeshCurve.integerSamples, Int.cast_sub, Int.cast_add, Int.cast_one] using
        grid_vertex_deviation_le f.integerSamples n j m (k + 1) (by omega) hkb
    have hl : complexChord (l k) (l ((k : ℝ) + 1)) (t - k) = l t := by
      dsimp [l]
      rw [complexChord_interpolate]
      congr 1
      ring
    have he : f t - l t = complexChord (f (k : ℝ) - l k)
        (f ((k : ℝ) + 1) - l ((k : ℝ) + 1)) (t - k) := by
      rw [complexChord_sub, f.affine_int k t hkt htk, hl]
    change ‖f t - l t‖ ≤ _
    rw [he]
    exact norm_complexChord_le _ _ _ _ (by linarith) (by linarith) h0 h1

/-- The finite maximum is attained at an actual integer time of the cell. -/
theorem gridMaxDeviation_attained (w : ℤ → ℂ) (n : ℕ) (j m : ℤ) :
    ∃ k : ℤ, gridEndpoint n j m ≤ k ∧ k ≤ gridEndpoint n j (m + 1) ∧
      gridMaxDeviation w n j m =
        ‖w k - complexChord (w (gridEndpoint n j m)) (w (gridEndpoint n j (m + 1)))
          (((k - gridEndpoint n j m : ℤ) : ℝ) / (2 : ℝ) ^ n)‖ := by
  classical
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (2 ^ n + 1))
    (by simp) (fun i => ‖w (gridEndpoint n j m + (i : ℤ)) -
      complexChord (w (gridEndpoint n j m)) (w (gridEndpoint n j (m + 1)))
        ((i : ℝ) / (2 : ℝ) ^ n)‖)
  have hin : i ≤ 2 ^ n := by have := Finset.mem_range.mp hi; omega
  have hinc : (i : ℤ) ≤ (2 : ℤ) ^ n := by exact_mod_cast hin
  refine ⟨gridEndpoint n j m + i, by omega, ?_, ?_⟩
  · have hs := gridEndpoint_step n j m
    dsimp [dyadicScale] at hs
    omega
  · rw [gridMaxDeviation_eq_max, he]
    simp only [add_sub_cancel_left, Int.cast_natCast]

/-- The paper's dimensionless flatness of a grid cell. -/
def gridBeta (w : ℤ → ℂ) (n : ℕ) (j m : ℤ) : ℝ :=
  gridMaxDeviation w n j m / (2 : ℝ) ^ n

theorem gridBeta_energy (w : ℤ → ℂ) (n : ℕ) (j m : ℤ) :
    gridBeta w n j m ^ 2 * (2 : ℝ) ^ n = gridMaxTerm w j (n, m) := by
  unfold gridBeta gridMaxTerm
  dsimp
  field_simp

/-- Actual maximum energy for every finite family in either shifted integer
grid, with a slightly stronger constant than the paper's four. -/
theorem finite_grid_family_max_energy_le_three_N (w : ℤ → ℂ) (N : ℕ)
    (hv : ∀ i : ℤ, 0 ≤ i → i < N → ‖w (i + 1) - w i‖ ≤ 1)
    (hz : ∀ i : ℤ, i < 0 ∨ (N : ℤ) ≤ i → w (i + 1) = w i)
    (F : Finset (ℕ × ℤ)) (j : ℤ) :
    ∑ p ∈ F, gridMaxTerm w j p ≤ 3 * (N : ℝ) := by
  classical
  obtain ⟨a, T, index, hinj, hbound, heq⟩ := finite_grid_family_embedding F j
  calc
    _ = ∑ p ∈ F, dyadicMaxDeviation (fun i : ℕ => w (a + i))
        (index p).1 (index p).2 ^ 2 / (2 : ℝ) ^ (index p).1 := by
      exact Finset.sum_congr rfl (fun p hp => heq w p hp)
    _ = ∑ q ∈ F.image index, dyadicMaxDeviation (fun i : ℕ => w (a + i))
        q.1 q.2 ^ 2 / (2 : ℝ) ^ q.1 := by
      symm
      exact Finset.sum_image (fun p hp q hq hpq => hinj hp hq hpq)
    _ ≤ dyadicMaxEnergy (fun i : ℕ => w (a + i)) T 0 := by
      apply dyadic_finite_subset_energy_le_root
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨(hbound p hp).2.1, (hbound p hp).2.2⟩
    _ ≤ 3 * (N : ℝ) := translated_dyadic_max_le_three_N w N hv hz a T

/-- The paper's finite interpolation-energy lemma for the actual stopped
unit-mesh curve and every finite family of actual shifted-grid cells. -/
theorem UnitMeshCurve.finite_interpolation_energy {N : ℕ} (f : UnitMeshCurve N)
    (F : Finset (ℕ × ℤ)) (j : ℤ) :
    ∑ p ∈ F, gridBeta f.integerSamples p.1 j p.2 ^ 2 * (2 : ℝ) ^ p.1 ≤
      4 * (N : ℝ) := by
  have h3 := finite_grid_family_max_energy_le_three_N f.integerSamples N
    (fun i _ _ => f.integerSamples_step i) (fun i hi => f.integerSamples_stopped i hi) F j
  have heq : (∑ p ∈ F, gridBeta f.integerSamples p.1 j p.2 ^ 2 * (2 : ℝ) ^ p.1) =
      ∑ p ∈ F, gridMaxTerm f.integerSamples j p := by
    apply Finset.sum_congr rfl
    intro p _
    exact gridBeta_energy _ _ _ _
  rw [heq]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith only [h3, hN]

end
end FreshGaussian
end AxleModule34
-- END ORIGINAL MODULE FreshGaussian.GlobalEnergy

-- BEGIN ORIGINAL MODULE FreshGaussian.TubeIncidence
section AxleModule35

/-!
# Finite tube witnesses and gap geometry

The geometric assertions in this module concern the actual Gaussian square
lattices and the actual finite-time tube. The angular counting estimate is not
assumed in these results.
-/
namespace FreshGaussian

open scoped BigOperators
noncomputable section

/-- A labelled cell of one of the paper's two integer grids. -/
structure TubeCell where
  level : ℕ
  label : Fin 2
  index : ℤ
  deriving DecidableEq

def TubeCell.length (c : TubeCell) : ℝ := (2 : ℝ) ^ c.level

def TubeCell.left (c : TubeCell) : ℝ := gridEndpoint c.level c.label c.index

def TubeCell.right (c : TubeCell) : ℝ := gridEndpoint c.level c.label (c.index + 1)

def TubeCell.carrier (c : TubeCell) : Set ℝ := gridCell c.level c.label c.index

@[simp] theorem TubeCell.length_pos (c : TubeCell) : 0 < c.length := by
  exact pow_pos (by norm_num) _

@[simp] theorem TubeCell.right_sub_left (c : TubeCell) : c.right - c.left = c.length := by
  have h := gridEndpoint_step c.level c.label c.index
  dsimp [TubeCell.right, TubeCell.left, TubeCell.length]
  simpa only [Int.cast_sub, dyadicScale, Int.cast_pow, Int.cast_ofNat] using
    congrArg (fun x : ℤ => (x : ℝ)) h

/-- The metric estimate which turns two tube witnesses into a time gap. -/
theorem tube_witness_dist_le {N : ℕ} (f : UnitMeshCurve N) {W t u : ℝ}
    {z w : ℂ} (hz : ‖z - f t‖ ≤ W) (hw : ‖w - f u‖ ≤ W) :
    ‖z - w‖ ≤ |t - u| + 2 * W := by
  have hf := f.one_lipschitz.dist_le_mul t u
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs] at hf
  have htri : ‖z - w‖ ≤ ‖z - f t‖ + ‖f t - f u‖ + ‖f u - w‖ :=
    by simpa only [dist_eq_norm] using dist_triangle4 z (f t) (f u) w
  rw [norm_sub_rev (f u) w] at htri
  linarith

/-- Consecutive witnesses for distinct points in one square lattice are separated. -/
theorem tube_witness_gap {N : ℕ} (f : UnitMeshCurve N) {W t u : ℝ}
    {p z w : GaussianInt} (hz : p ^ 2 ∣ z) (hw : p ^ 2 ∣ w) (hne : z ≠ w)
    (hzt : ‖(z : ℂ) - f t‖ ≤ W) (hwu : ‖(w : ℂ) - f u‖ ≤ W) :
    (q p : ℝ) - 2 * W ≤ |t - u| := by
  have hsep := q_le_complex_dist_of_sq_dvd hz hw hne
  have hclose := tube_witness_dist_le f hzt hwu
  linarith

/-- A witness time is unique as an identifier of a lattice point when `2W<q`. -/
theorem tube_witness_time_inj {N : ℕ} (f : UnitMeshCurve N) {W : ℝ}
    {p : GaussianInt} (hW : 2 * W < (q p : ℝ)) (X : Finset GaussianInt)
    (τ : GaussianInt → ℝ) (hlattice : ∀ z ∈ X, p ^ 2 ∣ z)
    (htube : ∀ z ∈ X, ‖(z : ℂ) - f (τ z)‖ ≤ W) : Set.InjOn τ X := by
  intro z hz w hw heq
  by_contra hne
  have hg := tube_witness_gap f (hlattice z hz) (hlattice w hw) hne
    (htube z hz) (htube w hw)
  rw [heq, sub_self, abs_zero] at hg
  linarith

/-- Every finite set equipped with injective real labels has an increasing enumeration. -/
theorem exists_increasing_enumeration {α : Type*} (X : Finset α) (τ : α → ℝ)
    (hinj : Set.InjOn τ X) :
    ∃ e : Fin X.card ≃ {x // x ∈ X}, StrictMono (fun i => τ (e i)) := by
  classical
  let : LinearOrder {x // x ∈ X} := LinearOrder.lift'
    (fun x : {x // x ∈ X} => τ x) (fun x y h => Subtype.ext (hinj x.property y.property h))
  let e : Fin X.card ≃o {x // x ∈ X} := monoEquivOfFin _ (by simp)
  refine ⟨e.toEquiv, ?_⟩
  intro a b hab
  exact e.strictMono hab

/-- Chosen tube witnesses, ordered separately for one prime-square set. -/
structure OrderedTubeWitnesses {N : ℕ} (f : UnitMeshCurve N) (W : ℝ)
    (p : GaussianInt) (X : Finset GaussianInt) where
  point : Fin X.card ≃ {z // z ∈ X}
  time : Fin X.card → ℝ
  increasing : StrictMono time
  time_mem : ∀ i, time i ∈ Set.Icc (0 : ℝ) N
  lattice : ∀ i, p ^ 2 ∣ (point i).val
  close : ∀ i, ‖((point i).val : ℂ) - f (time i)‖ ≤ W

/-- Actual finite tube sets admit ordered witnesses, without a generic ordering hypothesis. -/
theorem exists_orderedTubeWitnesses {N : ℕ} (f : UnitMeshCurve N) {W : ℝ}
    {p : GaussianInt} (hW : 2 * W < (q p : ℝ)) (X : Finset GaussianInt)
    (hlattice : ∀ z ∈ X, p ^ 2 ∣ z)
    (htube : ∀ z ∈ X, (z : ℂ) ∈ curveTube f W) :
    Nonempty (OrderedTubeWitnesses f W p X) := by
  classical
  choose τ hτ using fun z : {z // z ∈ X} => htube z z.property
  let τ' : GaussianInt → ℝ := fun z => if hz : z ∈ X then τ ⟨z, hz⟩ else 0
  have ht : ∀ z ∈ X, ‖(z : ℂ) - f (τ' z)‖ ≤ W := by
    intro z hz
    simpa only [τ', dite_eq_left hz] using (hτ ⟨z, hz⟩).2
  obtain ⟨e, he⟩ := exists_increasing_enumeration X τ'
    (tube_witness_time_inj f hW X τ' hlattice ht)
  refine ⟨⟨e, fun i => τ' (e i), he, ?_, ?_, ?_⟩⟩
  · intro i
    simpa only [τ', dite_eq_left (e i).property] using (hτ (e i)).1
  · intro i
    exact hlattice _ (e i).property
  · intro i
    exact ht _ (e i).property

/-- Left endpoint index of a gap in an ordered list. -/
def gapLeft {m : ℕ} (i : Fin (m - 1)) : Fin m := ⟨i, by omega⟩

/-- Right endpoint index of a gap in an ordered list. -/
def gapRight {m : ℕ} (i : Fin (m - 1)) : Fin m := ⟨i + 1, by omega⟩

@[simp] theorem gapLeft_succ {m : ℕ} (i : Fin m) :
    gapLeft (m := m + 1) i = i.castSucc := by ext; rfl

@[simp] theorem gapRight_succ {m : ℕ} (i : Fin m) :
    gapRight (m := m + 1) i = i.succ := by ext; rfl

/-- There are exactly `(|X|-1)₊` consecutive gaps, including the empty case. -/
def OrderedTubeWitnesses.gapLength {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} (o : OrderedTubeWitnesses f W p X)
    (i : Fin (X.card - 1)) : ℝ := o.time (gapRight i) - o.time (gapLeft i)

theorem OrderedTubeWitnesses.gap_pos {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} (o : OrderedTubeWitnesses f W p X)
    (i : Fin (X.card - 1)) : 0 < o.gapLength i := by
  exact sub_pos.mpr (o.increasing (by simp [gapLeft, gapRight, Fin.lt_def]))

theorem OrderedTubeWitnesses.gap_lower {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} (o : OrderedTubeWitnesses f W p X)
    (i : Fin (X.card - 1)) : (q p : ℝ) - 2 * W ≤ o.gapLength i := by
  have hne : (o.point (gapLeft i)).val ≠ (o.point (gapRight i)).val := by
    intro heq
    have hi := o.point.injective (Subtype.ext heq)
    have hv := congrArg Fin.val hi
    simp [gapLeft, gapRight] at hv
  have hg := tube_witness_gap f (o.lattice (gapLeft i)) (o.lattice (gapRight i))
    hne (o.close (gapLeft i)) (o.close (gapRight i))
  have ht : o.time (gapLeft i) ≤ o.time (gapRight i) :=
    (o.increasing (by simp [gapLeft, gapRight, Fin.lt_def])).le
  simpa only [OrderedTubeWitnesses.gapLength, abs_of_nonpos (sub_nonpos.mpr ht), neg_sub]
    using hg

/-- Every individual gap lies inside the finite time support. -/
theorem OrderedTubeWitnesses.gap_le_duration {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} (o : OrderedTubeWitnesses f W p X)
    (i : Fin (X.card - 1)) : o.gapLength i ≤ N := by
  have hl := (o.time_mem (gapLeft i)).1
  have hr := (o.time_mem (gapRight i)).2
  dsimp [OrderedTubeWitnesses.gapLength]
  linarith

/-- Each sufficiently long consecutive gap has the paper's actual strict dyadic capture. -/
theorem OrderedTubeWitnesses.gap_capture {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} (o : OrderedTubeWitnesses f W p X)
    (i : Fin (X.card - 1)) (hd : 2 ≤ o.gapLength i) :
    ∃ n : ℕ, 8 * o.gapLength i ≤ (dyadicScale n : ℝ) ∧
      (dyadicScale n : ℝ) < 16 * o.gapLength i ∧
      ∃ j : ℤ, (j = 0 ∨ j = 1) ∧ ∃ m : ℤ,
        Set.Icc (o.time (gapLeft i)) (o.time (gapRight i)) ⊆
          Set.Ioo (gridEndpoint n j m : ℝ) (gridEndpoint n j (m + 1) : ℝ) :=
  exists_two_grid_capture hd rfl

/-- The assignment data for an actual consecutive gap. -/
structure CapturedTubeGap {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} (o : OrderedTubeWitnesses f W p X)
    (i : Fin (X.card - 1)) where
  cell : TubeCell
  scale_lower : 8 * o.gapLength i ≤ cell.length
  scale_upper : cell.length < 16 * o.gapLength i
  capture : Set.Icc (o.time (gapLeft i)) (o.time (gapRight i)) ⊆
    Set.Ioo cell.left cell.right

/-- Each sufficiently long gap has an actual labelled cell assignment. -/
theorem exists_capturedTubeGap {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} (o : OrderedTubeWitnesses f W p X)
    (i : Fin (X.card - 1)) (hd : 2 ≤ o.gapLength i) :
    Nonempty (CapturedTubeGap o i) := by
  obtain ⟨n, hlo, hhi, j, hj, m, hcap⟩ := o.gap_capture i hd
  have hscale : (dyadicScale n : ℝ) = (2 : ℝ) ^ n := by simp [dyadicScale]
  rcases hj with rfl | rfl
  · exact ⟨⟨⟨n, 0, m⟩, by simpa only [TubeCell.length, hscale] using hlo,
      by simpa only [TubeCell.length, hscale] using hhi, hcap⟩⟩
  · exact ⟨⟨⟨n, 1, m⟩, by simpa only [TubeCell.length, hscale] using hlo,
      by simpa only [TubeCell.length, hscale] using hhi, hcap⟩⟩

/-- The chosen assignment is a function, so every gap is charged exactly once. -/
def chooseCapturedTubeGap {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} (o : OrderedTubeWitnesses f W p X)
    (i : Fin (X.card - 1)) (hd : 2 ≤ o.gapLength i) : CapturedTubeGap o i :=
  Classical.choice (exists_capturedTubeGap o i hd)

/-- The scale of a captured gap is bounded by the actual finite curve duration. -/
theorem CapturedTubeGap.length_lt_duration {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} {o : OrderedTubeWitnesses f W p X}
    {i : Fin (X.card - 1)} (g : CapturedTubeGap o i) : g.cell.length < 16 * N :=
  g.scale_upper.trans_le (mul_le_mul_of_nonneg_left (o.gap_le_duration i) (by norm_num))

/-- Captured cells contain actual support times and therefore meet `[0,N]`. -/
theorem CapturedTubeGap.support_overlap {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} {o : OrderedTubeWitnesses f W p X}
    {i : Fin (X.card - 1)} (g : CapturedTubeGap o i) :
    g.cell.left < N ∧ 0 < g.cell.right := by
  have horder := (o.gap_pos i)
  have ht : o.time (gapLeft i) ≤ o.time (gapRight i) := by
    dsimp [OrderedTubeWitnesses.gapLength] at horder
    linarith
  have hl := g.capture ⟨le_rfl, ht⟩
  have hr := g.capture ⟨ht, le_rfl⟩
  exact ⟨hl.1.trans_le (o.time_mem (gapLeft i)).2,
    (o.time_mem (gapRight i)).1.trans_lt hr.2⟩

/-- Large prime norms and the width constraint make every gap long enough to assign. -/
theorem OrderedTubeWitnesses.gap_large {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} (o : OrderedTubeWitnesses f W p X)
    (hq : (4 : ℝ) ≤ q p) (hW : 4 * W ≤ q p) (i : Fin (X.card - 1)) :
    2 ≤ o.gapLength i := by
  have hg := o.gap_lower i
  linarith

/-- Every assigned cell has length at least four times its prime norm. -/
theorem CapturedTubeGap.four_q_le_length {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} {o : OrderedTubeWitnesses f W p X}
    {i : Fin (X.card - 1)} (g : CapturedTubeGap o i) (hW : 4 * W ≤ q p) :
    4 * (q p : ℝ) ≤ g.cell.length := by
  have hg := o.gap_lower i
  have hs := g.scale_lower
  linarith

/-- The finite set of all prime-labelled consecutive gaps. -/
abbrev TubeGapIndex (F : Finset GaussianInt) (X : GaussianInt → Finset GaussianInt) :=
  Σ p : {p // p ∈ F}, Fin ((X p).card - 1)

/-- Its cardinality is exactly the repeated-incidence quantity in Proposition 8. -/
theorem card_tubeGapIndex (F : Finset GaussianInt) (X : GaussianInt → Finset GaussianInt) :
    Fintype.card (TubeGapIndex F X) = ∑ p ∈ F, ((X p).card - 1) := by
  classical
  simp only [TubeGapIndex, Fintype.card_sigma, Fintype.card_fin]
  exact Finset.sum_attach F (fun p => (X p).card - 1)

/-- Exact finite telescoping for consecutive indices. -/
theorem sum_consecutive_differences {m : ℕ} (t : Fin (m + 1) → ℝ) :
    ∑ i : Fin m, (t i.succ - t i.castSucc) = t (Fin.last m) - t 0 := by
  rw [Finset.sum_sub_distrib]
  have hleft := Fin.sum_univ_succ t
  have hright := Fin.sum_univ_castSucc t
  linarith

/-- The entire ordered gap family has total duration at most `N`. -/
theorem sum_ordered_gaps_le_duration {m : ℕ} (t : Fin m → ℝ) {N : ℝ}
    (hbound : ∀ i, 0 ≤ t i ∧ t i ≤ N) (hN : 0 ≤ N) :
    ∑ i : Fin (m - 1), (t (gapRight i) - t (gapLeft i)) ≤ N := by
  cases m with
  | zero => simpa using hN
  | succ m =>
    have hsum : (∑ i : Fin m, (t (gapRight i) - t (gapLeft i))) =
        t (Fin.last m) - t 0 := by
      simpa only [gapLeft_succ, gapRight_succ] using sum_consecutive_differences t
    change (∑ i : Fin m, (t (gapRight i) - t (gapLeft i))) ≤ N
    rw [hsum]
    have h := sub_le_sub (hbound (Fin.last m)).2 (hbound 0).1
    simpa only [sub_zero] using h

theorem OrderedTubeWitnesses.sum_gap_le_duration {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {p : GaussianInt} {X : Finset GaussianInt} (o : OrderedTubeWitnesses f W p X) :
    ∑ i : Fin (X.card - 1), o.gapLength i ≤ N :=
  sum_ordered_gaps_le_duration o.time o.time_mem (Nat.cast_nonneg N)

/-- Clipping an ordered list proves the packing bound for any subfamily of gaps. -/
theorem sum_captured_gaps_le {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (S : Finset (Fin m)) {a b : ℝ} (hab : a ≤ b)
    (hcapture : ∀ i ∈ S, a ≤ t i.castSucc ∧ t i.succ ≤ b) :
    ∑ i ∈ S, (t i.succ - t i.castSucc) ≤ b - a := by
  let c : Fin (m + 1) → ℝ := fun i => max a (min b (t i))
  have hmono : Monotone c := by
    intro i j hij
    exact max_le_max_left a (min_le_min_left b (ht hij))
  have hc (i : Fin m) (hi : i ∈ S) :
      c i.succ - c i.castSucc = t i.succ - t i.castSucc := by
    obtain ⟨hl, hr⟩ := hcapture i hi
    have htime : t i.castSucc ≤ t i.succ := ht (by simp [Fin.le_def])
    simp only [c, min_eq_right hr, max_eq_right (hl.trans htime),
      min_eq_right (htime.trans hr), max_eq_right hl]
  calc
    ∑ i ∈ S, (t i.succ - t i.castSucc) = ∑ i ∈ S, (c i.succ - c i.castSucc) := by
      exact Finset.sum_congr rfl (fun i hi => (hc i hi).symm)
    _ ≤ ∑ i : Fin m, (c i.succ - c i.castSucc) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun i _ _ => sub_nonneg.mpr (hmono (by simp [Fin.le_def])))
    _ = c (Fin.last m) - c 0 := sum_consecutive_differences c
    _ ≤ b - a := by
      have hlast : c (Fin.last m) ≤ b := max_le hab (min_le_left _ _)
      have hfirst : a ≤ c 0 := le_max_left _ _
      linarith

/-- At most sixteen disjoint ordered gaps can have the assignment scale of one cell. -/
theorem card_captured_gaps_le_sixteen {m : ℕ} (t : Fin m → ℝ) (ht : Monotone t)
    (S : Finset (Fin (m - 1))) {a b : ℝ} (hab : a < b)
    (hcapture : ∀ i ∈ S, a ≤ t (gapLeft i) ∧ t (gapRight i) ≤ b)
    (hscale : ∀ i ∈ S, b - a < 16 * (t (gapRight i) - t (gapLeft i))) : S.card ≤ 16 := by
  cases m with
  | zero =>
    have hS : S = ∅ := Finset.eq_empty_of_forall_notMem (fun i => Fin.elim0 i)
    simp [hS]
  | succ m =>
    have hsum : (∑ i ∈ S, (t (gapRight i) - t (gapLeft i))) ≤ b - a := by
      convert sum_captured_gaps_le t ht S hab.le hcapture using 1
      apply Finset.sum_congr rfl
      intro i _
      rw [gapLeft_succ, gapRight_succ]
    have heach : (S.card : ℝ) * (b - a) ≤
        16 * ∑ i ∈ S, (t (gapRight i) - t (gapLeft i)) := by
      calc
        (S.card : ℝ) * (b - a) = ∑ _i ∈ S, (b - a) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ S, 16 * (t (gapRight i) - t (gapLeft i)) :=
          Finset.sum_le_sum (fun i hi => (hscale i hi).le)
        _ = 16 * ∑ i ∈ S, (t (gapRight i) - t (gapLeft i)) := by rw [Finset.mul_sum]
    have hreal : (S.card : ℝ) ≤ 16 := by nlinarith
    exact_mod_cast hreal

/-- Actual consecutive lattice witnesses satisfy the per-prime, per-cell packing rule. -/
theorem OrderedTubeWitnesses.card_captured_le_sixteen {N : ℕ} {f : UnitMeshCurve N}
    {W : ℝ} {p : GaussianInt} {X : Finset GaussianInt}
    (o : OrderedTubeWitnesses f W p X) (S : Finset (Fin (X.card - 1)))
    {a b : ℝ} (hab : a < b)
    (hcapture : ∀ i ∈ S, a ≤ o.time (gapLeft i) ∧ o.time (gapRight i) ≤ b)
    (hscale : ∀ i ∈ S, b - a < 16 * o.gapLength i) : S.card ≤ 16 :=
  card_captured_gaps_le_sixteen o.time o.increasing.monotone S hab hcapture hscale

/-- The Gaussian quotient of a difference is nonzero for distinct lattice points. -/
theorem exists_square_lattice_difference {p z z' : GaussianInt}
    (hz : p ^ 2 ∣ z) (hz' : p ^ 2 ∣ z') (hne : z ≠ z') :
    ∃ w : GaussianInt, w ≠ 0 ∧ z - z' = p ^ 2 * w := by
  obtain ⟨w, hw⟩ := dvd_sub hz hz'
  refine ⟨w, ?_, hw⟩
  intro hw0
  apply hne
  exact sub_eq_zero.mp (by simpa [hw0] using hw)

/-- Exact modulus identity underlying the local angular restriction. -/
theorem square_lattice_difference_norm {p z z' w : GaussianInt}
    (hw : z - z' = p ^ 2 * w) :
    ‖(z : ℂ) - (z' : ℂ)‖ = (q p : ℝ) * ‖(w : ℂ)‖ := by
  rw [← map_sub, hw, map_mul, norm_mul, complex_norm_sq]

/-- The finite quotient search radius for a gap assigned to a cell. -/
theorem square_lattice_quotient_norm_le {N : ℕ} (f : UnitMeshCurve N)
    {W t u ell T : ℝ} {p z z' w : GaussianInt}
    (hT : 0 < T) (hq : T ≤ (q p : ℝ)) (hw : z - z' = p ^ 2 * w)
    (hzt : ‖(z : ℂ) - f t‖ ≤ W) (hzu : ‖(z' : ℂ) - f u‖ ≤ W)
    (hgap : |t - u| ≤ ell / 8) (hwidth : 2 * W ≤ ell / 8) :
    ‖(w : ℂ)‖ ≤ ell / T := by
  have hnorm := tube_witness_dist_le f hzt hzu
  rw [square_lattice_difference_norm hw] at hnorm
  apply (le_div_iff₀ hT).mpr
  have hn := norm_nonneg (w : ℂ)
  nlinarith

/-- A cell assignment for every actual prime-labelled gap. -/
abbrev TubeGapAssignment {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    (F : Finset GaussianInt) (X : GaussianInt → Finset GaussianInt)
    (o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)) :=
  (g : TubeGapIndex F X) → CapturedTubeGap (o g.1) g.2

/-- Actual square-lattice witnesses produce a finite assignment family. -/
def makeTubeGapAssignment {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    (F : Finset GaussianInt) (X : GaussianInt → Finset GaussianInt)
    (o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p))
    (hq : ∀ p ∈ F, (4 : ℝ) ≤ q p) (hW : ∀ p ∈ F, 4 * W ≤ q p) :
    TubeGapAssignment F X o := fun g =>
  chooseCapturedTubeGap (o g.1) g.2
    ((o g.1).gap_large (hq _ g.1.property) (hW _ g.1.property) g.2)

/-- Only cells that actually receive a gap are retained. -/
def activeTubeCells {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) : Finset TubeCell :=
  Finset.univ.image (fun g => (A g).cell)

/-- The consecutive gaps of a fixed prime assigned to a fixed cell. -/
def primeCellGaps {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (p : {p // p ∈ F}) (c : TubeCell) :
    Finset (Fin ((X p).card - 1)) := Finset.univ.filter (fun i => (A ⟨p, i⟩).cell = c)

/-- Per-cell incidence is a finite sum over its prime fibres. -/
def cellGapCount {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (c : TubeCell) : ℕ :=
  ∑ p : {p // p ∈ F}, (primeCellGaps A p c).card

theorem primeCellGaps_card_le_sixteen {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (p : {p // p ∈ F}) (c : TubeCell) :
    (primeCellGaps A p c).card ≤ 16 := by
  classical
  apply (o p).card_captured_le_sixteen (primeCellGaps A p c)
    (a := c.left) (b := c.right)
  · have h := c.right_sub_left
    linarith [c.length_pos]
  · intro i hi
    have heq : (A ⟨p, i⟩).cell = c := (Finset.mem_filter.mp hi).2
    have hpos := (o p).gap_pos i
    have ht : (o p).time (gapLeft i) ≤ (o p).time (gapRight i) := by
      dsimp [OrderedTubeWitnesses.gapLength] at hpos
      linarith
    have hl := (A ⟨p, i⟩).capture ⟨le_rfl, ht⟩
    have hr := (A ⟨p, i⟩).capture ⟨ht, le_rfl⟩
    rw [heq] at hl hr
    exact ⟨hl.1.le, hr.2.le⟩
  · intro i hi
    have heq : (A ⟨p, i⟩).cell = c := (Finset.mem_filter.mp hi).2
    have hs := (A ⟨p, i⟩).scale_upper
    rw [heq] at hs
    simpa only [c.right_sub_left] using hs

/-- Summing over the active cells counts each original consecutive gap exactly once. -/
theorem sum_cellGapCount {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) :
    ∑ c ∈ activeTubeCells A, cellGapCount A c = ∑ p ∈ F, ((X p).card - 1) := by
  classical
  unfold cellGapCount
  rw [Finset.sum_comm]
  have hprime (p : {p // p ∈ F}) :
      ∑ c ∈ activeTubeCells A, (primeCellGaps A p c).card = (X p).card - 1 := by
    have hmap : ∀ i ∈ (Finset.univ : Finset (Fin ((X p).card - 1))),
        (A ⟨p, i⟩).cell ∈ activeTubeCells A := by
      intro i _
      exact Finset.mem_image.mpr ⟨⟨p, i⟩, Finset.mem_univ _, rfl⟩
    simpa only [primeCellGaps, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_eq_sum_card_fiberwise hmap).symm
  simp_rw [hprime]
  exact Finset.sum_attach F (fun p => (X p).card - 1)

/-- The finite prime support that can contribute to one active cell. -/
def cellPrimeSupport {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (c : TubeCell) : Finset {p // p ∈ F} :=
  Finset.univ.filter (fun p => (primeCellGaps A p c).Nonempty)

/-- The local prime count is converted into an actual gap count with factor sixteen. -/
theorem cellGapCount_le_sixteen_mul_primeSupport {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (c : TubeCell) :
    cellGapCount A c ≤ 16 * (cellPrimeSupport A c).card := by
  classical
  have heq : cellGapCount A c = ∑ p ∈ cellPrimeSupport A c, (primeCellGaps A p c).card := by
    unfold cellGapCount cellPrimeSupport
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : (primeCellGaps A p c).Nonempty
    · simp only [ite_eq_left hp]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hp]
  rw [heq]
  calc
    _ ≤ ∑ _p ∈ cellPrimeSupport A c, 16 :=
      Finset.sum_le_sum (fun p _ => primeCellGaps_card_le_sixteen A p c)
    _ = 16 * (cellPrimeSupport A c).card := by simp [mul_comm]

/-- A unit complex rotation gives a contractive transverse coordinate. -/
theorem transverse_abs_le_norm (eta v : ℂ) (heta : ‖eta‖ = 1) :
    |(eta * v).im| ≤ ‖v‖ := by
  calc
    |(eta * v).im| ≤ ‖eta * v‖ := Complex.abs_im_le_norm _
    _ = ‖v‖ := by rw [norm_mul, heta, one_mul]

/-- The projected imaginary coordinate is constant along the endpoint chord. -/
theorem chord_transverse_eq (eta a b : ℂ) (r : ℝ)
    (hline : (eta * (b - a)).im = 0) :
    (eta * (complexChord a b r - a)).im = 0 := by
  have he : eta * (complexChord a b r - a) = (r : ℂ) * (eta * (b - a)) := by
    unfold complexChord
    ring
  rw [he]
  simp [Complex.mul_im, hline]

/-- The two witness points inherit the transverse deviation of their common cell. -/
theorem transverse_difference_le {eta a b z z' : ℂ} {r r' R : ℝ}
    (heta : ‖eta‖ = 1) (hline : (eta * (b - a)).im = 0)
    (hz : ‖z - complexChord a b r‖ ≤ R)
    (hz' : ‖z' - complexChord a b r'‖ ≤ R) :
    |(eta * (z - z')).im| ≤ 2 * R := by
  have hz0 := transverse_abs_le_norm eta (z - complexChord a b r) heta
  have hz1 := transverse_abs_le_norm eta (z' - complexChord a b r') heta
  have hl0 := chord_transverse_eq eta a b r hline
  have hl1 := chord_transverse_eq eta a b r' hline
  have he : (eta * (z - z')).im =
      (eta * (z - complexChord a b r)).im -
      (eta * (z' - complexChord a b r')).im := by
    have hc : (eta * (z - z')).im =
        (eta * (z - complexChord a b r)).im -
        (eta * (z' - complexChord a b r')).im +
        (eta * (complexChord a b r - a)).im -
        (eta * (complexChord a b r' - a)).im := by
      simp only [mul_sub, Complex.sub_im]
      ring
    rw [hl0, hl1] at hc
    linarith
  rw [he]
  exact (abs_sub _ _).trans (by linarith)

/-- Every endpoint chord admits a unit rotation making its transverse coordinate zero. -/
theorem exists_chord_rotation (a b : ℂ) :
    ∃ eta : ℂ, ‖eta‖ = 1 ∧ (eta * (b - a)).im = 0 := by
  by_cases hd : b - a = 0
  · exact ⟨1, by simp, by simp [hd]⟩
  · let eta : ℂ := starRingEnd ℂ (b - a) / (‖b - a‖ : ℂ)
    have hn : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr hd
    refine ⟨eta, ?_, ?_⟩
    · change ‖starRingEnd ℂ (b - a) / (‖b - a‖ : ℂ)‖ = 1
      rw [norm_div, Complex.norm_conj]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hn]
    · have he : eta * (b - a) = (‖b - a‖ : ℂ) := by
        dsimp [eta]
        rw [div_mul_eq_mul_div, Complex.conj_mul']
        simp [hn, pow_two]
      rw [he]
      simp

/-- Actual tube witnesses in one grid cell satisfy the local line restriction. -/
theorem tube_transverse_difference_bound {N : ℕ} (f : UnitMeshCurve N)
    (n : ℕ) (j m : ℤ) {W t u : ℝ} {z z' eta : ℂ}
    (ht : t ∈ gridCell n j m) (hu : u ∈ gridCell n j m)
    (hz : ‖z - f t‖ ≤ W) (hz' : ‖z' - f u‖ ≤ W)
    (heta : ‖eta‖ = 1)
    (hline : (eta * (f (gridEndpoint n j (m + 1) : ℝ) -
      f (gridEndpoint n j m : ℝ))).im = 0) :
    |(eta * (z - z')).im| ≤ 2 * (gridMaxDeviation f.integerSamples n j m + W) := by
  have htdev := f.grid_deviation_le n j m t ht
  have hudev := f.grid_deviation_le n j m u hu
  let a := f (gridEndpoint n j m : ℝ)
  let b := f (gridEndpoint n j (m + 1) : ℝ)
  let rt := (t - (gridEndpoint n j m : ℝ)) / (2 : ℝ) ^ n
  let ru := (u - (gridEndpoint n j m : ℝ)) / (2 : ℝ) ^ n
  apply transverse_difference_le (r := rt) (r' := ru) heta hline
  · have htri : ‖z - complexChord a b rt‖ ≤ ‖z - f t‖ + ‖f t - complexChord a b rt‖ := by
      simpa only [dist_eq_norm] using dist_triangle z (f t) (complexChord a b rt)
    exact htri.trans (by linarith)
  · have htri : ‖z' - complexChord a b ru‖ ≤ ‖z' - f u‖ + ‖f u - complexChord a b ru‖ := by
      simpa only [dist_eq_norm] using dist_triangle z' (f u) (complexChord a b ru)
    exact htri.trans (by linarith)

end
end FreshGaussian
end AxleModule35
-- END ORIGINAL MODULE FreshGaussian.TubeIncidence

-- BEGIN ORIGINAL MODULE FreshGaussian.TubeActiveCells
section AxleModule36

/-! # Finite counts of active cells in the two integer grids -/

open scoped BigOperators

namespace FreshGaussian

/-- A fixed mesh has at most `N/L+2` cells whose interiors meet `[0,N]`.
This proof only compares the smallest and largest integer cell indices. -/
theorem card_integer_cells_overlap_le
    (S : Finset ℤ) (a L N : ℝ) (hL : 0 < L) (hN : 0 ≤ N)
    (hS : ∀ i ∈ S, a + (i : ℝ) * L < N ∧ 0 < a + ((i : ℝ) + 1) * L) :
    (S.card : ℝ) ≤ N / L + 2 := by
  classical
  by_cases hne : S.Nonempty
  · let lo := S.min' hne
    let hi := S.max' hne
    have hlo : lo ∈ S := Finset.min'_mem S hne
    have hhi : hi ∈ S := Finset.max'_mem S hne
    have hlohi : lo ≤ hi := Finset.min'_le _ _ hhi
    have hsub : S ⊆ Finset.Icc lo hi := by
      intro i hiS
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hiS, Finset.le_max' _ _ hiS⟩
    have hcard : (S.card : ℤ) ≤ hi + 1 - lo := by
      calc
        _ ≤ ((Finset.Icc lo hi).card : ℤ) := by exact_mod_cast Finset.card_le_card hsub
        _ = _ := Int.card_Icc_of_le lo hi (by omega)
    have hcardR : (S.card : ℝ) ≤ (hi : ℝ) + 1 - (lo : ℝ) := by exact_mod_cast hcard
    have hmul := mul_le_mul_of_nonneg_right hcardR hL.le
    have hleft := (hS hi hhi).1
    have hright := (hS lo hlo).2
    have hbound : (S.card : ℝ) * L ≤ N + 2 * L := by nlinarith
    calc
      _ ≤ (N + 2 * L) / L := (le_div_iff₀ hL).mpr hbound
      _ = _ := by field_simp
  · have hzero : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp only [hzero, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Active cells at a fixed level and grid label. -/
def tubeCellsLevelLabel (C : Finset TubeCell) (n : ℕ) (j : Fin 2) : Finset TubeCell :=
  C.filter (fun c => c.level = n ∧ c.label = j)

/-- The paper's active-cell count, uniformly in both integer offsets. -/
theorem tubeCell_card_level_label_le
    (C : Finset TubeCell) (N : ℝ) (n : ℕ) (j : Fin 2) (hN : 0 ≤ N)
    (hsupport : ∀ c ∈ C, c.left < N ∧ 0 < c.right) :
    ((tubeCellsLevelLabel C n j).card : ℝ) ≤ N / (2 : ℝ) ^ n + 2 := by
  classical
  let A := tubeCellsLevelLabel C n j
  let S := A.image TubeCell.index
  have hinj : Set.InjOn TubeCell.index (A : Set TubeCell) := by
    intro c hc d hd hidx
    have hc' := (Finset.mem_filter.mp hc).2
    have hd' := (Finset.mem_filter.mp hd).2
    cases c
    cases d
    simp_all
  have hcard : S.card = A.card := Finset.card_image_iff.mpr hinj
  rw [← hcard]
  apply card_integer_cells_overlap_le S (gridOffset n j : ℝ) ((2 : ℝ) ^ n) N
    (pow_pos (by norm_num) _) hN
  intro i hi
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hi
  have hcmem := (Finset.mem_filter.mp hc).1
  have hc' := (Finset.mem_filter.mp hc).2
  have hs := hsupport c hcmem
  simpa only [TubeCell.left, TubeCell.right, gridEndpoint, hc'.1, hc'.2, Int.cast_add,
    Int.cast_mul, dyadicScale, Int.cast_pow, Int.cast_ofNat, Int.cast_one] using hs

/-- Cells of one level, with both grid labels retained. -/
def tubeCellsLevel (C : Finset TubeCell) (n : ℕ) : Finset TubeCell :=
  C.filter (fun c => c.level = n)

/-- The two labelled grids together have total active length at most
`2N+4*2^n` at one level. -/
theorem sum_tubeCell_length_level_le_explicit
    (C : Finset TubeCell) (N : ℝ) (n : ℕ) (hN : 0 ≤ N)
    (hsupport : ∀ c ∈ C, c.left < N ∧ 0 < c.right) :
    (∑ c ∈ tubeCellsLevel C n, c.length) ≤ 2 * N + 4 * (2 : ℝ) ^ n := by
  classical
  let A := tubeCellsLevel C n
  have hcard : A.card = ∑ j : Fin 2, (tubeCellsLevelLabel C n j).card := by
    have hf := Finset.card_eq_sum_card_fiberwise
      (s := A) (t := (Finset.univ : Finset (Fin 2))) (f := TubeCell.label)
      (fun _ _ => Finset.mem_univ _)
    rw [hf]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ext c
    simp only [A, tubeCellsLevel, tubeCellsLevelLabel, Finset.mem_filter, and_assoc]
  have hcount : (A.card : ℝ) ≤ 2 * (N / (2 : ℝ) ^ n + 2) := by
    rw [hcard, Nat.cast_sum]
    calc
      _ ≤ ∑ _j : Fin 2, (N / (2 : ℝ) ^ n + 2) := by
        exact Finset.sum_le_sum (fun j _ => tubeCell_card_level_label_le C N n j hN hsupport)
      _ = _ := by simp; ring
  have hsum : (∑ c ∈ tubeCellsLevel C n, c.length) = (A.card : ℝ) * (2 : ℝ) ^ n := by
    calc
      _ = ∑ _c ∈ A, (2 : ℝ) ^ n := by
        apply Finset.sum_congr rfl
        intro c hc
        have hc' := (Finset.mem_filter.mp hc).2
        simp only [TubeCell.length, hc']
      _ = _ := by simp
  rw [hsum]
  have hL : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_right hcount hL.le
  have hdiv : N / (2 : ℝ) ^ n * (2 : ℝ) ^ n = N := div_mul_cancel₀ N hL.ne'
  nlinarith

/-- The uniform `66N` length bound used when summing the local tube counts.
All cells of an active family have length less than `16N`. -/
theorem sum_tubeCell_length_level_le
    (C : Finset TubeCell) (N : ℝ) (n : ℕ) (hN : 0 ≤ N)
    (hsupport : ∀ c ∈ C, c.left < N ∧ 0 < c.right)
    (hscale : ∀ c ∈ C, c.length < 16 * N) :
    (∑ c ∈ tubeCellsLevel C n, c.length) ≤ 66 * N := by
  classical
  by_cases hne : (tubeCellsLevel C n).Nonempty
  · obtain ⟨c, hc⟩ := hne
    have hc' := (Finset.mem_filter.mp hc).2
    have hL : (2 : ℝ) ^ n < 16 * N := by
      simpa only [TubeCell.length, hc'] using hscale c (Finset.mem_filter.mp hc).1
    exact (sum_tubeCell_length_level_le_explicit C N n hN hsupport).trans (by linarith)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    positivity

end FreshGaussian
end AxleModule36
-- END ORIGINAL MODULE FreshGaussian.TubeActiveCells

-- BEGIN ORIGINAL MODULE FreshGaussian.TubeBands
section AxleModule37

/-! Finite scalar summation of the two local prime-band bounds. -/
namespace FreshGaussian

open scoped BigOperators
noncomputable section

/-- Finite geometric tails, including arbitrary omitted indices. -/
theorem finite_geometric_tail_le (S : Finset ℕ) (r : ℝ) (m : ℕ)
    (hr : 0 ≤ r) (hr1 : r < 1) (hm : ∀ s ∈ S, m ≤ s) :
    ∑ s ∈ S, r ^ s ≤ r ^ m / (1 - r) := by
  classical
  let M := max (S.sup id + 1) m
  have hsub : S ⊆ Finset.Ico m M := by
    intro s hs
    exact Finset.mem_Ico.mpr ⟨hm s hs,
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hs)).trans_le (Nat.le_max_left _ _)⟩
  have hsum : (∑ s ∈ S, r ^ s) ≤ ∑ s ∈ Finset.Ico m M, r ^ s :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => pow_nonneg hr s)
  have hg := geom_sum_Ico_mul_neg r (Nat.le_max_right (S.sup id + 1) m)
  apply (le_div_iff₀ (by linarith : 0 < 1 - r)).mpr
  have hh := mul_le_mul_of_nonneg_right hsum (by linarith : 0 ≤ 1 - r)
  rw [hg] at hh
  linarith [pow_nonneg hr M]

/-- Increasing dyadic prefixes are controlled by their last scale. -/
theorem finite_two_pow_prefix_le (S : Finset ℕ) (m : ℕ)
    (hm : ∀ s ∈ S, s ≤ m) :
    ∑ s ∈ S, (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (m + 1) := by
  have hsub : S ⊆ Finset.range (m + 1) := by
    intro s hs
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hm s hs))
  have hsum : (∑ s ∈ S, (2 : ℝ) ^ s) ≤ ∑ s ∈ Finset.range (m + 1), (2 : ℝ) ^ s :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => by positivity)
  have hg := geom_sum_mul (2 : ℝ) (m + 1)
  norm_num at hg
  linarith

/-- The geometric minimum is summable uniformly in the location of its
crossing point.  All indices and sums are finite. -/
theorem finite_dyadic_min_le_four_sqrt (S : Finset ℕ) (ell e : ℝ)
    (hell : 0 < ell) (he : 0 ≤ e) :
    ∑ s ∈ S, min ((2 : ℝ) ^ s / ell) (e * ell / (2 : ℝ) ^ s) ≤
      4 * Real.sqrt e := by
  classical
  have hsqrt : 0 ≤ Real.sqrt e := Real.sqrt_nonneg e
  have hsq : Real.sqrt e ^ 2 = e := Real.sq_sqrt he
  by_cases he0 : e = 0
  · subst e
    simp only [zero_mul, zero_div, Real.sqrt_zero, mul_zero]
    exact Finset.sum_nonpos (fun s _ => min_le_right _ _)
  have hsqrtpos : 0 < Real.sqrt e := Real.sqrt_pos.2 (lt_of_le_of_ne he (Ne.symm he0))
  let a := ell * Real.sqrt e
  have ha : 0 < a := mul_pos hell hsqrtpos
  by_cases ha1 : 1 ≤ a
  · obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near ha1 (by norm_num : (1 : ℝ) < 2)
    let L := S.filter (fun s => s ≤ j)
    let H := S.filter (fun s => j < s)
    have hsplit : (∑ s ∈ S, min ((2 : ℝ) ^ s / ell) (e * ell / (2 : ℝ) ^ s)) =
        (∑ s ∈ L, min ((2 : ℝ) ^ s / ell) (e * ell / (2 : ℝ) ^ s)) +
        ∑ s ∈ H, min ((2 : ℝ) ^ s / ell) (e * ell / (2 : ℝ) ^ s) := by
      simpa only [L, H, not_le] using (Finset.sum_filter_add_sum_filter_not S
        (fun s => s ≤ j) (fun s => min ((2 : ℝ) ^ s / ell) (e * ell / (2 : ℝ) ^ s))).symm
    have hL : (∑ s ∈ L, min ((2 : ℝ) ^ s / ell) (e * ell / (2 : ℝ) ^ s)) ≤
        2 * Real.sqrt e := by
      calc
        _ ≤ ∑ s ∈ L, (2 : ℝ) ^ s / ell := Finset.sum_le_sum (fun _ _ => min_le_left _ _)
        _ = (∑ s ∈ L, (2 : ℝ) ^ s) / ell := by rw [Finset.sum_div]
        _ ≤ (2 : ℝ) ^ (j + 1) / ell :=
          div_le_div_of_nonneg_right (finite_two_pow_prefix_le L j
            (fun s hs => (Finset.mem_filter.mp hs).2)) hell.le
        _ ≤ 2 * Real.sqrt e := by
          apply (div_le_iff₀ hell).mpr
          rw [pow_succ]
          dsimp [a] at hj
          nlinarith
    have hH : (∑ s ∈ H, min ((2 : ℝ) ^ s / ell) (e * ell / (2 : ℝ) ^ s)) ≤
        2 * Real.sqrt e := by
      have ht := finite_geometric_tail_le H (1 / 2 : ℝ) (j + 1) (by norm_num)
        (by norm_num) (fun s hs => by have := (Finset.mem_filter.mp hs).2; omega)
      calc
        _ ≤ ∑ s ∈ H, e * ell / (2 : ℝ) ^ s := Finset.sum_le_sum (fun _ _ => min_le_right _ _)
        _ = e * ell * ∑ s ∈ H, (1 / 2 : ℝ) ^ s := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          rw [div_pow, one_pow]
          ring
        _ ≤ e * ell * ((1 / 2 : ℝ) ^ (j + 1) / (1 - 1 / 2)) :=
          mul_le_mul_of_nonneg_left ht (mul_nonneg he hell.le)
        _ ≤ 2 * Real.sqrt e := by
          rw [div_pow, one_pow, pow_succ]
          have hp : 0 < (2 : ℝ) ^ j := by positivity
          have hjr : a < (2 : ℝ) ^ j * 2 := by simpa only [pow_succ] using hj'
          have haexpr : e * ell = Real.sqrt e * a := by dsimp [a]; nlinarith [hsq]
          rw [haexpr]
          have hexpr : Real.sqrt e * a * (1 / ((2 : ℝ) ^ j * 2) / (1 - 1 / 2)) =
              Real.sqrt e * a / (2 : ℝ) ^ j := by field_simp; norm_num
          rw [hexpr]
          apply (div_le_iff₀ hp).mpr
          nlinarith
    rw [hsplit]
    linarith
  · have ht := finite_geometric_tail_le S (1 / 2 : ℝ) 0 (by norm_num) (by norm_num)
      (fun s _ => Nat.zero_le s)
    calc
      _ ≤ ∑ s ∈ S, e * ell / (2 : ℝ) ^ s := Finset.sum_le_sum (fun _ _ => min_le_right _ _)
      _ = e * ell * ∑ s ∈ S, (1 / 2 : ℝ) ^ s := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        rw [div_pow, one_pow]
        ring
      _ ≤ e * ell * ((1 / 2 : ℝ) ^ 0 / (1 - 1 / 2)) :=
        mul_le_mul_of_nonneg_left ht (mul_nonneg he hell.le)
      _ ≤ 4 * Real.sqrt e := by
        norm_num
        have haexpr : e * ell = Real.sqrt e * a := by dsimp [a]; nlinarith [hsq]
        rw [haexpr]
        nlinarith

/-- The high-band sieve error has the paper's `2^(-n/8)` decay. -/
theorem finite_high_band_error_le (S : Finset ℕ) (n : ℕ)
    (hhigh : ∀ s ∈ S, 9 * n ≤ 10 * s) :
    ∑ s ∈ S, ((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ s) ^ (-(5 / 4 : ℝ)) ≤
      ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) / 8)) /
        (1 - (2 : ℝ) ^ (-(5 / 4 : ℝ))) := by
  let r : ℝ := (2 : ℝ) ^ (-(5 / 4 : ℝ))
  let m : ℕ := (9 * n + 9) / 10
  have hr : 0 ≤ r := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hm : ∀ s ∈ S, m ≤ s := by intro s hs; have := hhigh s hs; dsimp [m]; omega
  have ht := finite_geometric_tail_le S r m hr hr1 hm
  have hmreal : 9 * (n : ℝ) ≤ 10 * (m : ℝ) := by
    have hh : 9 * n ≤ 10 * m := by dsimp [m]; omega
    exact_mod_cast hh
  have heq : ∀ s : ℕ, ((2 : ℝ) ^ s) ^ (-(5 / 4 : ℝ)) = r ^ s := by
    intro s
    dsimp [r]
    rw [← Real.rpow_natCast_mul (by norm_num),
      ← Real.rpow_mul_natCast (by norm_num)]
    congr 1
    ring
  have hscale : ((2 : ℝ) ^ n) ^ 2 * r ^ m ≤
      (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) / 8) := by
    have hp : ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ ((n : ℝ) * 2) := by
      simpa only [Nat.cast_ofNat, Real.rpow_natCast] using
        (Real.rpow_mul_natCast (x := (2 : ℝ)) (by norm_num) (n : ℝ) 2).symm
    have hq : r ^ m = (2 : ℝ) ^ (-(5 / 4 : ℝ) * (m : ℝ)) :=
      (Real.rpow_mul_natCast (by norm_num) _ m).symm
    rw [hp, hq, ← Real.rpow_add (by norm_num), ← Real.rpow_natCast (2 : ℝ) n,
      ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc
    _ = ((2 : ℝ) ^ n) ^ 2 * ∑ s ∈ S, r ^ s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun s _ => by rw [heq s])
    _ ≤ ((2 : ℝ) ^ n) ^ 2 * (r ^ m / (1 - r)) :=
      mul_le_mul_of_nonneg_left ht (sq_nonneg _)
    _ = (((2 : ℝ) ^ n) ^ 2 * r ^ m) / (1 - r) := by ring
    _ ≤ ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) / 8)) / (1 - r) :=
      div_le_div_of_nonneg_right hscale (by linarith)

/-- Below the high-band cutoff, the band bound alone gives geometric decay. -/
theorem finite_low_band_le (S : Finset ℕ) (n J : ℕ) (hJ : 0 < J)
    (hlow : ∀ s ∈ S, 10 * s < 9 * n) (hband : ∀ s ∈ S, J ≤ s) :
    ∑ s ∈ S, (2 : ℝ) ^ s / (s : ℝ) ≤
      2 * ((2 : ℝ) ^ n / (J : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) / 10) := by
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  let m := (9 * n) / 10
  have hm : ∀ s ∈ S, s ≤ m := by intro s hs; have := hlow s hs; dsimp [m]; omega
  have hmreal : (m : ℝ) ≤ 9 * (n : ℝ) / 10 := by
    have hh : 10 * m ≤ 9 * n := by dsimp [m]; omega
    have hh' : 10 * (m : ℝ) ≤ 9 * (n : ℝ) := by exact_mod_cast hh
    linarith
  have hpower : (2 : ℝ) ^ (m + 1) ≤
      2 * (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) / 10) := by
    rw [← Real.rpow_natCast (2 : ℝ) (m + 1), ← Real.rpow_natCast (2 : ℝ) n]
    have he : 2 * (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 10) =
        (2 : ℝ) ^ (1 + (n : ℝ) - (n : ℝ) / 10) := by
      have h1 := Real.rpow_add (x := (2 : ℝ)) (by norm_num) (1 : ℝ) (n : ℝ)
      rw [Real.rpow_one] at h1
      rw [← h1, ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    rw [he]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  calc
    _ ≤ ∑ s ∈ S, (2 : ℝ) ^ s / (J : ℝ) := by
      apply Finset.sum_le_sum
      intro s hs
      apply div_le_div_of_nonneg_left (by positivity) hJr
      exact_mod_cast hband s hs
    _ = (∑ s ∈ S, (2 : ℝ) ^ s) / (J : ℝ) := by rw [Finset.sum_div]
    _ ≤ (2 : ℝ) ^ (m + 1) / (J : ℝ) :=
      div_le_div_of_nonneg_right (finite_two_pow_prefix_le S m hm) hJr.le
    _ ≤ (2 * (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) / 10)) / (J : ℝ) :=
      div_le_div_of_nonneg_right hpower hJr.le
    _ = _ := by ring

/-- High-band main terms use the geometric minimum and retain the `1/n`. -/
theorem finite_high_band_main_le (S : Finset ℕ) (n J : ℕ) (e : ℝ)
    (hn : 0 < n) (hJ : 0 < J) (he : 0 ≤ e)
    (hhigh : ∀ s ∈ S, 9 * n ≤ 10 * s) (hband : ∀ s ∈ S, J ≤ s) :
    ∑ s ∈ S, min ((2 : ℝ) ^ s / (s : ℝ))
      (e * ((2 : ℝ) ^ n) ^ 2 / ((2 : ℝ) ^ s * (s : ℝ))) ≤
      8 * (2 : ℝ) ^ n * Real.sqrt e / (n : ℝ) := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hell : 0 < (2 : ℝ) ^ n := by positivity
  have hpoint : ∀ s ∈ S,
      min ((2 : ℝ) ^ s / (s : ℝ))
        (e * ((2 : ℝ) ^ n) ^ 2 / ((2 : ℝ) ^ s * (s : ℝ))) ≤
      (2 * (2 : ℝ) ^ n / (n : ℝ)) *
        min ((2 : ℝ) ^ s / (2 : ℝ) ^ n) (e * (2 : ℝ) ^ n / (2 : ℝ) ^ s) := by
    intro s hs
    have hsr : 0 < (s : ℝ) := by exact_mod_cast hJ.trans_le (hband s hs)
    have heq : min ((2 : ℝ) ^ s / (s : ℝ))
        (e * ((2 : ℝ) ^ n) ^ 2 / ((2 : ℝ) ^ s * (s : ℝ))) =
        ((2 : ℝ) ^ n / (s : ℝ)) *
          min ((2 : ℝ) ^ s / (2 : ℝ) ^ n) (e * (2 : ℝ) ^ n / (2 : ℝ) ^ s) := by
      rw [mul_min_of_nonneg _ _ (div_nonneg hell.le hsr.le)]
      congr 1 <;> field_simp
    rw [heq]
    apply mul_le_mul_of_nonneg_right _ (le_min (by positivity) (by positivity))
    apply (div_le_div_iff₀ hsr hnr).mpr
    have hh : 9 * (n : ℝ) ≤ 10 * (s : ℝ) := by exact_mod_cast hhigh s hs
    nlinarith
  calc
    _ ≤ ∑ s ∈ S, (2 * (2 : ℝ) ^ n / (n : ℝ)) *
        min ((2 : ℝ) ^ s / (2 : ℝ) ^ n) (e * (2 : ℝ) ^ n / (2 : ℝ) ^ s) :=
      Finset.sum_le_sum hpoint
    _ = (2 * (2 : ℝ) ^ n / (n : ℝ)) *
        ∑ s ∈ S, min ((2 : ℝ) ^ s / (2 : ℝ) ^ n) (e * (2 : ℝ) ^ n / (2 : ℝ) ^ s) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * (2 : ℝ) ^ n / (n : ℝ)) * (4 * Real.sqrt e) :=
      mul_le_mul_of_nonneg_left (finite_dyadic_min_le_four_sqrt S _ e hell he) (by positivity)
    _ = _ := by ring

/-- One absolute constant absorbs the three independently summed terms. -/
def tubeBandConstant : ℝ := 10 + 1 / (1 - (2 : ℝ) ^ (-(5 / 4 : ℝ)))

theorem tubeBandConstant_pos : 0 < tubeBandConstant := by
  have hr : (2 : ℝ) ^ (-(5 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  unfold tubeBandConstant
  positivity

/-- The local band estimate and the local sector estimate are separate
hypotheses.  The first is used by itself on low bands, while their minimum is
used on high bands.  No final per-cell estimate is assumed. -/
theorem finite_tube_band_summation (S : Finset ℕ) (n J : ℕ) (e C : ℝ)
    (a : ℕ → ℝ) (hJ : 4 ≤ J) (hnJ : J ≤ n) (he : 0 ≤ e) (hC : 0 ≤ C)
    (hsupport : ∀ s ∈ S, J ≤ s ∧ s ≤ n)
    (hBand : ∀ s ∈ S, a s ≤ C * ((2 : ℝ) ^ s / (s : ℝ)))
    (hSector : ∀ s ∈ S, a s ≤ C *
      (e * ((2 : ℝ) ^ n) ^ 2 / ((2 : ℝ) ^ s * (s : ℝ)) +
        ((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ s) ^ (-(5 / 4 : ℝ)))) :
    ∑ s ∈ S, a s ≤ C * tubeBandConstant *
      ((2 : ℝ) ^ n * Real.sqrt e / (n : ℝ) +
        (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) / 8) +
        ((2 : ℝ) ^ n / (J : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) / 10)) := by
  classical
  have hJn : 0 < J := by omega
  have hnn : 0 < n := by omega
  let H := S.filter (fun s => 9 * n ≤ 10 * s)
  let L := S.filter (fun s => 10 * s < 9 * n)
  let A : ℝ := (2 : ℝ) ^ n * Real.sqrt e / (n : ℝ)
  let B : ℝ := (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) / 8)
  let D : ℝ := ((2 : ℝ) ^ n / (J : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) / 10)
  let r : ℝ := (2 : ℝ) ^ (-(5 / 4 : ℝ))
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hHmain := finite_high_band_main_le H n J e hnn hJn he
    (fun s hs => (Finset.mem_filter.mp hs).2)
    (fun s hs => (hsupport s (Finset.mem_filter.mp hs).1).1)
  have hHerr := finite_high_band_error_le H n (fun s hs => (Finset.mem_filter.mp hs).2)
  have hLmain := finite_low_band_le L n J hJn
    (fun s hs => (Finset.mem_filter.mp hs).2)
    (fun s hs => (hsupport s (Finset.mem_filter.mp hs).1).1)
  have hH : (∑ s ∈ H, a s) ≤ C * (8 * A + B / (1 - r)) := by
    have hlocal : ∀ s ∈ H, a s ≤ C *
        min ((2 : ℝ) ^ s / (s : ℝ))
          (e * ((2 : ℝ) ^ n) ^ 2 / ((2 : ℝ) ^ s * (s : ℝ))) +
          C * (((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ s) ^ (-(5 / 4 : ℝ))) := by
      intro s hs
      have hsS := (Finset.mem_filter.mp hs).1
      have herr : 0 ≤ ((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ s) ^ (-(5 / 4 : ℝ)) := by positivity
      by_cases hm : (2 : ℝ) ^ s / (s : ℝ) ≤
          e * ((2 : ℝ) ^ n) ^ 2 / ((2 : ℝ) ^ s * (s : ℝ))
      · rw [min_eq_left hm]
        exact (hBand s hsS).trans (le_add_of_nonneg_right (mul_nonneg hC herr))
      · rw [min_eq_right (le_of_not_ge hm)]
        simpa only [mul_add] using hSector s hsS
    calc
      _ ≤ ∑ s ∈ H, (C * min ((2 : ℝ) ^ s / (s : ℝ))
          (e * ((2 : ℝ) ^ n) ^ 2 / ((2 : ℝ) ^ s * (s : ℝ))) +
          C * (((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ s) ^ (-(5 / 4 : ℝ)))) :=
        Finset.sum_le_sum hlocal
      _ = C * ((∑ s ∈ H, min ((2 : ℝ) ^ s / (s : ℝ))
          (e * ((2 : ℝ) ^ n) ^ 2 / ((2 : ℝ) ^ s * (s : ℝ)))) +
          ∑ s ∈ H, ((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ s) ^ (-(5 / 4 : ℝ))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
      _ ≤ C * (8 * A + B / (1 - r)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply add_le_add
        · convert hHmain using 1; dsimp [A]; ring
        · exact hHerr
  have hL : (∑ s ∈ L, a s) ≤ C * (2 * D) := by
    calc
      _ ≤ ∑ s ∈ L, C * ((2 : ℝ) ^ s / (s : ℝ)) :=
        Finset.sum_le_sum (fun s hs => hBand s (Finset.mem_filter.mp hs).1)
      _ = C * ∑ s ∈ L, (2 : ℝ) ^ s / (s : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ C * (2 * D) := by
        apply mul_le_mul_of_nonneg_left _ hC
        convert hLmain using 1; dsimp [D]; ring
  have hsplit : (∑ s ∈ S, a s) = (∑ s ∈ H, a s) + ∑ s ∈ L, a s := by
    simpa only [H, L, not_le] using
      (Finset.sum_filter_add_sum_filter_not S (fun s => 9 * n ≤ 10 * s) a).symm
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hInv : 0 ≤ 1 / (1 - r) := by positivity
  have hK8 : 8 ≤ tubeBandConstant := by change 8 ≤ 10 + 1 / (1 - r); linarith
  have hK2 : 2 ≤ tubeBandConstant := by change 2 ≤ 10 + 1 / (1 - r); linarith
  have hKI : 1 / (1 - r) ≤ tubeBandConstant := by
    change 1 / (1 - r) ≤ 10 + 1 / (1 - r)
    linarith
  have hcoeff : 8 * A + B / (1 - r) + 2 * D ≤ tubeBandConstant * (A + B + D) := by
    have h1 := mul_le_mul_of_nonneg_right hK8 hA0
    have h2 := mul_le_mul_of_nonneg_right hKI hB0
    have h3 := mul_le_mul_of_nonneg_right hK2 hD0
    calc
      _ = 8 * A + (1 / (1 - r)) * B + 2 * D := by ring
      _ ≤ tubeBandConstant * A + tubeBandConstant * B + tubeBandConstant * D :=
        add_le_add (add_le_add h1 h2) h3
      _ = _ := by ring
  change (∑ s ∈ S, a s) ≤ C * tubeBandConstant * (A + B + D)
  calc
    _ = (∑ s ∈ H, a s) + ∑ s ∈ L, a s := hsplit
    _ ≤ C * (8 * A + B / (1 - r)) + C * (2 * D) := add_le_add hH hL
    _ = C * (8 * A + B / (1 - r) + 2 * D) := by ring
    _ ≤ C * (tubeBandConstant * (A + B + D)) := mul_le_mul_of_nonneg_left hcoeff hC
    _ = _ := by ring

end
end FreshGaussian
end AxleModule37
-- END ORIGINAL MODULE FreshGaussian.TubeBands

-- BEGIN ORIGINAL MODULE FreshGaussian.TubeSummation
section AxleModule38

namespace FreshGaussian

open scoped BigOperators

/-- Grouping a finite cell family by its level converts any nonnegative
summable level weight into a uniform bound. -/
theorem level_weighted_sum_le_tsum {ι : Type*} (F : Finset ι)
    (level : ι → ℕ) (length : ι → ℝ) (L : ℝ)
    (hL : 0 ≤ L) (hlevel : ∀ n, ∑ i ∈ F.filter (fun i => level i = n), length i ≤ L)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hsum : Summable w) :
    (∑ i ∈ F, length i * w (level i)) ≤ L * ∑' n, w n := by
  classical
  have hf : F.filter (fun i => level i ∈ F.image level) = F := by
    apply Finset.filter_eq_self.mpr
    intro i hi
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have hgroup := Finset.sum_fiberwise_eq_sum_filter F (F.image level) level
    (fun i => length i * w (level i))
  rw [hf] at hgroup
  calc
    _ = ∑ n ∈ F.image level, (∑ i ∈ F.filter (fun i => level i = n), length i) * w n := by
      rw [← hgroup]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ ≤ ∑ n ∈ F.image level, L * w n := by
      apply Finset.sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_right (hlevel n) (hw n)
    _ = L * ∑ n ∈ F.image level, w n := by rw [Finset.mul_sum]
    _ ≤ L * ∑' n, w n :=
      mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun n _ => hw n)) hL

/-- Young's inequality in the exact exponents used for the tube cells. -/
theorem sqrt_div_level_young (e : ℝ) (he : 0 ≤ e) (n : ℕ) :
    Real.sqrt e / (n : ℝ) ≤ e ^ 2 / 4 +
      (3 / 4 : ℝ) * (n : ℝ) ^ (-(4 / 3 : ℝ)) := by
  have hconj : (4 : ℝ).HolderConjugate (4 / 3) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hY := Real.young_inequality_of_nonneg (Real.sqrt_nonneg e)
    (show 0 ≤ 1 / (n : ℝ) by positivity) hconj
  have hfour : (Real.sqrt e) ^ (4 : ℝ) = e ^ 2 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    nlinarith [Real.sq_sqrt he]
  have hfrac : (1 / (n : ℝ)) ^ (4 / 3 : ℝ) =
      (n : ℝ) ^ (-(4 / 3 : ℝ)) := by
    rw [one_div, Real.rpow_neg_eq_inv_rpow]
  rw [hfour, hfrac] at hY
  convert hY using 1 <;> ring

noncomputable def tubeLevelSeries : ℝ :=
  ∑' n : ℕ, (n : ℝ) ^ (-(4 / 3 : ℝ))

theorem tubeLevelSeries_nonneg : 0 ≤ tubeLevelSeries := by
  exact tsum_nonneg (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem tube_level_weight_summable :
    Summable (fun n : ℕ => (n : ℝ) ^ (-(4 / 3 : ℝ))) := by
  exact Real.summable_nat_rpow.mpr (by norm_num)

/-- The main-term sum over every active cell is linear in the curve duration,
from its finite energy and the total active length at each level. -/
theorem finite_cell_sqrt_sum_le {ι : Type*} (F : Finset ι)
    (level : ι → ℕ) (length e : ι → ℝ) (N A B : ℝ)
    (hN : 0 ≤ N) (hB : 0 ≤ B)
    (hlength : ∀ i ∈ F, 0 ≤ length i) (he : ∀ i ∈ F, 0 ≤ e i)
    (henergy : (∑ i ∈ F, length i * e i ^ 2) ≤ A * N)
    (hlevel : ∀ n, ∑ i ∈ F.filter (fun i => level i = n), length i ≤ B * N) :
    (∑ i ∈ F, length i * (Real.sqrt (e i) / (level i : ℝ))) ≤
      (A / 4 + (3 / 4) * B * tubeLevelSeries) * N := by
  have hweight := level_weighted_sum_le_tsum F level length (B * N)
    (mul_nonneg hB hN) hlevel
    (fun n : ℕ => (n : ℝ) ^ (-(4 / 3 : ℝ)))
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _) tube_level_weight_summable
  have hpoint : (∑ i ∈ F, length i * (Real.sqrt (e i) / (level i : ℝ))) ≤
      (∑ i ∈ F, length i * e i ^ 2) / 4 +
        (3 / 4) * ∑ i ∈ F, length i * (level i : ℝ) ^ (-(4 / 3 : ℝ)) := by
    calc
      _ ≤ ∑ i ∈ F, length i * (e i ^ 2 / 4 +
          (3 / 4) * (level i : ℝ) ^ (-(4 / 3 : ℝ))) := by
        exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
          (sqrt_div_level_young (e i) (he i hi) (level i)) (hlength i hi))
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
        apply congrArg₂ (· + ·)
        · apply Finset.sum_congr rfl
          intro i _
          ring
        · apply Finset.sum_congr rfl
          intro i _
          ring
  dsimp only [tubeLevelSeries] at *
  nlinarith

noncomputable def tubeDecaySeries (a : ℝ) : ℝ :=
  ∑' n : ℕ, (2 : ℝ) ^ (-(n : ℝ) / a)

theorem tube_decay_weight_summable (a : ℝ) (ha : 0 < a) :
    Summable (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ) / a)) := by
  have hr : (2 : ℝ) ^ (-1 / a) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) ha)
  have hgeo := summable_geometric_of_lt_one
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-1 / a)) hr
  have heq : (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ) / a)) =
      fun n : ℕ => ((2 : ℝ) ^ (-1 / a)) ^ n := by
    funext n
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [heq]
  exact hgeo

theorem tubeDecaySeries_nonneg (a : ℝ) : 0 ≤ tubeDecaySeries a :=
  tsum_nonneg (fun _ => Real.rpow_nonneg (by norm_num) _)

noncomputable def tubeAggregationConstant (A B : ℝ) : ℝ :=
  A / 4 + (3 / 4) * B * tubeLevelSeries +
    B * tubeDecaySeries 8 + B * tubeDecaySeries 10

/-- Summing the local incidence estimates is uniform in the active family,
its levels, and its duration. The constants depend only on its two budgets. -/
theorem finite_cell_local_sum_le {ι : Type*} (F : Finset ι)
    (level : ι → ℕ) (length e count : ι → ℝ) (N A B C : ℝ) (J : ℕ)
    (hN : 0 ≤ N) (hB : 0 ≤ B) (hC : 0 ≤ C) (hJ : 1 ≤ J)
    (hlength : ∀ i ∈ F, 0 ≤ length i) (he : ∀ i ∈ F, 0 ≤ e i)
    (henergy : (∑ i ∈ F, length i * e i ^ 2) ≤ A * N)
    (hlevel : ∀ n, ∑ i ∈ F.filter (fun i => level i = n), length i ≤ B * N)
    (hlocal : ∀ i ∈ F, count i ≤ C *
      (length i * (Real.sqrt (e i) / (level i : ℝ)) +
        length i * (2 : ℝ) ^ (-(level i : ℝ) / 8) +
        (length i / (J : ℝ)) * (2 : ℝ) ^ (-(level i : ℝ) / 10))) :
    (∑ i ∈ F, count i) ≤ C * tubeAggregationConstant A B * N := by
  have hmain := finite_cell_sqrt_sum_le F level length e N A B hN hB
    hlength he henergy hlevel
  have hdecay8 := level_weighted_sum_le_tsum F level length (B * N)
    (mul_nonneg hB hN) hlevel (fun n => (2 : ℝ) ^ (-(n : ℝ) / 8))
    (fun _ => Real.rpow_nonneg (by norm_num) _) (tube_decay_weight_summable 8 (by norm_num))
  have hdecay10 := level_weighted_sum_le_tsum F level length (B * N)
    (mul_nonneg hB hN) hlevel (fun n => (2 : ℝ) ^ (-(n : ℝ) / 10))
    (fun _ => Real.rpow_nonneg (by norm_num) _) (tube_decay_weight_summable 10 (by norm_num))
  have hJr : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hsum : (∑ i ∈ F, count i) ≤ C *
      ((∑ i ∈ F, length i * (Real.sqrt (e i) / (level i : ℝ))) +
        (∑ i ∈ F, length i * (2 : ℝ) ^ (-(level i : ℝ) / 8)) +
        ∑ i ∈ F, length i * (2 : ℝ) ^ (-(level i : ℝ) / 10)) := by
    calc
      _ ≤ ∑ i ∈ F, C *
          (length i * (Real.sqrt (e i) / (level i : ℝ)) +
            length i * (2 : ℝ) ^ (-(level i : ℝ) / 8) +
            (length i / (J : ℝ)) * (2 : ℝ) ^ (-(level i : ℝ) / 10)) :=
        Finset.sum_le_sum hlocal
      _ ≤ ∑ i ∈ F, C *
          (length i * (Real.sqrt (e i) / (level i : ℝ)) +
            length i * (2 : ℝ) ^ (-(level i : ℝ) / 8) +
            length i * (2 : ℝ) ^ (-(level i : ℝ) / 10)) := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ hC
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (div_le_self (hlength i hi) hJr) (Real.rpow_nonneg (by norm_num) _))
      _ = _ := by simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  apply hsum.trans
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hmain hdecay8) hdecay10) hC)
  apply le_of_eq
  unfold tubeAggregationConstant tubeDecaySeries
  ring

end FreshGaussian
end AxleModule38
-- END ORIGINAL MODULE FreshGaussian.TubeSummation

-- BEGIN ORIGINAL MODULE FreshGaussian.TubeEnergy
section AxleModule39

namespace FreshGaussian

open scoped BigOperators

/-- A uniform active-length bound at each dyadic level also controls the
total number of cells, by the convergent geometric series. -/
theorem finite_dyadic_cell_card_le {ι : Type*} (F : Finset ι)
    (level : ι → ℕ) (length : ι → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hlength : ∀ i ∈ F, length i = (2 : ℝ) ^ level i)
    (hlevel : ∀ n, ∑ i ∈ F.filter (fun i => level i = n), length i ≤ L) :
    (F.card : ℝ) ≤ 2 * L := by
  have hgeo : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h := level_weighted_sum_le_tsum F level length L hL hlevel
    (fun n => (1 / 2 : ℝ) ^ n) (fun _ => by positivity) hgeo
  have hsum : (∑ i ∈ F, length i * (1 / 2 : ℝ) ^ level i) = (F.card : ℝ) := by
    calc
      _ = ∑ _i ∈ F, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hlength i hi, ← mul_pow]
        norm_num
      _ = _ := by simp
  rw [hsum, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
  norm_num at h
  linarith

/-- Adding a tube width to the chord flatness costs a uniform linear energy
budget. Only `W²≤length` is needed; the prime cutoff supplies this. -/
theorem finite_tube_flatness_energy_le {ι : Type*} (F : Finset ι)
    (level : ι → ℕ) (length beta : ι → ℝ) (W N A B : ℝ)
    (hN : 0 ≤ N) (hB : 0 ≤ B)
    (hlength : ∀ i ∈ F, length i = (2 : ℝ) ^ level i)
    (hwidth : ∀ i ∈ F, W ^ 2 ≤ length i)
    (hbeta : (∑ i ∈ F, length i * beta i ^ 2) ≤ A * N)
    (hlevel : ∀ n, ∑ i ∈ F.filter (fun i => level i = n), length i ≤ B * N) :
    (∑ i ∈ F, length i * (beta i + W / length i) ^ 2) ≤ (2 * A + 4 * B) * N := by
  have hcard := finite_dyadic_cell_card_le F level length (B * N)
    (mul_nonneg hB hN) hlength hlevel
  have hpoint : (∑ i ∈ F, length i * (beta i + W / length i) ^ 2) ≤
      2 * (∑ i ∈ F, length i * beta i ^ 2) + 2 * (F.card : ℝ) := by
    calc
      _ ≤ ∑ i ∈ F, (2 * (length i * beta i ^ 2) + 2) := by
        apply Finset.sum_le_sum
        intro i hi
        have hl : 0 < length i := by rw [hlength i hi]; positivity
        have hpoly : (beta i + W / length i) ^ 2 ≤
            2 * beta i ^ 2 + 2 * (W / length i) ^ 2 := by
          nlinarith [sq_nonneg (beta i - W / length i)]
        have hmul := mul_le_mul_of_nonneg_left hpoly hl.le
        have hsmall : length i * (W / length i) ^ 2 ≤ 1 := by
          have heq : length i * (W / length i) ^ 2 = W ^ 2 / length i := by
            field_simp
          rw [heq]
          exact (div_le_one hl).mpr (hwidth i hi)
        nlinarith
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]; simp [mul_comm]
  nlinarith

end FreshGaussian
end AxleModule39
-- END ORIGINAL MODULE FreshGaussian.TubeEnergy

-- BEGIN ORIGINAL MODULE FreshGaussian.SquareDirections
section AxleModule40

/-!
# Two rectangular directions for a quadratic near-line condition

A unit square root rotates the condition on `p² w` into a bound on the product
of the two Cartesian coordinates of `β p`.  On a dyadic annulus one coordinate
is large, so the other lies in a thin strip.  No arguments or trigonometric arcs
are used.
-/

namespace FreshGaussian

noncomputable section

/-- Every unit complex number has a unit complex square root. -/
theorem exists_unit_square_root (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ β : ℂ, ‖β‖ = 1 ∧ β ^ 2 = u := by
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq u (by norm_num : 0 < (2 : ℕ))
  refine ⟨β, ?_, hβ⟩
  have h := congrArg norm hβ
  rw [norm_pow, hu] at h
  nlinarith [norm_nonneg β]

/-- The square root chooses the two perpendicular directions associated to
multiplication by a nonzero displacement `w` and a unit line normal `a`. -/
theorem exists_square_direction (a w : ℂ) (ha : ‖a‖ = 1) (hw : w ≠ 0) :
    ∃ β : ℂ, ‖β‖ = 1 ∧ β ^ 2 = a * w / (‖w‖ : ℂ) := by
  apply exists_unit_square_root
  rw [norm_div, norm_mul, ha, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg w), div_self (norm_ne_zero_iff.mpr hw)]

/-- The quadratic imaginary part becomes twice the coordinate product. -/
theorem square_direction_imaginary (a w β p : ℂ) (hw : w ≠ 0)
    (hβ : β ^ 2 = a * w / (‖w‖ : ℂ)) :
    (a * p ^ 2 * w).im = 2 * ‖w‖ * ((β * p).re * (β * p).im) := by
  have hwn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
  have he : (β * p) ^ 2 * (‖w‖ : ℂ) = a * p ^ 2 * w := by
    rw [mul_pow, hβ]
    field_simp
  rw [← he]
  simp only [pow_two, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero]
  ring

/-- The actual near-line condition bounds the Cartesian coordinate product. -/
theorem square_direction_product_bound (a w β p : ℂ) (B : ℝ) (hw : w ≠ 0)
    (hβ : β ^ 2 = a * w / (‖w‖ : ℂ))
    (hline : |(a * p ^ 2 * w).im| ≤ B) :
    |(β * p).re| * |(β * p).im| ≤ B / (2 * ‖w‖) := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [square_direction_imaginary a w β p hw hβ, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hn.le, abs_mul] at hline
  apply (le_div_iff₀ (by positivity : 0 < 2 * ‖w‖)).mpr
  nlinarith

/-- Elementary annular product estimate.  The weaker factor `1` in the strip
width avoids square-root constants and suffices for the counting argument. -/
theorem coordinate_product_two_strips (x y T D : ℝ) (hT : 0 < T)
    (hnorm : T ≤ x ^ 2 + y ^ 2) (hprod : |x| * |y| ≤ D / 2) :
    |x| ≤ D / Real.sqrt T ∨ |y| ≤ D / Real.sqrt T := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
  have hx : 0 ≤ |x| := abs_nonneg x
  have hy : 0 ≤ |y| := abs_nonneg y
  have hbig : Real.sqrt T / 2 ≤ |x| ∨ Real.sqrt T / 2 ≤ |y| := by
    by_contra hh
    push Not at hh
    have hxs : x ^ 2 < T / 4 := by nlinarith [sq_abs x]
    have hys : y ^ 2 < T / 4 := by nlinarith [sq_abs y]
    linarith
  rcases hbig with hbig | hbig
  · right
    apply (le_div_iff₀ hs).mpr
    have hm := mul_le_mul_of_nonneg_right hbig hy
    nlinarith
  · left
    apply (le_div_iff₀ hs).mpr
    have hm := mul_le_mul_of_nonneg_right hbig hx
    nlinarith

/-- A point satisfying a quadratic near-line condition on a dyadic annulus
lies in one of two perpendicular thin strips after one fixed unit rotation. -/
theorem square_direction_two_strips (a w β p : ℂ) (T B : ℝ)
    (hw : w ≠ 0) (hβunit : ‖β‖ = 1)
    (hβ : β ^ 2 = a * w / (‖w‖ : ℂ)) (hT : 0 < T)
    (hlo : T ≤ ‖p‖ ^ 2) (hline : |(a * p ^ 2 * w).im| ≤ B) :
    |(β * p).re| ≤ B / (‖w‖ * Real.sqrt T) ∨
      |(β * p).im| ≤ B / (‖w‖ * Real.sqrt T) := by
  have hnorm : ‖β * p‖ = ‖p‖ := by rw [norm_mul, hβunit, one_mul]
  have hxy : T ≤ (β * p).re ^ 2 + (β * p).im ^ 2 := by
    rw [← hnorm, Complex.sq_norm, Complex.normSq_apply] at hlo
    nlinarith
  have hprod := square_direction_product_bound a w β p B hw hβ hline
  have hprod' : |(β * p).re| * |(β * p).im| ≤ (B / ‖w‖) / 2 := by
    simpa only [div_mul_eq_div_div, div_right_comm] using hprod
  have h := coordinate_product_two_strips (β * p).re (β * p).im T (B / ‖w‖)
    hT hxy hprod'
  simpa only [div_div] using h

/-- Closed rotated rectangles for the two thin-strip alternatives. -/
def squareDirectionRectangle (β : ℂ) (R S : ℝ) : Set ℂ :=
  {p | |(β * p).re| ≤ R ∧ |(β * p).im| ≤ S}

/-- The full annular conclusion: one coordinate is thin and the other stays
inside the outer disk's bounding square. -/
theorem square_direction_two_rectangles (a w β p : ℂ) (T B : ℝ)
    (hw : w ≠ 0) (hβunit : ‖β‖ = 1)
    (hβ : β ^ 2 = a * w / (‖w‖ : ℂ)) (hT : 0 < T)
    (hlo : T ≤ ‖p‖ ^ 2) (hhi : ‖p‖ ^ 2 < 2 * T)
    (hline : |(a * p ^ 2 * w).im| ≤ B) :
    p ∈ squareDirectionRectangle β (B / (‖w‖ * Real.sqrt T)) (Real.sqrt (2 * T)) ∪
      squareDirectionRectangle β (Real.sqrt (2 * T)) (B / (‖w‖ * Real.sqrt T)) := by
  have hnorm : ‖β * p‖ = ‖p‖ := by rw [norm_mul, hβunit, one_mul]
  have hout : ‖β * p‖ ≤ Real.sqrt (2 * T) := by
    rw [hnorm]
    have hs : Real.sqrt (2 * T) ^ 2 = 2 * T := Real.sq_sqrt (by positivity)
    have hs0 := Real.sqrt_nonneg (2 * T)
    nlinarith [norm_nonneg p]
  have hre := (Complex.abs_re_le_norm (β * p)).trans hout
  have him := (Complex.abs_im_le_norm (β * p)).trans hout
  rcases square_direction_two_strips a w β p T B hw hβunit hβ hT hlo hline with h | h
  · exact Or.inl ⟨h, him⟩
  · exact Or.inr ⟨hre, h⟩

/-- One fixed rotation works simultaneously for every point of every positive
dyadic annulus associated to the same line normal and displacement. -/
theorem exists_square_direction_two_rectangles (a w : ℂ) (ha : ‖a‖ = 1) (hw : w ≠ 0) :
    ∃ β : ℂ, ‖β‖ = 1 ∧ β ^ 2 = a * w / (‖w‖ : ℂ) ∧
      ∀ (p : ℂ) (T B : ℝ), 0 < T → T ≤ ‖p‖ ^ 2 → ‖p‖ ^ 2 < 2 * T →
        |(a * p ^ 2 * w).im| ≤ B →
        p ∈ squareDirectionRectangle β (B / (‖w‖ * Real.sqrt T)) (Real.sqrt (2 * T)) ∪
          squareDirectionRectangle β (Real.sqrt (2 * T)) (B / (‖w‖ * Real.sqrt T)) := by
  obtain ⟨β, hβunit, hβ⟩ := exists_square_direction a w ha hw
  exact ⟨β, hβunit, hβ, fun p T B hT hlo hhi hline =>
    square_direction_two_rectangles a w β p T B hw hβunit hβ hT hlo hhi hline⟩

end
end FreshGaussian
end AxleModule40
-- END ORIGINAL MODULE FreshGaussian.SquareDirections

-- BEGIN ORIGINAL MODULE FreshGaussian.TubeQuotientShells
section AxleModule41

/-!
# Finite Gaussian quotient shells

The tube argument only needs finite populations. Integer coordinate boxes give
the quadratic count, and the exact `8m` square shells give the linear sum of
reciprocal Euclidean norms.
-/

open scoped BigOperators

namespace FreshGaussian

/-- The closed integer coordinate square of radius `m`. -/
def gaussianIntegerBox (m : ℕ) : Finset GaussianInt :=
  (Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ)).map latticeGaussian

@[simp] theorem mem_gaussianIntegerBox (z : GaussianInt) (m : ℕ) :
    z ∈ gaussianIntegerBox m ↔ z.re.natAbs ≤ m ∧ z.im.natAbs ≤ m := by
  constructor
  · intro hz
    obtain ⟨⟨x, y⟩, hxy, heq⟩ := Finset.mem_map.mp hz
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    have hx' := Finset.mem_Icc.mp hx
    have hy' := Finset.mem_Icc.mp hy
    cases heq
    change x.natAbs ≤ m ∧ y.natAbs ≤ m
    constructor <;> omega
  · rintro ⟨hx, hy⟩
    apply Finset.mem_map.mpr
    refine ⟨(z.re, z.im), Finset.mem_product.mpr ?_, rfl⟩
    constructor <;> apply Finset.mem_Icc.mpr <;> constructor <;> omega

@[simp] theorem card_gaussianIntegerBox (m : ℕ) :
    (gaussianIntegerBox m).card = (2 * m + 1) ^ 2 := by
  have hlen : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
  simp only [gaussianIntegerBox, Finset.card_map, Finset.card_product, Int.card_Icc, hlen, pow_two]

/-- The square shell at positive integer radius `m`. -/
def gaussianMaxShell (m : ℕ) : Finset GaussianInt :=
  gaussianIntegerBox m \ gaussianIntegerBox (m - 1)

theorem mem_gaussianMaxShell_iff {z : GaussianInt} {m : ℕ} (hm : 0 < m) :
    z ∈ gaussianMaxShell m ↔ max z.re.natAbs z.im.natAbs = m := by
  simp only [gaussianMaxShell, Finset.mem_sdiff, mem_gaussianIntegerBox]
  omega

/-- The full signed square shell has exactly `8m` lattice points. -/
theorem card_gaussianMaxShell {m : ℕ} (hm : 0 < m) :
    (gaussianMaxShell m).card = 8 * m := by
  have hsub : gaussianIntegerBox (m - 1) ⊆ gaussianIntegerBox m := by
    intro z hz
    have h := (mem_gaussianIntegerBox z (m - 1)).mp hz
    exact (mem_gaussianIntegerBox z m).mpr ⟨by omega, by omega⟩
  rw [gaussianMaxShell, Finset.card_sdiff_of_subset hsub, card_gaussianIntegerBox,
    card_gaussianIntegerBox]
  have hid : (2 * m + 1) ^ 2 = (2 * (m - 1) + 1) ^ 2 + 8 * m := by
    have : m - 1 + 1 = m := by omega
    nlinarith
  omega

/-- Absolute integer coordinates retain their usual real values. -/
theorem natAbs_cast_real (a : ℤ) : (a.natAbs : ℝ) = |(a : ℝ)| := by
  simpa only [Int.cast_natCast, Int.cast_abs] using
    congrArg (fun x : ℤ => (x : ℝ)) (Int.natCast_natAbs a)

/-- A shell point has Euclidean modulus at least its shell radius. -/
theorem shell_le_complex_norm {z : GaussianInt} {m : ℕ} (hm : 0 < m)
    (hz : z ∈ gaussianMaxShell m) : (m : ℝ) ≤ ‖(z : ℂ)‖ := by
  have hmax := (mem_gaussianMaxShell_iff hm).mp hz
  have hre : (z.re.natAbs : ℝ) ≤ ‖(z : ℂ)‖ := by
    rw [natAbs_cast_real]
    simpa only [GaussianInt.intCast_re] using Complex.abs_re_le_norm (z : ℂ)
  have him : (z.im.natAbs : ℝ) ≤ ‖(z : ℂ)‖ := by
    rw [natAbs_cast_real]
    simpa only [GaussianInt.intCast_im] using Complex.abs_im_le_norm (z : ℂ)
  have hcast : max (z.re.natAbs : ℝ) (z.im.natAbs : ℝ) = (m : ℝ) := by exact_mod_cast hmax
  exact hcast.symm.le.trans (max_le hre him)

/-- Each full signed shell costs at most eight in the reciprocal modulus sum. -/
theorem sum_gaussianMaxShell_inv_norm_le {m : ℕ} (hm : 0 < m) :
    (∑ z ∈ gaussianMaxShell m, 1 / ‖(z : ℂ)‖) ≤ 8 := by
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  calc
    (∑ z ∈ gaussianMaxShell m, 1 / ‖(z : ℂ)‖)
      ≤ ∑ _z ∈ gaussianMaxShell m, 1 / (m : ℝ) := by
        apply Finset.sum_le_sum
        intro z hz
        exact one_div_le_one_div_of_le hmr (shell_le_complex_norm hm hz)
    _ = (8 * m : ℕ) * (1 / (m : ℝ)) := by
      rw [Finset.sum_const, card_gaussianMaxShell hm, nsmul_eq_mul]
    _ = 8 := by push_cast; field_simp

/-- All nonzero Gaussian sites in the first `M` signed square shells. -/
def gaussianInitialShells (M : ℕ) : Finset GaussianInt :=
  (Finset.Icc 1 M).biUnion gaussianMaxShell

theorem sum_gaussianInitialShells_inv_norm_le (M : ℕ) :
    (∑ z ∈ gaussianInitialShells M, 1 / ‖(z : ℂ)‖) ≤ 8 * (M : ℝ) := by
  have hd : (Finset.Icc 1 M : Set ℕ).PairwiseDisjoint gaussianMaxShell := by
    intro n hn m hm hnm
    apply Finset.disjoint_left.mpr
    intro z hz hw
    have hn0 : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hm0 : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
    have hz' := (mem_gaussianMaxShell_iff hn0).mp hz
    have hw' := (mem_gaussianMaxShell_iff hm0).mp hw
    omega
  rw [gaussianInitialShells, Finset.sum_biUnion hd]
  calc
    (∑ m ∈ Finset.Icc 1 M, ∑ z ∈ gaussianMaxShell m, 1 / ‖(z : ℂ)‖)
      ≤ ∑ _m ∈ Finset.Icc 1 M, (8 : ℝ) := by
        apply Finset.sum_le_sum
        intro m hm
        exact sum_gaussianMaxShell_inv_norm_le (by have := (Finset.mem_Icc.mp hm).1; omega)
    _ = 8 * (M : ℝ) := by simp [Nat.card_Icc]; ring

/-- The quadratic finite quotient population bound. -/
theorem card_finite_gaussian_norm_le (U : Finset GaussianInt) (K : ℝ) (hK : 1 ≤ K)
    (hU : ∀ w ∈ U, w ≠ 0 ∧ ‖(w : ℂ)‖ ≤ K) :
    (U.card : ℝ) ≤ 9 * K ^ 2 := by
  apply card_finite_gaussian_q_le_real U (K ^ 2) (by nlinarith)
  intro w hw
  rw [q_cast, Complex.normSq_eq_norm_sq]
  have h := (hU w hw).2
  nlinarith [norm_nonneg (w : ℂ)]

/-- The linear finite reciprocal quotient population bound. -/
theorem sum_finite_gaussian_inv_norm_le (U : Finset GaussianInt) (K : ℝ) (hK : 1 ≤ K)
    (hU : ∀ w ∈ U, w ≠ 0 ∧ ‖(w : ℂ)‖ ≤ K) :
    (∑ w ∈ U, 1 / ‖(w : ℂ)‖) ≤ 8 * K := by
  have hK0 : 0 ≤ K := by linarith
  have hsub : U ⊆ gaussianInitialShells ⌊K⌋₊ := by
    intro w hw
    obtain ⟨hw0, hnorm⟩ := hU w hw
    have hre : (w.re.natAbs : ℝ) ≤ K := by
      rw [natAbs_cast_real]
      exact (show |(w.re : ℝ)| ≤ ‖(w : ℂ)‖ from
        by simpa only [GaussianInt.intCast_re] using Complex.abs_re_le_norm (w : ℂ)).trans hnorm
    have him : (w.im.natAbs : ℝ) ≤ K := by
      rw [natAbs_cast_real]
      exact (show |(w.im : ℝ)| ≤ ‖(w : ℂ)‖ from
        by simpa only [GaussianInt.intCast_im] using Complex.abs_im_le_norm (w : ℂ)).trans hnorm
    have hr := (Nat.le_floor_iff hK0).mpr hre
    have hi := (Nat.le_floor_iff hK0).mpr him
    have hmax0 : 0 < max w.re.natAbs w.im.natAbs := by
      by_contra hn
      have hx : w.re = 0 := Int.natAbs_eq_zero.mp (by omega)
      have hy : w.im = 0 := Int.natAbs_eq_zero.mp (by omega)
      exact hw0 (Zsqrtd.ext hx hy)
    apply Finset.mem_biUnion.mpr
    exact ⟨max w.re.natAbs w.im.natAbs, Finset.mem_Icc.mpr ⟨by omega, max_le hr hi⟩,
      (mem_gaussianMaxShell_iff hmax0).mpr rfl⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    ((sum_gaussianInitialShells_inv_norm_le ⌊K⌋₊).trans
      (by nlinarith [Nat.floor_le hK0]))

end FreshGaussian
end AxleModule41
-- END ORIGINAL MODULE FreshGaussian.TubeQuotientShells

-- BEGIN ORIGINAL MODULE FreshGaussian.TubeLocalPrimes
section AxleModule42

/-! Actual prime counting for the quadratic transverse condition of one tube gap. -/
namespace FreshGaussian
noncomputable section

/-- The unconditional sieve bound for a fixed nonzero Gaussian quotient and a
fixed unit line rotation. No angular-counting hypothesis occurs here. -/
theorem gaussian_primes_quadratic_line_upper_bound
    (S : Finset GaussianInt) (eta w : ℂ) (T B : ℝ)
    (heta : ‖eta‖ = 1) (hw : w ≠ 0) (hT : 65536 ≤ T) (hB : 0 ≤ B)
    (hprime : ∀ p ∈ S, Prime p)
    (hband : ∀ p ∈ S, T ≤ (q p : ℝ) ∧ (q p : ℝ) ≤ 2 * T)
    (hline : ∀ p ∈ S, |(eta * (p : ℂ) ^ 2 * w).im| ≤ B) :
    (S.card : ℝ) ≤ 8192 * (B / (‖w‖ * Real.log T) + T ^ (3 / 4 : ℝ)) := by
  classical
  have hT0 : 0 < T := by linarith
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT0
  have hlog : 0 < Real.log T := by linarith [one_le_log_of_gaussian_sieve_threshold hT]
  obtain ⟨beta, hbunit, hb⟩ := exists_square_direction eta w heta hw
  let h0 := B / (‖w‖ * Real.sqrt T)
  let R := Real.sqrt (2 * T)
  let h := min h0 R
  let Sx := S.filter (fun p : GaussianInt => |(beta * (p : ℂ)).re| ≤ h)
  let Sy := S.filter (fun p : GaussianInt => |(beta * (p : ℂ)).im| ≤ h)
  have hh : 0 ≤ h := le_min (div_nonneg hB (by positivity)) (Real.sqrt_nonneg _)
  have hhR : h ≤ Real.sqrt (2 * T) := min_le_right _ _
  have hp_norm (p : GaussianInt) (hp : p ∈ S) : ‖beta * (p : ℂ)‖ ≤ R := by
    rw [norm_mul, hbunit, one_mul]
    exact complex_norm_le_sqrt_of_q_le (by positivity) (hband p hp).2
  have hcover : S ⊆ Sx ∪ Sy := by
    intro p hp
    have hsq : ‖(p : ℂ)‖ ^ 2 = (q p : ℝ) := by
      rw [q_cast, Complex.normSq_eq_norm_sq]
    have hsplit := square_direction_two_strips eta w beta (p : ℂ) T B hw hbunit hb
      hT0 (by rw [hsq]; exact (hband p hp).1) (hline p hp)
    rcases hsplit with hx | hy
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨hp, le_min hx
        ((Complex.abs_re_le_norm _).trans (hp_norm p hp))⟩
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨hp, le_min hy
        ((Complex.abs_im_le_norm _).trans (hp_norm p hp))⟩
  have hI : ‖Complex.I * beta‖ = 1 := by simp only [norm_mul, Complex.norm_I, hbunit, one_mul]
  have hbound (P : Finset GaussianInt) (e : ℂ ≃ₗᵢ[ℝ] ℂ)
      (hP : P ⊆ S) (hstrip : ∀ p ∈ P, |(e (p : ℂ)).im| ≤ h) :
      (P.card : ℝ) ≤ 4096 * (B / (‖w‖ * Real.log T) + T ^ (3 / 4 : ℝ)) := by
    have hc := gaussian_primes_strip_upper_bound P e T h hT hh hhR
      (fun p hp => hprime p (hP hp)) (fun p hp => hband p (hP hp)) hstrip
    have hmain : h * Real.sqrt T / Real.log T ≤ B / (‖w‖ * Real.log T) := by
      calc
        h * Real.sqrt T / Real.log T ≤ h0 * Real.sqrt T / Real.log T :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le) hlog.le
        _ = B / (‖w‖ * Real.log T) := by
          dsimp [h0]
          field_simp
    exact hc.trans (by linarith)
  have hxcount := hbound Sx (complexUnitIsometry (Complex.I * beta) hI)
    (Finset.filter_subset _ _) (by
      intro p hp
      have hx := (Finset.mem_filter.mp hp).2
      simpa only [complexUnitIsometry_apply, mul_assoc, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] using hx)
  have hycount := hbound Sy (complexUnitIsometry beta hbunit)
    (Finset.filter_subset _ _) (by
      intro p hp
      simpa only [complexUnitIsometry_apply] using (Finset.mem_filter.mp hp).2)
  have hcard : (S.card : ℝ) ≤ (Sx.card : ℝ) + Sy.card := by
    exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  linarith

/-- Finite union over the actual nonzero Gaussian quotients. The two shell sums
are left explicit, so no uniform quotient estimate is silently assumed. -/
theorem gaussian_primes_quadratic_family_upper_bound
    (S : Finset GaussianInt) (eta : ℂ) (v : GaussianInt → GaussianInt) (T B : ℝ)
    (heta : ‖eta‖ = 1) (hT : 65536 ≤ T) (hB : 0 ≤ B)
    (hprime : ∀ p ∈ S, Prime p)
    (hband : ∀ p ∈ S, T ≤ (q p : ℝ) ∧ (q p : ℝ) ≤ 2 * T)
    (hnonzero : ∀ p ∈ S, v p ≠ 0)
    (hline : ∀ p ∈ S, |(eta * (p : ℂ) ^ 2 * (v p : ℂ)).im| ≤ B) :
    (S.card : ℝ) ≤ 8192 * ((B / Real.log T) *
      (∑ w ∈ S.image v, (1 / ‖(w : ℂ)‖)) +
        ((S.image v).card : ℝ) * T ^ (3 / 4 : ℝ)) := by
  classical
  have hfiber (w : GaussianInt) (hw : w ∈ S.image v) :
      (((S.filter (fun p => v p = w)).card : ℕ) : ℝ) ≤
        8192 * (B / (‖(w : ℂ)‖ * Real.log T) + T ^ (3 / 4 : ℝ)) := by
    obtain ⟨p, hp, hpw⟩ := Finset.mem_image.mp hw
    have hw0 : w ≠ 0 := by rw [← hpw]; exact hnonzero p hp
    have hwc : (w : ℂ) ≠ 0 := fun h => hw0 (GaussianInt.toComplex_eq_zero.mp h)
    apply gaussian_primes_quadratic_line_upper_bound
      (S.filter (fun p => v p = w)) eta w T B heta hwc hT hB
    · intro p hp
      exact hprime p (Finset.mem_filter.mp hp).1
    · intro p hp
      exact hband p (Finset.mem_filter.mp hp).1
    · intro p hp
      obtain ⟨hpS, hpw⟩ := Finset.mem_filter.mp hp
      simpa only [hpw] using hline p hpS
  have hcard : (S.card : ℝ) =
      ∑ w ∈ S.image v, (((S.filter (fun p => v p = w)).card : ℕ) : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image v S
  rw [hcard]
  calc
    _ ≤ ∑ w ∈ S.image v,
        8192 * (B / (‖(w : ℂ)‖ * Real.log T) + T ^ (3 / 4 : ℝ)) :=
      Finset.sum_le_sum hfiber
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro w _
        ring
      · simp only [Finset.sum_const, nsmul_eq_mul]

/-- The finite, actual Gaussian prime support of one cell, forgetting the ambient subtype. -/
def cellPrimeSupportValues {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (c : TubeCell) : Finset GaussianInt :=
  (cellPrimeSupport A c).image Subtype.val

/-- Every contributing prime supplies an actual nonzero, bounded Gaussian quotient
with the transverse restriction proved from the curve's integer maximum. -/
theorem cell_prime_quotient {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (c : TubeCell) {p : GaussianInt}
    (hp : p ∈ cellPrimeSupportValues A c) {T : ℝ} (hT : 0 < T)
    (hq : T ≤ (q p : ℝ)) (hW : 4 * W ≤ q p) (eta : ℂ)
    (heta : ‖eta‖ = 1)
    (hline : (eta * (f c.right - f c.left)).im = 0) :
    ∃ w : GaussianInt, w ≠ 0 ∧ ‖(w : ℂ)‖ ≤ c.length / T ∧
      |(eta * (p : ℂ) ^ 2 * (w : ℂ)).im| ≤
        2 * (gridMaxDeviation f.integerSamples c.level c.label c.index + W) := by
  classical
  obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hp0).2
  have hcell : (A ⟨p0, i⟩).cell = c := (Finset.mem_filter.mp hi).2
  let oo := o p0
  let z := (oo.point (gapLeft i)).val
  let z' := (oo.point (gapRight i)).val
  have hne : z ≠ z' := by
    intro heq
    have hx := oo.point.injective (Subtype.ext heq)
    have hv := congrArg Fin.val hx
    simp [gapLeft, gapRight] at hv
  obtain ⟨w, hw0, hw⟩ := exists_square_lattice_difference
    (oo.lattice (gapLeft i)) (oo.lattice (gapRight i)) hne
  have hpos := oo.gap_pos i
  have htime : oo.time (gapLeft i) ≤ oo.time (gapRight i) := by
    dsimp [OrderedTubeWitnesses.gapLength] at hpos
    linarith
  have hl := (A ⟨p0, i⟩).capture ⟨le_rfl, htime⟩
  have hr := (A ⟨p0, i⟩).capture ⟨htime, le_rfl⟩
  rw [hcell] at hl hr
  have ht : oo.time (gapLeft i) ∈ gridCell c.level c.label c.index := ⟨hl.1.le, hl.2.le⟩
  have hu : oo.time (gapRight i) ∈ gridCell c.level c.label c.index := ⟨hr.1.le, hr.2.le⟩
  have hgap : |oo.time (gapLeft i) - oo.time (gapRight i)| ≤ c.length / 8 := by
    have hs := (A ⟨p0, i⟩).scale_lower
    rw [hcell] at hs
    rw [abs_of_nonpos (sub_nonpos.mpr htime)]
    dsimp [OrderedTubeWitnesses.gapLength] at hs
    linarith
  have hwidth : 2 * W ≤ c.length / 8 := by
    have hs := (A ⟨p0, i⟩).four_q_le_length hW
    rw [hcell] at hs
    linarith
  refine ⟨w, hw0, ?_, ?_⟩
  · exact square_lattice_quotient_norm_le f hT hq hw
      (oo.close (gapLeft i)) (oo.close (gapRight i)) hgap hwidth
  · have htrans := tube_transverse_difference_bound f c.level c.label c.index ht hu
      (oo.close (gapLeft i)) (oo.close (gapRight i)) heta hline
    have he : (z : ℂ) - (z' : ℂ) = (p0.val : ℂ) ^ 2 * (w : ℂ) := by
      rw [← map_sub, hw, map_mul, map_pow]
    change |(eta * ((z : ℂ) - (z' : ℂ))).im| ≤ _ at htrans
    rw [he, ← mul_assoc] at htrans
    exact htrans

/-- The paper's combined interpolation and tube-width error on a labelled cell. -/
def TubeCell.flatness {N : ℕ} (c : TubeCell) (f : UnitMeshCurve N) (W : ℝ) : ℝ :=
  gridBeta f.integerSamples c.level c.label c.index + W / c.length

theorem TubeCell.flatness_nonneg {N : ℕ} (c : TubeCell) (f : UnitMeshCurve N)
    {W : ℝ} (hW : 0 ≤ W) : 0 ≤ c.flatness f W := by
  unfold TubeCell.flatness gridBeta
  exact add_nonneg (div_nonneg (gridMaxDeviation_nonneg _ _ _ _) (pow_nonneg (by norm_num) _))
    (div_nonneg hW c.length_pos.le)

theorem TubeCell.length_mul_flatness {N : ℕ} (c : TubeCell) (f : UnitMeshCurve N) (W : ℝ) :
    c.length * c.flatness f W = gridMaxDeviation f.integerSamples c.level c.label c.index + W := by
  unfold TubeCell.flatness gridBeta TubeCell.length
  field_simp

/-- The contributing prime support in a half-open dyadic band. -/
def cellBandPrimeSupport {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (c : TubeCell) (s : ℕ) : Finset {p // p ∈ F} :=
  (cellPrimeSupport A c).filter (fun p => (2 : ℝ) ^ s ≤ q p ∧ (q p : ℝ) < (2 : ℝ) ^ (s + 1))

/-- Number of actual gaps charged to one cell by one prime band. -/
def cellBandGapCount {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (c : TubeCell) (s : ℕ) : ℕ :=
  ∑ p ∈ cellBandPrimeSupport A c s, (primeCellGaps A p c).card

/-- The actual Gaussian primes contributing to one cell and band. -/
def cellBandPrimeValues {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (c : TubeCell) (s : ℕ) : Finset GaussianInt :=
  (cellBandPrimeSupport A c s).image Subtype.val

theorem cellBandGapCount_le_sixteen_mul_values_card {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (c : TubeCell) (s : ℕ) :
    cellBandGapCount A c s ≤ 16 * (cellBandPrimeValues A c s).card := by
  classical
  rw [cellBandPrimeValues, Finset.card_image_of_injective _ Subtype.val_injective]
  calc
    _ ≤ ∑ _p ∈ cellBandPrimeSupport A c s, 16 :=
      Finset.sum_le_sum (fun p _ => primeCellGaps_card_le_sixteen A p c)
    _ = _ := by simp [mul_comm]

/-- One fixed cell rotation and a finite quotient function work for every prime
in the local band support. They are chosen from actual captured gaps. -/
theorem cellBandPrimeValues_quotients {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (c : TubeCell) (s : ℕ)
    (hW : ∀ p ∈ F, 4 * W ≤ q p) :
    ∃ eta : ℂ, ∃ v : GaussianInt → GaussianInt, ‖eta‖ = 1 ∧
      ∀ p ∈ cellBandPrimeValues A c s, v p ≠ 0 ∧
        ‖(v p : ℂ)‖ ≤ c.length / (2 : ℝ) ^ s ∧
        |(eta * (p : ℂ) ^ 2 * (v p : ℂ)).im| ≤ 2 * c.length * c.flatness f W := by
  classical
  obtain ⟨eta, heta, hline⟩ := exists_chord_rotation (f c.left) (f c.right)
  have hex (p : {p // p ∈ cellBandPrimeValues A c s}) :
      ∃ w : GaussianInt, w ≠ 0 ∧ ‖(w : ℂ)‖ ≤ c.length / (2 : ℝ) ^ s ∧
        |(eta * (p.val : ℂ) ^ 2 * (w : ℂ)).im| ≤ 2 * c.length * c.flatness f W := by
    obtain ⟨p0, hp0, hp0eq⟩ := Finset.mem_image.mp p.property
    obtain ⟨hpsupport, hpband⟩ := Finset.mem_filter.mp hp0
    have hval : p.val ∈ cellPrimeSupportValues A c :=
      Finset.mem_image.mpr ⟨p0, hpsupport, hp0eq⟩
    have hlo : (2 : ℝ) ^ s ≤ q p.val := by rw [← hp0eq]; exact hpband.1
    have hw : 4 * W ≤ q p.val := by rw [← hp0eq]; exact hW p0 p0.property
    obtain ⟨w, hw0, hnorm, htrans⟩ := cell_prime_quotient A c hval
      (pow_pos (by norm_num) s) hlo hw eta heta hline
    refine ⟨w, hw0, hnorm, ?_⟩
    have he : 2 * c.length * c.flatness f W =
        2 * (gridMaxDeviation f.integerSamples c.level c.label c.index + W) := by
      rw [mul_assoc, c.length_mul_flatness f W]
    rw [he]
    exact htrans
  choose v hv0 hvnorm hvtrans using hex
  let v' : GaussianInt → GaussianInt := fun p =>
    if hp : p ∈ cellBandPrimeValues A c s then v ⟨p, hp⟩ else 0
  refine ⟨eta, v', heta, ?_⟩
  intro p hp
  simpa only [v', dite_eq_left hp] using
    And.intro (hv0 ⟨p, hp⟩) (And.intro (hvnorm ⟨p, hp⟩) (hvtrans ⟨p, hp⟩))

/-- The local band estimate counts prime supports separately from angular restrictions. -/
theorem cellBandGapCount_band_upper_bound {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (c : TubeCell) (s : ℕ) (hs : 1 ≤ s)
    (hprime : ∀ p ∈ F, Prime p) :
    (cellBandGapCount A c s : ℝ) ≤
      (32 * gaussianPrimeCountConstant) * (2 : ℝ) ^ s / (s : ℝ) := by
  classical
  let P := cellBandPrimeSupport A c s
  let S := P.image Subtype.val
  have hcard : S.card = P.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hbound : cellBandGapCount A c s ≤ 16 * P.card := by
    calc
      _ ≤ ∑ _p ∈ P, 16 :=
        Finset.sum_le_sum (fun p _ => primeCellGaps_card_le_sixteen A p c)
      _ = _ := by simp [mul_comm]
  have hcount := card_finite_gaussian_prime_dyadic_band_le S s hs (by
    intro p hp
    obtain ⟨p0, _, rfl⟩ := Finset.mem_image.mp hp
    exact hprime p0 p0.property) (by
      intro p hp
      obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hp0
      exact ⟨hlo, hhi.le⟩)
  rw [hcard] at hcount
  have hboundR : (cellBandGapCount A c s : ℝ) ≤ 16 * (P.card : ℝ) := by exact_mod_cast hbound
  calc
    _ ≤ 16 * (P.card : ℝ) := hboundR
    _ ≤ 16 * ((2 * gaussianPrimeCountConstant) * (2 : ℝ) ^ s / (s : ℝ)) := by
      gcongr
    _ = _ := by ring

/-- The unconditional local sector estimate before rewriting the dyadic logarithm.
It uses the actual shell estimates, independently of the separate band bound. -/
theorem cellBandGapCount_sector_log_upper_bound {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (c : TubeCell) (s : ℕ) (hs : 16 ≤ s)
    (hW0 : 0 ≤ W) (hW : ∀ p ∈ F, 4 * W ≤ q p) (hprime : ∀ p ∈ F, Prime p) :
    (cellBandGapCount A c s : ℝ) ≤ 131072 *
      (((2 * c.length * c.flatness f W) / Real.log ((2 : ℝ) ^ s)) *
        (8 * (c.length / (2 : ℝ) ^ s)) +
        (9 * (c.length / (2 : ℝ) ^ s) ^ 2) * ((2 : ℝ) ^ s) ^ (3 / 4 : ℝ)) := by
  classical
  let S := cellBandPrimeValues A c s
  have hT : 65536 ≤ (2 : ℝ) ^ s := by
    calc
      (65536 : ℝ) = 2 ^ 16 := by norm_num
      _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
  have hB : 0 ≤ 2 * c.length * c.flatness f W :=
    mul_nonneg (mul_nonneg (by norm_num) c.length_pos.le) (c.flatness_nonneg f hW0)
  have hlog : 0 < Real.log ((2 : ℝ) ^ s) := by
    linarith [one_le_log_of_gaussian_sieve_threshold hT]
  obtain ⟨eta, v, heta, hv⟩ := cellBandPrimeValues_quotients A c s hW
  have hgap : (cellBandGapCount A c s : ℝ) ≤ 16 * (S.card : ℝ) := by
    exact_mod_cast cellBandGapCount_le_sixteen_mul_values_card A c s
  by_cases hS : S.Nonempty
  · obtain ⟨p, hp⟩ := hS
    have hK : 1 ≤ c.length / (2 : ℝ) ^ s :=
      (one_le_complex_norm (hv p hp).1).trans (hv p hp).2.1
    have hU : ∀ w ∈ S.image v, w ≠ 0 ∧ ‖(w : ℂ)‖ ≤ c.length / (2 : ℝ) ^ s := by
      intro w hw
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨(hv p hp).1, (hv p hp).2.1⟩
    have hcard := card_finite_gaussian_norm_le (S.image v) _ hK hU
    have hinv := sum_finite_gaussian_inv_norm_le (S.image v) _ hK hU
    have hcount := gaussian_primes_quadratic_family_upper_bound S eta v ((2 : ℝ) ^ s)
      (2 * c.length * c.flatness f W) heta hT hB (by
        intro p hp
        obtain ⟨p0, _, rfl⟩ := Finset.mem_image.mp hp
        exact hprime p0 p0.property) (by
        intro p hp
        obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨_, hpband⟩ := Finset.mem_filter.mp hp0
        exact ⟨hpband.1, by simpa only [pow_succ, mul_comm] using hpband.2.le⟩)
      (fun p hp => (hv p hp).1) (fun p hp => (hv p hp).2.2)
    have hnonneg : 0 ≤ (2 * c.length * c.flatness f W) /
        Real.log ((2 : ℝ) ^ s) := div_nonneg hB hlog.le
    have hsum : ((2 * c.length * c.flatness f W) / Real.log ((2 : ℝ) ^ s)) *
        (∑ w ∈ S.image v, 1 / ‖(w : ℂ)‖) + ((S.image v).card : ℝ) *
          ((2 : ℝ) ^ s) ^ (3 / 4 : ℝ) ≤
        ((2 * c.length * c.flatness f W) / Real.log ((2 : ℝ) ^ s)) *
          (8 * (c.length / (2 : ℝ) ^ s)) +
          (9 * (c.length / (2 : ℝ) ^ s) ^ 2) * ((2 : ℝ) ^ s) ^ (3 / 4 : ℝ) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hinv hnonneg)
        (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by positivity) _))
    nlinarith
  · have hScard : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hS)
    rw [hScard, Nat.cast_zero, mul_zero] at hgap
    have hrhs : 0 ≤ 131072 *
        (((2 * c.length * c.flatness f W) / Real.log ((2 : ℝ) ^ s)) *
          (8 * (c.length / (2 : ℝ) ^ s)) +
          (9 * (c.length / (2 : ℝ) ^ s) ^ 2) * ((2 : ℝ) ^ s) ^ (3 / 4 : ℝ)) := by
      exact mul_nonneg (by norm_num) (add_nonneg
        (mul_nonneg (div_nonneg hB hlog.le)
          (mul_nonneg (by norm_num) (div_nonneg c.length_pos.le (by positivity))))
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (Real.rpow_nonneg (by positivity) _)))
    exact hgap.trans hrhs

end
end FreshGaussian
end AxleModule42
-- END ORIGINAL MODULE FreshGaussian.TubeLocalPrimes

-- BEGIN ORIGINAL MODULE FreshGaussian.TubeClosure
section AxleModule43

/-! Assembly of the actual finite tube incidence estimate. -/
namespace FreshGaussian

open scoped BigOperators
noncomputable section

/-- Actual dimensionless endpoint-chord deviation of a labelled cell. -/
def TubeCell.beta {N : ℕ} (c : TubeCell) (f : UnitMeshCurve N) : ℝ :=
  gridBeta f.integerSamples c.level c.label c.index

/-- Both actual labelled integer grids share the paper's finite `8N` budget. -/
theorem tubeCell_beta_energy_le_eight_N {N : ℕ} (f : UnitMeshCurve N)
    (C : Finset TubeCell) :
    ∑ c ∈ C, c.length * c.beta f ^ 2 ≤ 8 * (N : ℝ) := by
  classical
  let term : TubeCell → ℝ := fun c => c.length * c.beta f ^ 2
  have hlabel : ∀ j : Fin 2,
      (∑ c ∈ C.filter (fun c => c.label = j), term c) ≤ 4 * (N : ℝ) := by
    intro j
    let D := C.filter (fun c => c.label = j)
    let idx : TubeCell → ℕ × ℤ := fun c => (c.level, c.index)
    have hinj : Set.InjOn idx (D : Set TubeCell) := by
      intro c hc d hd heq
      have hcj := (Finset.mem_filter.mp hc).2
      have hdj := (Finset.mem_filter.mp hd).2
      have hlevel : c.level = d.level := congrArg Prod.fst heq
      have hindex : c.index = d.index := congrArg Prod.snd heq
      cases c
      cases d
      simp_all
    have hsum : (∑ c ∈ D, term c) =
        ∑ p ∈ D.image idx, gridBeta f.integerSamples p.1 j p.2 ^ 2 * (2 : ℝ) ^ p.1 := by
      rw [Finset.sum_image (fun c hc d hd heq => hinj hc hd heq)]
      apply Finset.sum_congr rfl
      intro c hc
      have hcj := (Finset.mem_filter.mp hc).2
      dsimp [term, TubeCell.beta, TubeCell.length, idx]
      rw [hcj]
      ring
    change (∑ c ∈ D, term c) ≤ _
    rw [hsum]
    exact f.finite_interpolation_energy (D.image idx) j
  have hgroup : (∑ j : Fin 2, ∑ c ∈ C.filter (fun c => c.label = j), term c) =
      ∑ c ∈ C, term c := by
    simpa using
      Finset.sum_fiberwise_eq_sum_filter C (Finset.univ : Finset (Fin 2)) TubeCell.label term
  change (∑ c ∈ C, term c) ≤ _
  rw [← hgroup]
  calc
    _ ≤ ∑ _j : Fin 2, 4 * (N : ℝ) := Finset.sum_le_sum (fun j _ => hlabel j)
    _ = _ := by simp; ring

/-- The fixed large-prime cutoff controls all metric width conditions used
when creating the actual ordered gap assignment. -/
theorem tube_cutoff_width_bounds (J : ℕ) (hJ : 16 ≤ J) (W : ℝ)
    (hW0 : 0 ≤ W) (hW : W ≤ Real.sqrt ((2 : ℝ) ^ J) / 4)
    (p : GaussianInt) (hq : 2 ^ J ≤ q p) :
    (4 : ℝ) ≤ q p ∧ 4 * W ≤ (q p : ℝ) ∧ 2 * W < (q p : ℝ) ∧
      W ^ 2 ≤ (2 : ℝ) ^ J := by
  have hQ : (65536 : ℝ) ≤ (2 : ℝ) ^ J := by
    calc
      _ = (2 : ℝ) ^ 16 := by norm_num
      _ ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) hJ
  have hqr : (2 : ℝ) ^ J ≤ (q p : ℝ) := by exact_mod_cast hq
  have hsq : Real.sqrt ((2 : ℝ) ^ J) ^ 2 = (2 : ℝ) ^ J :=
    Real.sq_sqrt (by positivity)
  have hsm : Real.sqrt ((2 : ℝ) ^ J) ≤ (2 : ℝ) ^ J := by nlinarith
  refine ⟨by linarith, by linarith, by nlinarith, ?_⟩
  nlinarith

/-- Ordered actual witnesses can be selected simultaneously for the whole
finite prime family. -/
def chooseTubeWitnesses {N : ℕ} (f : UnitMeshCurve N) (W : ℝ)
    (F : Finset GaussianInt) (X : GaussianInt → Finset GaussianInt)
    (hsep : ∀ p ∈ F, 2 * W < (q p : ℝ))
    (hlattice : ∀ p ∈ F, ∀ z ∈ X p, p ^ 2 ∣ z)
    (htube : ∀ p ∈ F, ∀ z ∈ X p, (z : ℂ) ∈ curveTube f W) :
    ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p) :=
  fun p => Classical.choice (exists_orderedTubeWitnesses f (hsep p p.property) (X p)
    (hlattice p p.property) (htube p p.property))

/-- Each positive norm between two dyadic cutoffs belongs to exactly one
half-open dyadic band in that finite index interval. -/
theorem exists_unique_dyadic_band_between (J n : ℕ) (q : ℝ)
    (hlo : (2 : ℝ) ^ J ≤ q) (hhi : q ≤ (2 : ℝ) ^ n) :
    ∃ s ∈ Finset.Icc J n, (2 : ℝ) ^ s ≤ q ∧ q < (2 : ℝ) ^ (s + 1) ∧
      ∀ t : ℕ, (2 : ℝ) ^ t ≤ q → q < (2 : ℝ) ^ (t + 1) → t = s := by
  have h1 : 1 ≤ q := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hlo
  obtain ⟨s, hs, hs'⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℝ) < 2)
  have hsJ : J ≤ s := by
    by_contra hh
    have hpow : (2 : ℝ) ^ (s + 1) ≤ (2 : ℝ) ^ J :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hsn : s ≤ n := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (hs.trans hhi)
  refine ⟨s, Finset.mem_Icc.mpr ⟨hsJ, hsn⟩, hs, hs', ?_⟩
  intro t ht ht'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : (2 : ℝ) ^ (t + 1) ≤ (2 : ℝ) ^ s :=
      pow_le_pow_right₀ (by norm_num) hlt
    linarith
  · have hpow : (2 : ℝ) ^ (s + 1) ≤ (2 : ℝ) ^ t :=
      pow_le_pow_right₀ (by norm_num) hgt
    linarith

/-- No prime support is lost when the actual cell gaps are partitioned into
all their possible half-open dyadic norm bands. -/
theorem cellGapCount_eq_sum_band {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (c : TubeCell) (J : ℕ)
    (hq : ∀ p ∈ F, 2 ^ J ≤ q p) (hW : ∀ p ∈ F, 4 * W ≤ q p) :
    cellGapCount A c = ∑ s ∈ Finset.Icc J c.level, cellBandGapCount A c s := by
  classical
  have hband (p : {p // p ∈ F}) (hp : p ∈ cellPrimeSupport A c) :
      ∃ s ∈ Finset.Icc J c.level,
        ((2 : ℝ) ^ s ≤ q p ∧ (q p : ℝ) < (2 : ℝ) ^ (s + 1)) ∧
        ∀ t : ℕ, (2 : ℝ) ^ t ≤ q p → (q p : ℝ) < (2 : ℝ) ^ (t + 1) → t = s := by
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hp).2
    have hcell : (A ⟨p, i⟩).cell = c := (Finset.mem_filter.mp hi).2
    have hfour := (A ⟨p, i⟩).four_q_le_length (hW p p.property)
    rw [hcell] at hfour
    have hlo : (2 : ℝ) ^ J ≤ (q p : ℝ) := by exact_mod_cast hq p p.property
    have hhi : (q p : ℝ) ≤ (2 : ℝ) ^ c.level := by
      change (q p : ℝ) ≤ c.length
      linarith
    obtain ⟨s, hs, hslo, hshi, huniq⟩ := exists_unique_dyadic_band_between J c.level (q p) hlo hhi
    exact ⟨s, hs, ⟨hslo, hshi⟩, huniq⟩
  have hsupport : cellGapCount A c = ∑ p ∈ cellPrimeSupport A c, (primeCellGaps A p c).card := by
    unfold cellGapCount cellPrimeSupport
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : (primeCellGaps A p c).Nonempty
    · simp only [ite_eq_left hp]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hp]
  rw [hsupport]
  unfold cellBandGapCount cellBandPrimeSupport
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨s, hs, hbs, huniq⟩ := hband p hp
  symm
  calc
    _ = (if (2 : ℝ) ^ s ≤ q p ∧ (q p : ℝ) < (2 : ℝ) ^ (s + 1) then
        (primeCellGaps A p c).card else 0) := by
      apply Finset.sum_eq_single_of_mem s hs
      intro t _ hts
      have hnot : ¬ ((2 : ℝ) ^ t ≤ q p ∧ (q p : ℝ) < (2 : ℝ) ^ (t + 1)) := by
        intro hh
        exact hts (huniq t hh.1 hh.2)
      exact ite_eq_right hnot
    _ = _ := ite_eq_left hbs

/-- Every retained active cell has the actual support overlap and upper scale. -/
theorem activeTubeCells_geometry {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (c : TubeCell) (hc : c ∈ activeTubeCells A) :
    (c.left < N ∧ 0 < c.right) ∧ c.length < 16 * N := by
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hc
  exact ⟨(A g).support_overlap, (A g).length_lt_duration⟩

/-- Large-prime support and the width constraint give the lower level and
width-energy bounds for every active cell. -/
theorem activeTubeCells_cutoff {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (J : ℕ) (hWsq : W ^ 2 ≤ (2 : ℝ) ^ J)
    (hq : ∀ p ∈ F, 2 ^ J ≤ q p) (hW : ∀ p ∈ F, 4 * W ≤ q p)
    (c : TubeCell) (hc : c ∈ activeTubeCells A) : J ≤ c.level ∧ W ^ 2 ≤ c.length := by
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hc
  have hf := (A g).four_q_le_length (hW g.1 g.1.property)
  have hqr : (2 : ℝ) ^ J ≤ (q g.1 : ℝ) := by exact_mod_cast hq g.1 g.1.property
  have hp : (2 : ℝ) ^ J ≤ (A g).cell.length := by
    linarith
  exact ⟨(pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hp, hWsq.trans hp⟩

/-- The actual finite active family has a uniform combined flatness budget. -/
theorem activeTubeCells_flatness_energy {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o)
    (hwidth : ∀ c ∈ activeTubeCells A, W ^ 2 ≤ c.length) :
    ∑ c ∈ activeTubeCells A, c.length * c.flatness f W ^ 2 ≤ 280 * (N : ℝ) := by
  have henergy := finite_tube_flatness_energy_le (activeTubeCells A) TubeCell.level
    TubeCell.length (fun c => c.beta f) W (N : ℝ) 8 66 (Nat.cast_nonneg N) (by norm_num)
    (fun _ _ => rfl) hwidth (tubeCell_beta_energy_le_eight_N f (activeTubeCells A))
    (fun n => sum_tubeCell_length_level_le (activeTubeCells A) N n (Nat.cast_nonneg N)
      (fun c hc => (activeTubeCells_geometry A c hc).1)
      (fun c hc => (activeTubeCells_geometry A c hc).2))
  norm_num at henergy
  exact henergy

/-- Scalar normalization of the actual local sector estimate, with an
absolute numerical constant and no counting assumptions. -/
theorem cellBandGapCount_sector_upper_bound {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (c : TubeCell) (s : ℕ) (hs : 16 ≤ s)
    (hW0 : 0 ≤ W) (hW : ∀ p ∈ F, 4 * W ≤ q p) (hprime : ∀ p ∈ F, Prime p) :
    (cellBandGapCount A c s : ℝ) ≤ 16777216 *
      (c.flatness f W * c.length ^ 2 / ((2 : ℝ) ^ s * (s : ℝ)) +
        c.length ^ 2 * ((2 : ℝ) ^ s) ^ (-(5 / 4 : ℝ))) := by
  have hsr : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hT : 0 < (2 : ℝ) ^ s := by positivity
  have he : 0 ≤ c.flatness f W := c.flatness_nonneg f hW0
  have hlog : (s : ℝ) / 2 ≤ Real.log ((2 : ℝ) ^ s) := by
    rw [Real.log_pow]
    have hh := mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
    nlinarith
  have hmain : ((2 * c.length * c.flatness f W) / Real.log ((2 : ℝ) ^ s)) *
      (8 * (c.length / (2 : ℝ) ^ s)) ≤
      32 * (c.flatness f W * c.length ^ 2 / ((2 : ℝ) ^ s * (s : ℝ))) := by
    calc
      _ = (16 * c.flatness f W * c.length ^ 2 / (2 : ℝ) ^ s) /
          Real.log ((2 : ℝ) ^ s) := by ring
      _ ≤ (16 * c.flatness f W * c.length ^ 2 / (2 : ℝ) ^ s) / ((s : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (half_pos hsr) hlog
      _ = _ := by field_simp; ring
  have herr : (9 * (c.length / (2 : ℝ) ^ s) ^ 2) * ((2 : ℝ) ^ s) ^ (3 / 4 : ℝ) =
      9 * (c.length ^ 2 * ((2 : ℝ) ^ s) ^ (-(5 / 4 : ℝ))) := by
    have hp : ((2 : ℝ) ^ s) ^ (3 / 4 : ℝ) =
        ((2 : ℝ) ^ s) ^ (-(5 / 4 : ℝ)) * ((2 : ℝ) ^ s) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ s) 2, ← Real.rpow_add hT]
      congr 1
      norm_num
    rw [hp]
    field_simp
  have hM0 : 0 ≤ c.flatness f W * c.length ^ 2 / ((2 : ℝ) ^ s * (s : ℝ)) := by positivity
  have hE0 : 0 ≤ c.length ^ 2 * ((2 : ℝ) ^ s) ^ (-(5 / 4 : ℝ)) := by positivity
  have hh := cellBandGapCount_sector_log_upper_bound A c s hs hW0 hW hprime
  rw [herr] at hh
  nlinarith

/-- A fixed absolute local constant simultaneously bounds the independent
band and sector estimates. -/
def tubeLocalCountConstant : ℝ := 16777216 + 32 * gaussianPrimeCountConstant

theorem tubeLocalCountConstant_nonneg : 0 ≤ tubeLocalCountConstant := by
  unfold tubeLocalCountConstant gaussianPrimeCountConstant
  positivity

/-- Actual assigned gaps satisfy the paper's summed local estimate in every
active cell, with no angular-counting or interpolation hypothesis remaining. -/
theorem cellGapCount_local_upper_bound {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (c : TubeCell) (J : ℕ) (hJ : 16 ≤ J)
    (hn : J ≤ c.level) (hW0 : 0 ≤ W) (hq : ∀ p ∈ F, 2 ^ J ≤ q p)
    (hW : ∀ p ∈ F, 4 * W ≤ q p) (hprime : ∀ p ∈ F, Prime p) :
    (cellGapCount A c : ℝ) ≤ (tubeLocalCountConstant * tubeBandConstant) *
      (c.length * (Real.sqrt (c.flatness f W) / (c.level : ℝ)) +
        c.length * (2 : ℝ) ^ (-(c.level : ℝ) / 8) +
        (c.length / (J : ℝ)) * (2 : ℝ) ^ (-(c.level : ℝ) / 10)) := by
  have hprimeC : 0 ≤ gaussianPrimeCountConstant := by unfold gaussianPrimeCountConstant; positivity
  have he : 0 ≤ c.flatness f W := c.flatness_nonneg f hW0
  have hCband : 32 * gaussianPrimeCountConstant ≤ tubeLocalCountConstant := by
    unfold tubeLocalCountConstant
    linarith
  have hCsector : (16777216 : ℝ) ≤ tubeLocalCountConstant := by
    unfold tubeLocalCountConstant
    linarith
  have hsum := finite_tube_band_summation (Finset.Icc J c.level) c.level J
    (c.flatness f W) tubeLocalCountConstant (fun s => (cellBandGapCount A c s : ℝ))
    (by omega) hn (c.flatness_nonneg f hW0) tubeLocalCountConstant_nonneg
    (fun _ hs => Finset.mem_Icc.mp hs) (by
      intro s hs
      have hslow := (Finset.mem_Icc.mp hs).1
      have hh := cellBandGapCount_band_upper_bound A c s (by omega) hprime
      have hpos : 0 ≤ (2 : ℝ) ^ s / (s : ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_right hCband hpos
      have heq : (32 * gaussianPrimeCountConstant) * (2 : ℝ) ^ s / (s : ℝ) =
          (32 * gaussianPrimeCountConstant) * ((2 : ℝ) ^ s / (s : ℝ)) := by ring
      rw [heq] at hh
      exact hh.trans hm) (by
      intro s hs
      have hslow := (Finset.mem_Icc.mp hs).1
      have hh := cellBandGapCount_sector_upper_bound A c s (by omega) hW0 hW hprime
      apply hh.trans
      apply mul_le_mul_of_nonneg_right hCsector
      exact add_nonneg (by positivity) (by positivity))
  rw [← Nat.cast_sum, ← cellGapCount_eq_sum_band A c J hq hW] at hsum
  convert hsum using 1; dsimp [TubeCell.length]; ring

/-- The absolute constant in the completed tube incidence bound. -/
def tubeIncidenceConstant : ℝ :=
  (tubeLocalCountConstant * tubeBandConstant) * tubeAggregationConstant 280 66

theorem tubeIncidenceConstant_pos : 0 < tubeIncidenceConstant := by
  have hlocal : 0 < tubeLocalCountConstant := by
    unfold tubeLocalCountConstant gaussianPrimeCountConstant
    positivity
  have hseries := tubeLevelSeries_nonneg
  have hdecay8 := tubeDecaySeries_nonneg 8
  have hdecay10 := tubeDecaySeries_nonneg 10
  have hagg : 0 < tubeAggregationConstant 280 66 := by
    unfold tubeAggregationConstant
    nlinarith
  exact mul_pos (mul_pos hlocal tubeBandConstant_pos) hagg

/-- The actual assigned finite gap family has a duration-linear incidence
bound.  Every local counting and energy input has been discharged. -/
theorem assigned_tube_incidence_le {N : ℕ} {f : UnitMeshCurve N} {W : ℝ}
    {F : Finset GaussianInt} {X : GaussianInt → Finset GaussianInt}
    {o : ∀ p : {p // p ∈ F}, OrderedTubeWitnesses f W p (X p)}
    (A : TubeGapAssignment F X o) (J : ℕ) (hJ : 16 ≤ J) (hW0 : 0 ≤ W)
    (hWsq : W ^ 2 ≤ (2 : ℝ) ^ J) (hq : ∀ p ∈ F, 2 ^ J ≤ q p)
    (hW : ∀ p ∈ F, 4 * W ≤ q p) (hprime : ∀ p ∈ F, Prime p) :
    (∑ p ∈ F, (((X p).card - 1 : ℕ) : ℝ)) ≤ tubeIncidenceConstant * (N : ℝ) := by
  have hcuts := activeTubeCells_cutoff A J hWsq hq hW
  have henergy := activeTubeCells_flatness_energy A (fun c hc => (hcuts c hc).2)
  have hbound := finite_cell_local_sum_le (activeTubeCells A) TubeCell.level TubeCell.length
    (fun c => c.flatness f W) (fun c => (cellGapCount A c : ℝ)) (N : ℝ) 280 66
    (tubeLocalCountConstant * tubeBandConstant) J (Nat.cast_nonneg N) (by norm_num)
    (mul_nonneg tubeLocalCountConstant_nonneg tubeBandConstant_pos.le) (by omega)
    (fun c _ => c.length_pos.le) (fun c _ => c.flatness_nonneg f hW0) henergy
    (fun n => sum_tubeCell_length_level_le (activeTubeCells A) N n (Nat.cast_nonneg N)
      (fun c hc => (activeTubeCells_geometry A c hc).1)
      (fun c hc => (activeTubeCells_geometry A c hc).2))
    (fun c hc => cellGapCount_local_upper_bound A c J hJ (hcuts c hc).1 hW0 hq hW hprime)
  have hsum : (∑ c ∈ activeTubeCells A, (cellGapCount A c : ℝ)) =
      ∑ p ∈ F, (((X p).card - 1 : ℕ) : ℝ) := by exact_mod_cast sum_cellGapCount A
  rw [hsum] at hbound
  exact hbound

/-- Proposition 8: absolute constants control repeated incidences of every
finite family of actual Gaussian prime-square tube sets. -/
theorem exists_tube_incidence_bound :
    ∃ CT : ℝ, 0 < CT ∧ ∃ J0 : ℕ,
      ∀ J : ℕ, J0 ≤ J → ∀ N : ℕ, 1 ≤ N → ∀ f : UnitMeshCurve N,
        ∀ W : ℝ, 0 ≤ W → W ≤ Real.sqrt ((2 : ℝ) ^ J) / 4 →
        ∀ F : Finset GaussianInt, ∀ X : GaussianInt → Finset GaussianInt,
        (∀ p ∈ F, Canonical p ∧ Prime p ∧ (2 : ℝ) ^ J ≤ (q p : ℝ)) →
        (∀ p ∈ F, ∀ z ∈ X p, p ^ 2 ∣ z) →
        (∀ p ∈ F, ∀ z ∈ X p, (z : ℂ) ∈ curveTube f W) →
        (∑ p ∈ F, (((X p).card - 1 : ℕ) : ℝ)) ≤ CT * (N : ℝ) := by
  classical
  refine ⟨tubeIncidenceConstant, tubeIncidenceConstant_pos, 16, ?_⟩
  intro J hJ N _ f W hW0 hW F X hprime hlattice htube
  have hq : ∀ p ∈ F, 2 ^ J ≤ q p := by
    intro p hp
    exact_mod_cast (hprime p hp).2.2
  have hmetric := fun p hp => tube_cutoff_width_bounds J hJ W hW0 hW p (hq p hp)
  have hsep : ∀ p ∈ F, 2 * W < (q p : ℝ) := fun p hp => (hmetric p hp).2.2.1
  let o := chooseTubeWitnesses f W F X hsep hlattice htube
  let A := makeTubeGapAssignment F X o (fun p hp => (hmetric p hp).1)
    (fun p hp => (hmetric p hp).2.1)
  have hWsq : W ^ 2 ≤ (2 : ℝ) ^ J := by
    have hsq : Real.sqrt ((2 : ℝ) ^ J) ^ 2 = (2 : ℝ) ^ J := Real.sq_sqrt (by positivity)
    nlinarith
  exact assigned_tube_incidence_le A J hJ hW0 hWsq hq
    (fun p hp => (hmetric p hp).2.1) (fun p hp => (hprime p hp).2.1)

end
end FreshGaussian
end AxleModule43
-- END ORIGINAL MODULE FreshGaussian.TubeClosure

-- BEGIN ORIGINAL MODULE FreshGaussian.Main
section AxleModule44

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
end AxleModule44
-- END ORIGINAL MODULE FreshGaussian.Main

-- BEGIN ORIGINAL MODULE FreshGaussian.AngularRegions
section AxleModule45

/-!
# Actual argument intervals and the angular sieve containers

An argument interval is enclosed in a thin rotated rectangle. Its area is
bounded by a constant times its angular length times the squared radius,
with only a perimeter-sized cost for the explicit half-open convention.
-/

namespace FreshGaussian

/-- Rotation through the negative angle, used to put an angular interval
next to the real axis. -/
noncomputable def angleIsometry (a : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  complexUnitIsometry (Complex.exp ((-a : ℂ) * Complex.I)) (by simp [Complex.norm_exp])

@[simp] theorem angleIsometry_apply (a : ℝ) (z : ℂ) :
    angleIsometry a z = Complex.exp ((-a : ℂ) * Complex.I) * z := rfl

/-- The transverse coordinate after rotation is the usual sine formula,
including `z=0` by Mathlib's convention for its argument. -/
theorem im_angleIsometry (a : ℝ) (z : ℂ) :
    (angleIsometry a z).im = ‖z‖ * Real.sin (Complex.arg z - a) := by
  have hpolar := Complex.norm_mul_exp_arg_mul_I z
  have hprod : Complex.exp ((-a : ℂ) * Complex.I) *
      ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) =
      (‖z‖ : ℂ) * Complex.exp (((Complex.arg z - a : ℝ) : ℂ) * Complex.I) := by
    calc
      _ = (‖z‖ : ℂ) * (Complex.exp ((-a : ℂ) * Complex.I) *
          Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by ring
      _ = (‖z‖ : ℂ) * Complex.exp
          (((-a : ℂ) * Complex.I) + ((Complex.arg z : ℂ) * Complex.I)) := by
        rw [Complex.exp_add]
      _ = _ := by congr 2; push_cast; ring
  rw [angleIsometry_apply]
  conv_lhs => rw [← hpolar, hprod]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_im,
    Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one,
    Real.exp_zero, one_mul, zero_mul, add_zero]

/-- An actual argument interval of length `δ` is contained in a transverse
strip of half-width `R*δ` inside the radius-`R` disk. -/
theorem abs_im_angleIsometry_le_of_arg_mem
    (a δ R : ℝ) (z : ℂ) (hδ : 0 ≤ δ)
    (hnorm : ‖z‖ ≤ R) (hlo : a ≤ Complex.arg z) (hhi : Complex.arg z ≤ a + δ) :
    |(angleIsometry a z).im| ≤ R * δ := by
  have hangle : |Complex.arg z - a| ≤ δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith
  have hsin : |Real.sin (Complex.arg z - a)| ≤ δ :=
    Real.abs_sin_le_abs.trans hangle
  rw [im_angleIsometry, abs_mul, abs_of_nonneg (norm_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hsin (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hnorm hδ)

/-- The finite angular annulus with an ordinary (nonwrapping) argument
interval. Prime restrictions can be imposed by filtering this set. -/
noncomputable def angularPoints (T a δ : ℝ) : Finset GaussianInt := by
  classical
  exact (stripRectanglePoints (angleIsometry a) (Real.sqrt (2 * max T 0))
    (Real.sqrt (2 * max T 0) * max δ 0)).filter
      (fun z => T ≤ (q z : ℝ) ∧ (q z : ℝ) < 2 * T ∧
        a ≤ Complex.arg (z : ℂ) ∧ Complex.arg (z : ℂ) ≤ a + δ)

/-- The definition counts exactly the Gaussian sites in the angular
annulus; no geometric enclosure hypothesis remains. -/
@[simp] theorem mem_angularPoints (T a δ : ℝ) (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (z : GaussianInt) :
    z ∈ angularPoints T a δ ↔
      T ≤ (q z : ℝ) ∧ (q z : ℝ) < 2 * T ∧
        a ≤ Complex.arg (z : ℂ) ∧ Complex.arg (z : ℂ) ≤ a + δ := by
  classical
  unfold angularPoints
  rw [Finset.mem_filter]
  constructor
  · exact And.right
  · intro hz
    refine ⟨?_, hz⟩
    rw [max_eq_left hT, max_eq_left hδ]
    have hn : ‖(z : ℂ)‖ ≤ Real.sqrt (2 * T) :=
      complex_norm_le_sqrt_of_q_le (by positivity) hz.2.1.le
    exact mem_stripRectanglePoints_of_norm_le _ _ _ z hn
      (abs_im_angleIsometry_le_of_arg_mem a δ _ (z : ℂ) hδ hn hz.2.2.1 hz.2.2.2)

/-- The paper's angular upper sieve for an ordinary argument interval. It
counts actual Gaussian primes and is uniform in the angle and interval
length. Canonical associate representatives are a special case. -/
theorem gaussian_primes_arg_interval_upper_bound
    (S : Finset GaussianInt) (T a δ : ℝ)
    (hT : 65536 ≤ T) (hδ : 0 ≤ δ)
    (hprime : ∀ p ∈ S, Prime p)
    (hband : ∀ p ∈ S, T ≤ (q p : ℝ) ∧ (q p : ℝ) ≤ 2 * T)
    (harg : ∀ p ∈ S, a ≤ Complex.arg (p : ℂ) ∧ Complex.arg (p : ℂ) ≤ a + δ) :
    (S.card : ℝ) ≤ 8192 * (δ * T / Real.log T + T ^ (3 / 4 : ℝ)) := by
  let R := Real.sqrt (2 * T)
  let h := min (R * δ) R
  have hT0 : 0 ≤ T := by linarith
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hh : 0 ≤ h := le_min (mul_nonneg hR hδ) hR
  have hhR : h ≤ Real.sqrt (2 * T) := min_le_right _ _
  have hstrip : ∀ p ∈ S, |(angleIsometry a (p : ℂ)).im| ≤ h := by
    intro p hp
    have hn : ‖(p : ℂ)‖ ≤ R :=
      complex_norm_le_sqrt_of_q_le (by positivity) (hband p hp).2
    have he : |(angleIsometry a (p : ℂ)).im| ≤ R :=
      (Complex.abs_im_le_norm _).trans (by simpa only [(angleIsometry a).norm_map] using hn)
    exact le_min (abs_im_angleIsometry_le_of_arg_mem a δ R (p : ℂ) hδ hn
      (harg p hp).1 (harg p hp).2) he
  have hcount := gaussian_primes_strip_upper_bound S (angleIsometry a) T h hT hh hhR
    hprime hband hstrip
  have hrad : R ≤ 2 * Real.sqrt T := by
    calc
      _ ≤ Real.sqrt (4 * T) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * Real.sqrt T := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hprod : R * Real.sqrt T ≤ 2 * T := by
    nlinarith [Real.sq_sqrt hT0, Real.sqrt_nonneg T]
  have hmainnum : h * Real.sqrt T ≤ 2 * (δ * T) := by
    calc
      _ ≤ (R * δ) * Real.sqrt T :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg T)
      _ = δ * (R * Real.sqrt T) := by ring
      _ ≤ δ * (2 * T) := mul_le_mul_of_nonneg_left hprod hδ
      _ = _ := by ring
  have hlog : 0 < Real.log T := by
    have := one_le_log_of_gaussian_sieve_threshold hT
    linarith
  have hmain : h * Real.sqrt T / Real.log T ≤ 2 * (δ * T / Real.log T) := by
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hmainnum hlog.le
  have hpow : 0 ≤ T ^ (3 / 4 : ℝ) := Real.rpow_nonneg hT0 _
  nlinarith

/-- The actual finite population of canonical prime classes in an ordinary
angular annulus. -/
noncomputable def angularPrimes (T a δ : ℝ) : Finset GaussianInt := by
  classical
  exact (angularPoints T a δ).filter (fun p => Canonical p ∧ Prime p)

@[simp] theorem mem_angularPrimes (T a δ : ℝ) (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (p : GaussianInt) :
    p ∈ angularPrimes T a δ ↔
      T ≤ (q p : ℝ) ∧ (q p : ℝ) < 2 * T ∧
      a ≤ Complex.arg (p : ℂ) ∧ Complex.arg (p : ℂ) ≤ a + δ ∧ Canonical p ∧ Prime p := by
  classical
  simp only [angularPrimes, Finset.mem_filter, mem_angularPoints T a δ hT hδ]
  tauto

/-- An unconditional angular sieve for the actual finite prime population. -/
theorem card_angularPrimes_le (T a δ : ℝ) (hT : 65536 ≤ T) (hδ : 0 ≤ δ) :
    ((angularPrimes T a δ).card : ℝ) ≤
      8192 * (δ * T / Real.log T + T ^ (3 / 4 : ℝ)) := by
  have hT0 : 0 ≤ T := by linarith
  apply gaussian_primes_arg_interval_upper_bound (angularPrimes T a δ) T a δ hT hδ
  · intro p hp
    exact ((mem_angularPrimes T a δ hT0 hδ p).mp hp).2.2.2.2.2
  · intro p hp
    have hp' := (mem_angularPrimes T a δ hT0 hδ p).mp hp
    exact ⟨hp'.1, hp'.2.1.le⟩
  · intro p hp
    have hp' := (mem_angularPrimes T a δ hT0 hδ p).mp hp
    exact ⟨hp'.2.2.1, hp'.2.2.2.1⟩

/-- Canonical Gaussian representatives have precisely the paper's
half-open argument range. -/
theorem Canonical.arg_mem {z : GaussianInt} (hz : Canonical z) :
    Complex.arg (z : ℂ) ∈ Set.Ico 0 (Real.pi / 2) := by
  have hre : 0 < (z : ℂ).re := by
    simpa only [← GaussianInt.intCast_re] using (show (0 : ℝ) < (z.re : ℝ) by exact_mod_cast hz.1)
  have him : 0 ≤ (z : ℂ).im := by
    simpa only [← GaussianInt.intCast_im] using (show (0 : ℝ) ≤ (z.im : ℝ) by exact_mod_cast hz.2)
  exact ⟨Complex.arg_nonneg_iff.mpr him, Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)⟩

/-- A circular interval modulo the Gaussian associate angle `π/2`. The
closed endpoint convention is harmless and also includes zero-length arcs. -/
structure CircularAngularInterval where
  start : ℝ
  length : ℝ
  start_nonneg : 0 ≤ start
  start_lt : start < Real.pi / 2
  length_nonneg : 0 ≤ length
  length_le : length ≤ Real.pi / 2

/-- Membership, represented in the canonical argument range. At most two
ordinary intervals are needed when the arc crosses zero. -/
def CircularAngularInterval.Contains (A : CircularAngularInterval) (θ : ℝ) : Prop :=
  (A.start ≤ θ ∧ θ ≤ A.start + A.length) ∨
    (A.start - Real.pi / 2 ≤ θ ∧ θ ≤ A.start - Real.pi / 2 + A.length)

/-- Actual canonical Gaussian primes in an annular circular angular interval. -/
noncomputable def circularAngularPrimes (T : ℝ) (A : CircularAngularInterval) :
    Finset GaussianInt := by
  classical
  exact angularPrimes T A.start A.length ∪
    angularPrimes T (A.start - Real.pi / 2) A.length

@[simp] theorem mem_circularAngularPrimes (T : ℝ) (hT : 0 ≤ T)
    (A : CircularAngularInterval) (p : GaussianInt) :
    p ∈ circularAngularPrimes T A ↔
      T ≤ (q p : ℝ) ∧ (q p : ℝ) < 2 * T ∧ Canonical p ∧ Prime p ∧
        A.Contains (Complex.arg (p : ℂ)) := by
  classical
  simp only [circularAngularPrimes, Finset.mem_union,
    mem_angularPrimes T _ A.length hT A.length_nonneg, CircularAngularInterval.Contains]
  tauto

/-- The paper's angular upper bound, with one absolute pair of constants
for all actual circular intervals and all sufficiently large real bands.
No prime number theorem or classification of Gaussian primes is used. -/
theorem card_circularAngularPrimes_le (T : ℝ) (hT : 65536 ≤ T)
    (A : CircularAngularInterval) :
    ((circularAngularPrimes T A).card : ℝ) ≤
      16384 * (A.length * T / Real.log T + T ^ (3 / 4 : ℝ)) := by
  classical
  have hc : (circularAngularPrimes T A).card ≤
      (angularPrimes T A.start A.length).card +
      (angularPrimes T (A.start - Real.pi / 2) A.length).card := Finset.card_union_le _ _
  have hc' : ((circularAngularPrimes T A).card : ℝ) ≤
      ((angularPrimes T A.start A.length).card : ℝ) +
      ((angularPrimes T (A.start - Real.pi / 2) A.length).card : ℝ) := by exact_mod_cast hc
  have h₁ := card_angularPrimes_le T A.start A.length hT A.length_nonneg
  have h₂ := card_angularPrimes_le T (A.start - Real.pi / 2) A.length hT A.length_nonneg
  linarith

end FreshGaussian
end AxleModule45
-- END ORIGINAL MODULE FreshGaussian.AngularRegions

-- BEGIN ORIGINAL MODULE FreshGaussian.Specification
section AxleModule46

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
end AxleModule46
-- END ORIGINAL MODULE FreshGaussian.Specification

-- BEGIN ORIGINAL MODULE FreshGaussian
section AxleModule47

/-! The complete independent formalization. These three entry points
transitively import all project modules: the main theorem, the paper's angular
counting theorem, and graph specification checks. -/
end AxleModule47
-- END ORIGINAL MODULE FreshGaussian


