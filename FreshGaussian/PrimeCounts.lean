import FreshGaussian.ReciprocalBudget
import FreshGaussian.Graph
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Harmonic.Bounds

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
