import FreshGaussian.FiniteEnergy
import FreshGaussian.TreeSubset
import FreshGaussian.IntegerGrids
import FreshGaussian.Curve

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
