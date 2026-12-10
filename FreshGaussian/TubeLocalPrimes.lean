import FreshGaussian.TubeIncidence
import FreshGaussian.SquareDirections
import FreshGaussian.GaussianSieveRectangles
import FreshGaussian.PrimeCountSieve
import FreshGaussian.TubeQuotientShells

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
