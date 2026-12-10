import FreshGaussian.TubeIncidence
import FreshGaussian.TubeActiveCells
import FreshGaussian.TubeBands
import FreshGaussian.TubeSummation
import FreshGaussian.TubeEnergy
import FreshGaussian.TubeLocalPrimes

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
