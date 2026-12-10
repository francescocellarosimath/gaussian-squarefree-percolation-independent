import FreshGaussian.Arithmetic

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
