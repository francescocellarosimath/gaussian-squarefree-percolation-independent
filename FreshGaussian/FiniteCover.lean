import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite covering and the final choice of scale

These finite combinatorial and numerical steps complete the covering contradiction.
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

/-- The numerical obstruction underlying the final covering contradiction. -/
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

/-- A quantified small-prime cover ratio estimate. -/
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

/-- The error term in the small-prime cover ratio estimate. -/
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
