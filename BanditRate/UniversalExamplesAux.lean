/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.Numeraire
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Statlib.EValues.NumeraireExistence
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
import LMLExplore.InformationTheory.KullbackLeibler.Variational
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Auxiliary lemmas for the prior that misses the rate

General lemmas used in `BanditRate/UniversalExamples.lean` for the prior on the digit laws that
charges every weak neighbourhood of the fair bits and misses the rate [DS26, Counterexample A.3].

* `BanditRate.rpow_tsum_le_tsum_rpow`: `(∑' k, a k) ^ p ≤ ∑' k, a k ^ p` for `0 < p ≤ 1`.
* `BanditRate.lintegral_dirac_of_aemeasurable`: `∫⁻ f ∂δ_a = f a` for an almost everywhere
  measurable `f`.
* `BanditRate.eintegral_log_numeraire_withDensity_singleton`: if `μ = q.withDensity f` is a
  probability measure with `f ≠ 0` almost everywhere under `q`, the expected logarithm under `q` of
  the numeraire of `μ` against a simple null `{R}` is `∫ log f dq + KL(q ‖ R)`.
* `BanditRate.coe_mul_eintegral_log_le_log_lintegral_rpow`: Jensen's inequality
  `s ∫ log f dq ≤ log ∫ f ^ s dq` for a probability measure `q` and `s ≥ 0`.
* `BanditRate.digitPriorWeight`, `BanditRate.tsum_digitPriorWeight`: the weights
  `6 / (π² (k + 1)²)` of the prior on the digit laws, and their sum `1` (the Basel problem).

## References

* [DS26] R. Degenne, G. Serré, *The optimal rates of sequential testing and bandit
  identification*, 2026.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BanditRate

/-- **Subadditivity of `x ↦ x ^ p` for series**, `0 < p ≤ 1`: `(∑' k, a k) ^ p ≤ ∑' k, a k ^ p`. -/
lemma rpow_tsum_le_tsum_rpow (a : ℕ → ℝ≥0∞) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑' k, a k) ^ p ≤ ∑' k, a k ^ p := by
  have h : Tendsto (fun K ↦ (∑ k ∈ Finset.range K, a k) ^ p) atTop (𝓝 ((∑' k, a k) ^ p)) :=
    ((ENNReal.continuous_rpow_const).tendsto _).comp (ENNReal.tendsto_nat_tsum a)
  exact le_of_tendsto' h fun K ↦
    (ENNReal.rpow_sum_le_sum_rpow (Finset.range K) a hp0 hp1).trans (sum_le_tsum _)

/-- The integral against a Dirac mass of an almost everywhere measurable function is its value at
the point: the measurable modification agrees with the function at the point, since the Dirac mass
charges every set that contains it. -/
lemma lintegral_dirac_of_aemeasurable {α : Type*} [MeasurableSpace α] {a : α} {f : α → ℝ≥0∞}
    (hf : AEMeasurable f (Measure.dirac a)) : ∫⁻ x, f x ∂Measure.dirac a = f a := by
  rw [lintegral_congr_ae hf.ae_eq_mk, lintegral_dirac' a hf.measurable_mk]
  by_contra h
  have h0 : Measure.dirac a {x | ¬ f x = hf.mk f x} = 0 := ae_iff.1 hf.ae_eq_mk
  rw [Measure.dirac_apply_of_mem (s := {x | ¬ f x = hf.mk f x}) fun e ↦ h e.symm] at h0
  exact one_ne_zero h0

/-- **The numeraire of a measure with a density against a simple null.** Let `q` and `R` be
probability measures with `KL(q ‖ R) < ∞` and `μ = q.withDensity f` a probability measure with
`f ≠ 0` almost everywhere under `q`. Then the numeraire of `μ` against `{R}`, which is `dμ / dR`
almost everywhere under `μ`, hence under `q`, has expected logarithm under `q` equal to
`∫ log f dq + KL(q ‖ R)`. -/
lemma eintegral_log_numeraire_withDensity_singleton {Ω : Type*} [MeasurableSpace Ω]
    {q R : Measure Ω} [IsProbabilityMeasure q] [IsProbabilityMeasure R] (hKL : klDiv q R ≠ ∞)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) (hf0 : ∀ᵐ x ∂q, f x ≠ 0)
    [IsProbabilityMeasure (q.withDensity f)] :
    ∫ᵉ x, ENNReal.log (numeraire (q.withDensity f) {R} x) ∂q =
      ∫ᵉ x, ENNReal.log (f x) ∂q + (klDiv q R : EReal) := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hKL
  set μ := q.withDensity f with hμ
  have hμq : μ ≪ q := withDensity_absolutelyContinuous q f
  have hqμ : q ≪ μ := withDensity_absolutelyContinuous' hf.aemeasurable hf0
  have hμR : μ ≪ R := hμq.trans hac
  have hnum : μ.rnDeriv R =ᵐ[μ] numeraire μ {R} :=
    (isNumeraire_rnDeriv hμR).ae_eq_numeraire (by simp)
  have hchain : μ.rnDeriv q * q.rnDeriv R =ᵐ[R] μ.rnDeriv R := Measure.rnDeriv_mul_rnDeriv hμq
  have hwd : μ.rnDeriv q =ᵐ[q] f := Measure.rnDeriv_withDensity q hf
  have hpt : ∀ᵐ x ∂q,
      ENNReal.log (numeraire μ {R} x) = ENNReal.log (f x) + (llr q R x : EReal) := by
    filter_upwards [hqμ.ae_le hnum, hac.ae_le hchain, hwd, Measure.rnDeriv_pos hac,
      hac.ae_le (Measure.rnDeriv_lt_top q R)] with x h1 h2 h3 h0 htop
    rw [← h1, ← h2, Pi.mul_apply, h3, ENNReal.log_mul_add, llr,
      ENNReal.log_pos_real h0.ne' htop.ne]
  have hllr : ∫ᵉ x, (llr q R x : EReal) ∂q = (klDiv q R : EReal) := by
    rw [eintegral_eq_integral hint, ← toReal_klDiv_of_measure_eq hac (by simp),
      EReal.coe_ennreal_toReal hKL]
  rw [eintegral_congr_ae hpt, eintegral_add' (f := fun x ↦ ENNReal.log (f x))
    (g := fun x ↦ (llr q R x : EReal)) (ENNReal.measurable_log.comp hf).aemeasurable
    (measurable_coe_real_ereal.comp (measurable_llr q R)).aemeasurable
    (by rw [hllr]; simpa using hKL) (by rw [hllr]; simp), hllr]

/-- **Jensen's inequality for the logarithm, with an exponent.** For a probability measure `q`, a
measurable `f` and `s ≥ 0`, `s ∫ log f dq ≤ log ∫ f ^ s dq`. -/
lemma coe_mul_eintegral_log_le_log_lintegral_rpow {Ω : Type*} [MeasurableSpace Ω] {q : Measure Ω}
    [IsProbabilityMeasure q] {f : Ω → ℝ≥0∞} (hf : Measurable f) {s : ℝ} (hs : 0 ≤ s) :
    (s : EReal) * ∫ᵉ x, ENNReal.log (f x) ∂q ≤ ENNReal.log (∫⁻ x, f x ^ s ∂q) := by
  rw [← eintegral_real_const_mul_of_nonneg hs]
  simp_rw [← ENNReal.log_rpow]
  simpa using eintegral_log_le_log_lintegral_add_klDiv (μ := q) (ν := q) .rfl
    (hf.pow_const s).aemeasurable

/-- From `s * T ≤ b` with `s > 0`, `T ≤ b / s`, for `T : EReal` and real `s` and `b`. -/
lemma le_coe_div_of_coe_mul_le {T : EReal} {s b : ℝ} (hs : 0 < s) (h : (s : EReal) * T ≤ b) :
    T ≤ ((b / s : ℝ) : EReal) := by
  induction T using EReal.rec with
  | bot => exact bot_le
  | coe t =>
    norm_cast at h ⊢
    rw [le_div_iff₀ hs]
    linarith
  | top =>
    rw [EReal.coe_mul_top_of_pos hs] at h
    exact absurd h (by simp)

/-! ### The weights of the prior on the digit laws -/

/-- The weight `6 / (π² (k + 1)²)` of `digitLaw k` in `digitPrior`. -/
noncomputable def digitPriorWeight (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((6 : ℕ) : ℝ) / (Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2))

lemma digitPriorWeight_ne_zero (k : ℕ) : digitPriorWeight k ≠ 0 :=
  (ENNReal.ofReal_pos.2 (by positivity)).ne'

/-- The weights of `digitPrior` sum to `1`, by the Basel problem. -/
lemma tsum_digitPriorWeight : ∑' k, digitPriorWeight k = 1 := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero] at h
  have h' : HasSum (fun k : ℕ ↦ ((6 : ℕ) : ℝ) / (Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2)) 1 := by
    have hpi : Real.pi ^ 2 ≠ 0 := by positivity
    convert h.mul_left (6 / Real.pi ^ 2) using 1
    · funext k
      push_cast
      field_simp
    · field_simp
  rw [← ENNReal.ofReal_one, ← h'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
    h'.summable]
  rfl

/-- For `s > 1/2`, the weights of `digitPrior` raised to the power `s` have a finite sum: they
are at most `(k + 1) ^ (-2 s)`. -/
lemma tsum_digitPriorWeight_rpow_ne_top {s : ℝ} (hs : 1 / 2 < s) :
    ∑' k, digitPriorWeight k ^ s ≠ ∞ := by
  have hs0 : 0 ≤ s := by linarith
  have hsum : Summable fun k : ℕ ↦ (((k : ℝ) + 1) ^ (2 * s))⁻¹ := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 (by linarith : 1 < 2 * s))
    simpa using this
  have hle (k : ℕ) : digitPriorWeight k ^ s ≤ ENNReal.ofReal ((((k : ℝ) + 1) ^ (2 * s))⁻¹) := by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [digitPriorWeight, ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (((6 : ℕ) : ℝ) / (Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2)) ^ s
        ≤ ((((k : ℝ) + 1) ^ 2)⁻¹) ^ s := by
          refine Real.rpow_le_rpow (by positivity) ?_ hs0
          rw [div_le_iff₀ (by positivity)]
          have hpi : (6 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
          calc ((6 : ℕ) : ℝ) = 6 := by norm_num
          _ ≤ Real.pi ^ 2 := hpi
          _ = (((k : ℝ) + 1) ^ 2)⁻¹ * (Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2) := by field_simp
      _ = (((k : ℝ) + 1) ^ (2 * s))⁻¹ := by
          rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hk.le]
          norm_num
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum]
  exact ENNReal.ofReal_ne_top

lemma tsum_digitPriorWeight_rpow_ne_zero (s : ℝ) : ∑' k, digitPriorWeight k ^ s ≠ 0 := by
  intro h
  have h0 := tsum_eq_zero_iff.1 h 0
  rw [ENNReal.rpow_eq_zero_iff] at h0
  rcases h0 with ⟨h0, -⟩ | ⟨h0, -⟩
  · exact digitPriorWeight_ne_zero 0 h0
  · exact ENNReal.ofReal_ne_top h0

end BanditRate
