/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Probability.UniformOn
import LMLExplore.EValues.Examples.BipolarRate.Circle
import LMLExplore.EValues.Utility.Basic
import LMLExplore.MeasureTheory.Group.AddCircle
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Two observations against the uniform laws on finite cosets

The envelopes of the smallest relative entropy, the inequalities between them and the bipolar rate,
and the two nulls on the circle which show that none of the single-letter numbers determines the
rate are in LMLExplore: `LMLExplore.MeasureTheory.Measure.TauEnvelope`,
`LMLExplore.EValues.BipolarRate.Envelope`, and in `LMLExplore.EValues.Examples.BipolarRate` the
files `Circle`, `FiniteSupport` and `Envelope`. This file has one statement of
[DS26, Theorem 4.19] that LMLExplore does not have: the growth of two observations against the
uniform laws on the finite cosets of the circle.

## Main definitions

* `BanditRate.cosetNull ε`: the mixtures of Lebesgue measure on the circle with the uniform
  laws on finite cosets, which LMLExplore writes inline.

## Main statements

* `BanditRate.maxLogGrowth_two_cosetNull_zero` [DS26, Theorem 4.19]: two observations against
  the coset null.

## References

* [DS26] R. Degenne, G. Serré, *The optimal rates of sequential testing and bandit
  identification*, 2026.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Real
open scoped ENNReal NNReal Topology

namespace BanditRate

/-! ### The coset null on the circle -/

/-- The mixtures, with weights `1 - ε` and `ε`, of the uniform law on a coset `x₀ + (1 / N) ℤ` of
the circle and of Lebesgue measure. For `N = 0` the coset is the point `x₀`, as for `N = 1`. -/
def cosetNull (ε : ℝ≥0∞) : Set (Measure UnitAddCircle) :=
  {(1 - ε) • uniformOn {x | x - x₀ ∈ AddSubgroup.zmultiples
    (((N : ℝ)⁻¹ : ℝ) : UnitAddCircle)} + ε • volume | (x₀ : UnitAddCircle) (N : ℕ)}

/-- For `ε ≤ 1`, the members of the coset null are probability measures. -/
lemma isProbabilityMeasure_of_mem_cosetNull {ε : ℝ≥0∞} (hε : ε ≤ 1) {P : Measure UnitAddCircle}
    (hP : P ∈ cosetNull ε) : IsProbabilityMeasure P :=
  isProbabilityMeasure_of_mem_coset_mixtures hε hP

/-- **Two observations against the uniform laws on finite cosets** [DS26, Theorem 4.19].
For `ε = 0`, an e-variable of two observations has infinite expected logarithm under Lebesgue
measure: the event that the two observations differ by an irrational has probability one under
Lebesgue measure and zero under every member of the null. -/
theorem maxLogGrowth_two_cosetNull_zero :
    maxLogGrowth (volume : Measure UnitAddCircle) (cosetNull 0) 2 = ⊤ := by
  set rat : Set UnitAddCircle := Set.range fun q : ℚ ↦ ((q : ℝ) : UnitAddCircle) with hrat_def
  have hrat : rat.Countable := Set.countable_range _
  set A : Set (Fin 2 → UnitAddCircle) := {x | x 0 - x 1 ∉ rat} with hA_def
  have hdiff : Measurable fun x : Fin 2 → UnitAddCircle ↦ x 0 - x 1 := by fun_prop
  have hA : MeasurableSet A := (hdiff hrat.measurableSet).compl
  -- under Lebesgue measure, the difference is irrational almost surely
  have hvol : (Measure.pi fun _ : Fin 2 ↦ (volume : Measure UnitAddCircle)) Aᶜ = 0 := by
    have hmp := measurePreserving_finTwoArrow (volume : Measure UnitAddCircle)
    have hs : MeasurableSet {p : UnitAddCircle × UnitAddCircle | p.1 - p.2 ∈ rat} :=
      (measurable_fst.sub measurable_snd) hrat.measurableSet
    have hAc : Aᶜ = MeasurableEquiv.finTwoArrow ⁻¹' {p : UnitAddCircle × UnitAddCircle |
        p.1 - p.2 ∈ rat} := by
      ext x
      simp [hA_def]
    rw [hAc, hmp.measure_preimage hs.nullMeasurableSet, Measure.prod_apply_symm hs]
    refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun y ↦ ?_)
    exact (hrat.preimage (sub_left_injective (b := y))).measure_zero _
  -- under the square of a coset law, the difference is rational
  have hX : IsEVar (A.indicator fun _ ↦ (⊤ : ℝ≥0∞)) (sampleNull (cosetNull 0) 2) := by
    refine ⟨measurable_const.indicator hA, forall_mem_sampleNull.2 fun P hP ↦ ?_⟩
    have hP1 := isProbabilityMeasure_of_mem_cosetNull zero_le_one hP
    obtain ⟨x₀, N, rfl⟩ := hP
    simp only [tsub_zero, one_smul, zero_smul, add_zero] at hP1 ⊢
    rw [lintegral_indicator_const hA]
    set T : Set UnitAddCircle := {x | x - x₀ ∈ AddSubgroup.zmultiples
      (((N : ℝ)⁻¹ : ℝ) : UnitAddCircle)} with hT
    have hTf : T.Finite := UnitAddCircle.finite_coset x₀ N
    have hT0 : uniformOn T Tᶜ = 0 := (uniformOn_eq_zero_iff hTf).2 (Set.inter_compl_self T)
    have hTm : NullMeasurableSet Tᶜ (uniformOn T) := hTf.measurableSet.compl.nullMeasurableSet
    have hsub : A ⊆ (Function.eval 0 ⁻¹' Tᶜ) ∪ (Function.eval 1 ⁻¹' Tᶜ) := by
      intro x hx
      by_contra h
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or, not_not,
        Function.eval, hT, Set.mem_ofPred_eq] at h
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (sub_mem h.1 h.2)
      refine hx ⟨(k : ℚ) / N, ?_⟩
      rw [sub_sub_sub_cancel_right] at hk
      rw [← hk, ← AddCircle.coe_zsmul, zsmul_eq_mul]
      push_cast
      rfl
    have hPA : (Measure.pi fun _ : Fin 2 ↦ uniformOn T) A = 0 := by
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · rwa [(measurePreserving_eval (fun _ : Fin 2 ↦ uniformOn T) 0).measure_preimage hTm]
      · rwa [(measurePreserving_eval (fun _ : Fin 2 ↦ uniformOn T) 1).measure_preimage hTm]
    rw [hPA, mul_zero]
    exact zero_le
  rw [maxLogGrowth_def]
  refine eq_top_iff.2 (le_of_eq_of_le ?_ (hX.eintegral_log_le_maxEPower _))
  have h := logUtility.eintegral_comp_indicator_const
    (μ := Measure.pi fun _ : Fin 2 ↦ (volume : Measure UnitAddCircle)) hvol ⊤
  simpa [Function.comp_def, logUtility_apply] using h.symm

end BanditRate
