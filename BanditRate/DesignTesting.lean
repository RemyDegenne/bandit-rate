/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LeanMachineLearning.SequentialLearning.StationaryEnv
public import LeanMachineLearning.SequentialLearning.StoppedHistory
public import LMLExplore.EValues.BipolarRate.Design.Basic

/-!
# An algorithm that never stops

An algorithm chooses at each round which of finitely many arms `a : α` to observe, the arms
sharing one observation space `𝓧`; an instance is a Markov kernel `κ : Kernel α 𝓧`, the law of
the observations of each arm. The rate of the designs `D* = designRate κ Λ` against a set `Λ` of
instances bounds the expected logarithm of an e-variable at an almost surely finite stopping time
of the algorithm, by the Wald inequality with a design [DS26, Theorem 6.3]
(`Learning.IsAlgEnvSeq.eintegral_log_le_designRate_mul_lintegral`, in LMLExplore).

This file proves that **nothing holds for an algorithm that may never stop**
[DS26, Counterexample 6.5]: with one arm, `Λ = {κ}` (so `D* = 0`), the stopping rule that never
stops and the e-variable `∞` at the time `∞`, the expected logarithm is `∞ > 0 = D* * E[τ]`.

## Main statements

* `BanditRate.designRate_mul_lt_eintegral_log_of_stopSet_empty` [DS26, Counterexample 6.5].

## References

* [DS26] R. Degenne, G. Serré, *The optimal rates of sequential testing and bandit
  identification*, 2026.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning
open scoped ENNReal

namespace BanditRate

/-- **Nothing holds for an algorithm that may never stop** [DS26, Counterexample 6.5]. Take one arm,
the instance `κ` and `Λ = {κ}`, any sampling rule `alg`, the stopping rule `∅` that never stops, so
that `τ = ∞`, and the variable `G = ∞` of the stopped history. Then `G` is an e-variable at `τ` for
`Λ` (its expectation on the event where the run stops is `0`), `D* = 0`, and the expected logarithm
of `G` is `∞`, larger than `D* * E[τ] = 0 * ∞ = 0`: the Wald inequality with a design fails without
its hypothesis that `τ` is almost surely finite. -/
theorem designRate_mul_lt_eintegral_log_of_stopSet_empty {𝓧 : Type*} [MeasurableSpace 𝓧]
    (κ : Kernel Unit 𝓧) [IsMarkovKernel κ] (alg : Algorithm Unit Unit 𝓧) :
    (∀ (ν : Kernel Unit 𝓧) [IsMarkovKernel ν], ν ∈ ({κ} : Set (Kernel Unit 𝓧)) →
      ∫⁻ _ in (∅ : Set (Σ n, Hist Unit Unit 𝓧 n)), (⊤ : ℝ≥0∞)
        ∂stoppedHistMeasure alg (Environment.bandit ν) ∅ ≤ 1) ∧
    (∀ ω, hittingAfter (sigmaHistory IT.obs IT.action IT.feedback)
      (∅ : Set (Σ n, Hist Unit Unit 𝓧 n)) 0 ω = ⊤) ∧
    designRate (fun a ↦ κ a) ((fun (ν : Kernel Unit 𝓧) a ↦ ν a) '' {κ}) = 0 ∧
    designRate (fun a ↦ κ a) ((fun (ν : Kernel Unit 𝓧) a ↦ ν a) '' {κ}) *
        ((∫⁻ ω, ENat.toENNReal (hittingAfter (sigmaHistory IT.obs IT.action IT.feedback)
          (∅ : Set (Σ n, Hist Unit Unit 𝓧 n)) 0 ω)
            ∂trajMeasure alg (Environment.bandit κ) : ℝ≥0∞) : EReal) <
      ∫ᵉ ω, ENNReal.log ((fun _ : (Σ n, Hist Unit Unit 𝓧 n) ↦ (⊤ : ℝ≥0∞))
        (stoppedValue (sigmaHistory IT.obs IT.action IT.feedback)
          (hittingAfter (sigmaHistory IT.obs IT.action IT.feedback)
            (∅ : Set (Σ n, Hist Unit Unit 𝓧 n)) 0) ω))
        ∂trajMeasure alg (Environment.bandit κ) := by
  -- the rate of the designs against the instance itself is `0`
  have hD : designRate (fun a ↦ κ a) ((fun (ν : Kernel Unit 𝓧) a ↦ ν a) '' {κ}) = 0 := by
    refine le_antisymm ((designRate_le_iff le_rfl).2 fun n _ ↦ ?_) (designRate_nonneg _ _)
    refine (designValue_le_sum_mul_klDiv (μ := fun a ↦ κ a) (ν := fun a ↦ κ a)
      (Λ := (fun (ν : Kernel Unit 𝓧) a ↦ ν a) '' {κ}) ⟨κ, rfl, rfl⟩ n).trans_eq ?_
    simp [InformationTheory.klDiv_self]
  refine ⟨fun ν _ _ ↦ by simp, fun ω ↦ by simp [hittingAfter_empty], hD, ?_⟩
  rw [hD, zero_mul]
  simp only [ENNReal.log_top, eintegral_const, measure_univ, EReal.coe_ennreal_one, mul_one]
  exact EReal.zero_lt_top

end BanditRate
