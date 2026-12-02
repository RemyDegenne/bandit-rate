/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.BipolarRate.Design.Countable
import LMLExplore.Data.EReal.BigOperators
import LMLExplore.MeasureTheory.Integral.Bochner.SumMeasure
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable

/-!
# The minimum over the pointwise closure in the formula for the rate of the designs

On a countable alphabet, the rate of the designs is
`D* = sup_w inf_{ν ∈ Λ^v} ∑ a, w a H(μ a | ν a)`, over the probability vectors `w` and the pointwise
closure `Λ^v` of `Λ` (`ProbabilityTheory.designRate_eq_iSup_iInf_sum_mul_klIntegral_of_countable`,
LMLExplore's pull request #719). This file proves that the infimum is a minimum.

## Main statements

* `BanditRate.exists_isMinOn_sum_mul_klIntegral_instancePointwiseClosure`
  [DS26, Proposition 6.14]: the minimum over the pointwise closure `Λ^v` is attained.

## Implementation notes

The helpers are in the namespace `BanditRate.DesignComplements`. The attainment on a countable
alphabet rests on the lower semicontinuity of the divergence `R ↦ H(Q | R)`, `H = klIntegral`, for
the pointwise convergence of the masses of the measures `R` of mass at most one
(`DesignComplements.lowerSemicontinuousOn_klIntegral_sum_smul_dirac`): it is the supremum of the
variational expressions at step functions, which depend continuously on finitely many masses
(`DesignComplements.stepBound`). LMLExplore has the same expressions inside the proof of
`ProbabilityTheory.exists_mem_pointwiseClosure_bipolarRate_eq_klIntegral`, the attainment for one
arm, in private declarations.

## References

* [DS26] R. Degenne, G. Serré, *The optimal rates of sequential testing and bandit
  identification*, 2026.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal Topology

namespace BanditRate

variable {α 𝓧 : Type*} {mα : MeasurableSpace α} {m𝓧 : MeasurableSpace 𝓧}

/-! ### The minimum over the pointwise closure on a countable alphabet -/

namespace DesignComplements

/-- The functions of masses `r` on `𝓧` whose finite sums are at most one: the masses of the
points of the measures of mass at most one on a countable space. -/
def subProbMasses (𝓧 : Type*) : Set (𝓧 → ℝ≥0∞) := {r | ∀ t : Finset 𝓧, ∑ x ∈ t, r x ≤ 1}

/-- The set `subProbMasses 𝓧` is closed for the product topology. -/
lemma isClosed_subProbMasses : IsClosed (subProbMasses 𝓧) := by
  simp only [subProbMasses, Set.ofPred_forall]
  exact isClosed_iInter fun t ↦ isClosed_le
    (continuous_finsetSum _ fun x _ ↦ continuous_apply x) continuous_const

/-- A member of `subProbMasses 𝓧` takes values at most one. -/
lemma le_one_of_mem_subProbMasses {r : 𝓧 → ℝ≥0∞} (hr : r ∈ subProbMasses 𝓧) (x : 𝓧) :
    r x ≤ 1 := by
  simpa using hr {x}

/-- The measure with the masses of a member of `subProbMasses 𝓧` has mass at most one. -/
lemma sum_smul_dirac_univ_le_one {r : 𝓧 → ℝ≥0∞} (hr : r ∈ subProbMasses 𝓧) :
    (Measure.sum fun x ↦ r x • Measure.dirac x) Set.univ ≤ 1 := by
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [tsum_eq_iSup_sum]
  exact iSup_le hr

/-- The variational expression `∫ g dQ - ∫ exp g dR + 1` of the divergence at the step function
`g` equal to `h` on a finite set `F` and to `s` off `F`, in which the mass of `R` off `F` is
replaced by its largest value `1 - R(F)`: a function of the masses `r` of `R` on `F`. -/
noncomputable def stepBound (Q : Measure 𝓧) (F : Finset 𝓧) (h : 𝓧 → ℝ) (s : ℝ)
    (r : 𝓧 → ℝ≥0∞) : ℝ :=
  s + ∑ x ∈ F, Q.real {x} * (h x - s) -
    (Real.exp s + ∑ x ∈ F, (r x).toReal * (Real.exp (h x) - Real.exp s)) + 1

/-- The expression `stepBound Q F h s` depends continuously on the masses. -/
lemma continuousOn_stepBound (Q : Measure 𝓧) (F : Finset 𝓧) (h : 𝓧 → ℝ) (s : ℝ) :
    ContinuousOn (stepBound Q F h s) (subProbMasses 𝓧) := by
  refine (continuousOn_const.sub (continuousOn_const.add
    (continuousOn_finsetSum _ fun x _ ↦ ContinuousOn.mul ?_ continuousOn_const))).add
      continuousOn_const
  exact ENNReal.continuousOn_toReal.comp (continuous_apply x).continuousOn fun r hr ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_one_of_mem_subProbMasses hr x)

/-- **The integral of a step function** for a finite measure `R` with measurable singletons: the
integral of the function equal to `a` on a finite set `F` and to `b` off `F` is
`R(𝓧) b + ∑ x ∈ F, R {x} (a x - b)`. -/
lemma integral_ite_mem_finset_eq [MeasurableSingletonClass 𝓧] [DecidableEq 𝓧]
    (R : Measure 𝓧) [IsFiniteMeasure R] (F : Finset 𝓧) (a : 𝓧 → ℝ) (b : ℝ) :
    ∫ x, (if x ∈ F then a x else b) ∂R = R.real Set.univ * b + ∑ x ∈ F, R.real {x} * (a x - b) := by
  have h (x : 𝓧) : (if x ∈ F then a x else b) =
      b + ∑ y ∈ F, ({y} : Set 𝓧).indicator (fun _ ↦ a y - b) x := by
    simp only [Set.indicator_apply, Set.mem_singleton_iff, Finset.sum_ite_eq]
    split_ifs <;> ring
  have hi (y : 𝓧) : Integrable (({y} : Set 𝓧).indicator fun _ ↦ a y - b) R :=
    (integrable_const _).indicator (measurableSet_singleton y)
  simp_rw [h]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun y _ ↦ hi y), integral_const,
    integral_finsetSum _ fun y _ ↦ hi y]
  simp_rw [integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul]

variable [Countable 𝓧] [MeasurableSingletonClass 𝓧]

/-- **The step functions bound the divergence from below.** For masses `r` of total at most one,
`stepBound Q F h s r ≤ H(Q | R)`, for the measure `R` with masses `r` and the divergence
`H = klIntegral`: this is the variational lower bound of `H` at a step function. -/
lemma stepBound_le_klIntegral (Q : Measure 𝓧) [IsProbabilityMeasure Q] {r : 𝓧 → ℝ≥0∞}
    (hr : r ∈ subProbMasses 𝓧) (F : Finset 𝓧) (h : 𝓧 → ℝ) (s : ℝ) :
    (stepBound Q F h s r : EReal) ≤ klIntegral Q (Measure.sum fun x ↦ r x • Measure.dirac x) := by
  classical
  set R := Measure.sum fun x ↦ r x • Measure.dirac x
  have hR1 : R Set.univ ≤ 1 := sum_smul_dirac_univ_le_one hr
  have : IsFiniteMeasure R := ⟨hR1.trans_lt ENNReal.one_lt_top⟩
  have hr' (x : 𝓧) : (r x).toReal = R.real {x} := by
    rw [measureReal_def, Measure.sum_smul_dirac_singleton]
  -- the step function is bounded
  set f : 𝓧 → ℝ := fun x ↦ if x ∈ F then h x else s
  have hf (x : 𝓧) : |f x| ≤ (∑ x ∈ F, |h x|) + |s| := by
    have h0 := Finset.sum_nonneg fun x (_ : x ∈ F) ↦ abs_nonneg (h x)
    by_cases hx : x ∈ F
    · have := Finset.single_le_sum (f := fun x ↦ |h x|) (fun _ _ ↦ abs_nonneg _) hx
      simp only [f, hx, ↓reduceIte]
      linarith [abs_nonneg s]
    · simp only [f, hx, ↓reduceIte]
      linarith
  have hfm : Measurable f := measurable_of_countable f
  have hexp : (fun x ↦ Real.exp (f x)) = fun x ↦ if x ∈ F then Real.exp (h x) else Real.exp s :=
    funext fun x ↦ apply_ite Real.exp _ _ _
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (integral_sub_integral_exp_add_le_klIntegral
    (LMLExplore.integrable_of_abs_le hfm hf Q) (LMLExplore.integrable_exp_of_abs_le hfm hf R))
  rw [hexp, integral_ite_mem_finset_eq, integral_ite_mem_finset_eq, probReal_univ, one_mul]
  simp only [stepBound, hr']
  -- the mass of `R` off `F` is at most its largest value
  have : R.real Set.univ * Real.exp s ≤ Real.exp s := mul_le_of_le_one_left (Real.exp_pos s).le
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hR1))
  linarith

/-- **The step functions determine the divergence.** For masses `r` of total at most one, if
`stepBound Q F h s r ≤ D` for every finite set `F`, function `h` and constant `s`, then
`H(Q | R) ≤ D` for the measure `R` with masses `r`: the variational formula of `H` at bounded
functions, which are limits of step functions, and the constant off `F` tending to `-∞`. -/
lemma klIntegral_le_of_forall_stepBound_le (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    {r : 𝓧 → ℝ≥0∞} (hr : r ∈ subProbMasses 𝓧) {D : ℝ}
    (hD : ∀ F h s, stepBound Q F h s r ≤ D) :
    klIntegral Q (Measure.sum fun x ↦ r x • Measure.dirac x) ≤ D := by
  set R := Measure.sum fun x ↦ r x • Measure.dirac x
  have : IsFiniteMeasure R := ⟨(sum_smul_dirac_univ_le_one hr).trans_lt ENNReal.one_lt_top⟩
  have hr' (x : 𝓧) : (r x).toReal = R.real {x} := by
    rw [measureReal_def, Measure.sum_smul_dirac_singleton]
  rw [klIntegral_eq_iSup_integral_sub_integral_exp_add, probReal_univ]
  refine iSup₂_le fun f hf ↦ iSup_le fun ⟨M, hM⟩ ↦ EReal.coe_le_coe_iff.2 ?_
  have hfi := LMLExplore.integrable_of_abs_le hf hM Q
  have hefi := LMLExplore.integrable_exp_of_abs_le hf hM R
  -- let `F` grow
  have hs (s : ℝ) : ∫ x, f x ∂Q - ∫ x, Real.exp (f x) ∂R -
      Real.exp s * (1 - R.real Set.univ) + 1 ≤ D := by
    have hQ := hasSum_integral_countable (hfi.sub (integrable_const s))
    have hR := hasSum_integral_countable (hefi.sub (integrable_const (Real.exp s)))
    simp only [smul_eq_mul, Pi.sub_apply] at hQ hR
    rw [integral_sub hfi (integrable_const s), integral_const, probReal_univ, smul_eq_mul] at hQ
    rw [integral_sub hefi (integrable_const _), integral_const, smul_eq_mul] at hR
    have h := le_of_tendsto' (((tendsto_const_nhds (x := s)).add hQ).sub
      ((tendsto_const_nhds (x := Real.exp s)).add hR)) (b := D - 1) fun F ↦ by
        have := hD F f s
        simp only [stepBound, hr'] at this
        linarith
    linarith
  -- let `s` tend to `-∞`
  have htend := ((tendsto_const_nhds (x := ∫ x, f x ∂Q - ∫ x, Real.exp (f x) ∂R)).sub
    (Real.tendsto_exp_atBot.mul_const (1 - R.real Set.univ))).add_const 1
  simpa using le_of_tendsto' htend hs

/-- **The divergence is lower semicontinuous for the pointwise convergence of the masses.** On a
countable space with measurable singletons, `r ↦ H(Q | R)`, for the measure `R` with masses `r`
and `H = klIntegral`, is lower semicontinuous on the masses of total at most one: it is the
supremum of the continuous functions `stepBound Q F h s`. -/
lemma lowerSemicontinuousOn_klIntegral_sum_smul_dirac (Q : Measure 𝓧) [IsProbabilityMeasure Q] :
    LowerSemicontinuousOn
      (fun r ↦ (klIntegral Q (Measure.sum fun x ↦ r x • Measure.dirac x)).toENNReal)
      (subProbMasses 𝓧) := by
  intro r₀ hr₀ y hy
  -- a finite level `D` between `y` and the divergence at `r₀`
  obtain ⟨D, hyD, hD⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hy
  have hDreal : ((D : ℝ) : EReal).toENNReal = D := by simp
  -- a step function whose expression exceeds `D` at `r₀`
  obtain ⟨F, h, s, hFhs⟩ : ∃ F h s, (D : ℝ) < stepBound Q F h s r₀ := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    have hle := EReal.toENNReal_le_toENNReal (klIntegral_le_of_forall_stepBound_le Q hr₀ hcon)
    rw [hDreal] at hle
    exact hD.not_ge hle
  filter_upwards [(continuousOn_stepBound Q F h s r₀ hr₀).eventually (lt_mem_nhds hFhs),
    self_mem_nhdsWithin] with r hr hrK
  refine hyD.trans_le ?_
  rw [← hDreal]
  exact EReal.toENNReal_le_toENNReal
    ((EReal.coe_le_coe_iff.2 hr.le).trans (stepBound_le_klIntegral Q hrK F h s))

end DesignComplements

open DesignComplements

/-- **The minimum over the pointwise closure is attained** [DS26, Proposition 6.14]. On a
countable observation space with measurable singletons, for an instance `μ`, a nonempty set `Λ` of
instances and nonnegative weights `w`, some member of the pointwise closure `Λ^v` of `Λ` minimizes
`∑ a, w a H(μ a | ν a)` over `Λ^v`, with the divergence `H = klIntegral` and `0 * ∞ = 0`: the
infimum over `Λ^v` in `ProbabilityTheory.designRate_eq_iSup_iInf_sum_mul_klIntegral_of_countable`
is a minimum. The masses of the members of `Λ^v` form a compact set, on which the objective is lower
semicontinuous (`DesignComplements.lowerSemicontinuousOn_klIntegral_sum_smul_dirac`). -/
theorem exists_isMinOn_sum_mul_klIntegral_instancePointwiseClosure [Fintype α] [Countable 𝓧]
    [MeasurableSingletonClass 𝓧] (μ : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (μ a)]
    {Λ : Set (α → Measure 𝓧)} (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a))
    (hΛne : Λ.Nonempty) {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) :
    ∃ ν ∈ instancePointwiseClosure Λ,
      IsMinOn (fun ν ↦ ∑ a, (w a : EReal) * klIntegral (μ a) (ν a))
        (instancePointwiseClosure Λ) ν := by
  set M : (α → Measure 𝓧) → α → 𝓧 → ℝ≥0∞ := fun ν a x ↦ ν a {x}
  set K := closure (M '' Λ)
  -- the arms of the points of `K` are masses of total at most one
  have hK1 (m : α → 𝓧 → ℝ≥0∞) (hm : m ∈ K) (a : α) : m a ∈ subProbMasses 𝓧 := by
    have hcl : IsClosed {m : α → 𝓧 → ℝ≥0∞ | ∀ a, m a ∈ subProbMasses 𝓧} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun a ↦ isClosed_subProbMasses.preimage (continuous_apply a)
    refine closure_minimal ?_ hcl hm a
    rintro _ ⟨ν, hν, rfl⟩ a t
    have := hΛ ν hν a
    simp only [M]
    rw [sum_measure_singleton]
    exact prob_le_one
  -- the objective as a function of the masses, lower semicontinuous on `K`
  set f : (α → 𝓧 → ℝ≥0∞) → ℝ≥0∞ := fun m ↦ ∑ a, ENNReal.ofReal (w a) *
    (klIntegral (μ a) (Measure.sum fun x ↦ m a x • Measure.dirac x)).toENNReal
  have hf : LowerSemicontinuousOn f K := by
    refine lowerSemicontinuousOn_sum fun a _ ↦ ?_
    have h1 := (lowerSemicontinuousOn_klIntegral_sum_smul_dirac (μ a)).comp
      (continuous_apply a).continuousOn fun m hm ↦ hK1 m hm a
    exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuousOn h1
      fun x y hxy ↦ by dsimp only; gcongr
  obtain ⟨m₀, hm₀K, hm₀⟩ := hf.exists_isMinOn (hΛne.image M).closure isClosed_closure.isCompact
  set ν₀ : α → Measure 𝓧 := fun a ↦ Measure.sum fun x ↦ m₀ a x • Measure.dirac x
  have hMν₀ : M ν₀ = m₀ := funext₂ fun a x ↦ Measure.sum_smul_dirac_singleton
  have hν₀ : ν₀ ∈ instancePointwiseClosure Λ := by
    rw [mem_instancePointwiseClosure_iff]
    change M ν₀ ∈ K
    rwa [hMν₀]
  -- on `Λ^v`, the objective is the objective of the masses
  have hobj (ν : α → Measure 𝓧) (hν : ν ∈ instancePointwiseClosure Λ) :
      ∑ a, (w a : EReal) * klIntegral (μ a) (ν a) = (f (M ν) : EReal) := by
    have hmass (a : α) : ν a Set.univ ≤ 1 := measure_univ_le_of_mem_instancePointwiseClosure
      (fun ν' hν' ↦ (hΛ ν' hν' a).measure_univ.le) hν
    have hνM (a : α) : (Measure.sum fun x ↦ M ν a x • Measure.dirac x) = ν a :=
      Measure.sum_smul_dirac (ν a)
    simp only [f, hνM]
    rw [EReal.coe_ennreal_finsetSum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have : IsFiniteMeasure (ν a) := ⟨(hmass a).trans_lt ENNReal.one_lt_top⟩
    rw [EReal.coe_ennreal_mul, EReal.coe_toENNReal (klIntegral_nonneg
      ((hmass a).trans_eq measure_univ.symm)), EReal.coe_ennreal_ofReal, max_eq_left (hw a)]
  refine ⟨ν₀, hν₀, isMinOn_iff.2 fun ν hν ↦ ?_⟩
  rw [hobj ν hν, hobj ν₀ hν₀, hMν₀, EReal.coe_ennreal_le_coe_ennreal_iff]
  exact isMinOn_iff.1 hm₀ (M ν) (mem_instancePointwiseClosure_iff.1 hν)

end BanditRate
