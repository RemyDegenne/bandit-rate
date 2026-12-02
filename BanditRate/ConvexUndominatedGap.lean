/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# An undominated convex null

On `[0, 1]` (Mathlib's `unitInterval`), let `Q` be the Lebesgue measure `volume` and let the null
be the convex hull `halfDiracNull` of the laws `halfDirac x = ½ (Q + δ_x)`, `x ∈ [0, 1]`
[DS26, Counterexample 4.12 (3)]. No s-finite measure, in particular no σ-finite one, dominates it:
each law `halfDirac x` charges the point `x`, and an s-finite measure charges only countably many
points.

The null is the set of the mixtures of `Q` and of a law carried by a finite set, with weights `1/2`:
LMLExplore has its smallest relative entropy, `log 2`
(`ProbabilityTheory.klInf_finitelySupported_mixtures`), and its largest e-power, `0`
(`ProbabilityTheory.maxLogGrowth_finitelySupported_mixtures_eq_zero`). For a convex dominated null
with a member at finite relative entropy, the two are equal [Li99]: domination cannot be dropped
there.

## Main definitions

* `BanditRate.halfDirac x`: the law `½ (Q + δ_x)` on `[0, 1]`, for `Q` the Lebesgue measure.
* `BanditRate.halfDiracNull`: the convex hull of the laws `halfDirac x`.

## Main statements

* `BanditRate.not_forall_absolutelyContinuous_halfDiracNull`: the null is not dominated
  [DS26, Counterexample 4.12 (3)].

## References

* [Li99] J. Q. Li, *Estimation of mixture models*, PhD thesis, Yale University, 1999.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal unitInterval

namespace BanditRate

/-! ### The null -/

/-- The law `½ (Q + δ_x)` on `[0, 1]`, for `Q` the Lebesgue measure [DS26, Counterexample 4.12 (3)].
-/
noncomputable def halfDirac (x : I) : Measure I :=
  (2⁻¹ : ℝ≥0∞) • (volume + Measure.dirac x)

/-- The null of the counterexample: the convex hull of the laws `½ (Q + δ_x)`, `x ∈ [0, 1]`, for
`Q` the Lebesgue measure [DS26, Counterexample 4.12 (3)]. -/
noncomputable def halfDiracNull : Set (Measure I) :=
  convexHull ℝ≥0∞ (range halfDirac)

/-- Each law `½ (Q + δ_x)` belongs to the null. -/
lemma halfDirac_mem_halfDiracNull (x : I) : halfDirac x ∈ halfDiracNull :=
  subset_convexHull ℝ≥0∞ _ (mem_range_self x)

/-- The null is convex [DS26, Counterexample 4.12 (3)]. -/
theorem convex_halfDiracNull : Convex ℝ≥0∞ halfDiracNull :=
  convex_convexHull ℝ≥0∞ _

/-! ### The null is not dominated -/

/-- No s-finite measure dominates the null, in particular no σ-finite one: the law `½ (Q + δ_x)`
charges the point `x`, so a dominating measure charges every point of `[0, 1]`, while an s-finite
measure charges only countably many points [DS26, Counterexample 4.12 (3)]. -/
theorem not_forall_absolutelyContinuous_halfDiracNull (ρ : Measure I) [SFinite ρ] :
    ¬ ∀ P ∈ halfDiracNull, P ≪ ρ := by
  intro h
  have hpos (x : I) : 0 < ρ {x} := by
    refine pos_iff_ne_zero.2 fun h0 ↦ ?_
    have h_eq := h _ (halfDirac_mem_halfDiracNull x) h0
    simp [halfDirac] at h_eq
  have hc : (univ : Set I).Countable := by
    simpa [hpos] using Measure.countable_meas_pos_of_disjoint_iUnion (μ := ρ)
      (As := fun x : I ↦ ({x} : Set I)) measurableSet_singleton
      fun x y hxy ↦ disjoint_singleton.2 hxy
  simpa using hc.measure_zero (volume : Measure I)

end BanditRate
