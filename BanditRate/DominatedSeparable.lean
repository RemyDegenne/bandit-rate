/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import BanditRate.UniversalExamples
public import LMLExplore.EValues.BipolarRate.AttainsRate
public import LMLExplore.EValues.EProcess.LevelStoppingTime
public import LMLExplore.MeasureTheory.Measure.TotalVariation.Separable
import LMLExplore.EValues.BipolarRate.AlmostSure
import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic
import LMLExplore.Probability.ProductMeasure

/-!
# Domination and separability in total variation

On any measurable space, a set of probability measures that is separable in total variation is
dominated by one probability measure
(`MeasureTheory.IsTVSeparable.exists_isProbabilityMeasure_absolutelyContinuous`), and on a
countably generated space the finite measures dominated by an s-finite measure form a separable
set (`MeasureTheory.isTVSeparable_setOf_absolutelyContinuous`). So on a countably generated space
the two conditions describe the same classes of alternatives. Both results are in
`LMLExplore.MeasureTheory.Measure.TotalVariation.Separable` since LMLExplore's pull request #699,
where separability is stated with Mathlib's `etvDist`, the total variation distance in `ℝ≥0∞`.

On other spaces domination does not give the conclusion of
`ProbabilityTheory.exists_isEProcess_ae_tendsto_log_div_bipolarRate`. This file gives the example
of the paper [DS26, Counterexample A.1], which LMLExplore does not have. Let `I` be
an uncountable set, the observations be points of `{0, 1}^I` (here `I → Bool`) with the product
σ-algebra, the null be the law `fairBits I` of independent fair bits, and the alternatives be the
laws `bitLaw i`, `i ∈ I`, of density `2 * 𝟙{x i = true}` with respect to it.

* Each alternative has the rate `log 2`, its relative entropy to the null
  (`BanditRate.klDiv_bitLaw_fairBits`), and two of them are at total variation distance `1`
  (`BanditRate.tvDist_bitLaw`, Mathlib's `tvDist`, twice the paper's), so the class is not
  separable (`BanditRate.not_isTVSeparable_range_bitLaw`).
* A measurable set of observations depends on countably many coordinates
  (`MeasureTheory.MeasurableSet.eq_preimage_restrict_countable`): for all `i` outside a countable
  set, it has the same probability under the i.i.d. laws of `bitLaw i` and of the null
  (`BanditRate.exists_countable_forall_notMem_infinitePi_bitLaw`), since two products of
  probability measures that agree on a set of coordinates give the same integral to the functions
  of these coordinates (`MeasureTheory.Measure.lintegral_infinitePi_congr_of_dependsOn`, for any
  set of coordinates since LMLExplore's pull request #700).
* Hence no e-process attains the rate on the class
  (`BanditRate.not_exists_isEProcess_attainsBipolarRate_bitLaw`, with LMLExplore's
  `ProbabilityTheory.AttainsBipolarRate`): under the null its growth is at most `0` almost surely,
  and so it is under all the alternatives but countably many. And no test of level `α < 1` has
  power one against all the alternatives
  (`BanditRate.not_exists_isLevelStoppingTime_forall_bitLaw`).

## Main definitions

* `BanditRate.fairBits I`: the law of independent fair bits indexed by `I`.
* `BanditRate.bitLaw i`: the law of independent bits in which the bit `i` is certainly `true`
  and the others are fair.

## Main statements

* `BanditRate.bitLaw_eq_withDensity`, `BanditRate.tvDist_bitLaw`,
  `BanditRate.not_isTVSeparable_range_bitLaw`,
  `BanditRate.not_exists_isEProcess_attainsBipolarRate_bitLaw`,
  `BanditRate.not_exists_isLevelStoppingTime_forall_bitLaw` [DS26, Counterexample A.1].

## References

* [DS26] R. Degenne, G. Serré, *The optimal rates of sequential testing and bandit
  identification*, 2026.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BanditRate

variable {I : Type*}

/-! ### Independent bits -/

/-- The law of independent fair bits indexed by `I`, on `I → Bool`. -/
noncomputable def fairBits (I : Type*) : Measure (I → Bool) :=
  Measure.infinitePi fun _ : I ↦ fairCoin

open Classical in
/-- The law of the bit `t` under `bitLaw i`: certainly `true` for `t = i`, fair otherwise. -/
noncomputable def bitMarginal (i t : I) : Measure Bool :=
  if t = i then Measure.dirac true else fairCoin

/-- The law of independent bits in which the bit `i` is certainly `true` and the others are fair:
the law of density `2 * 𝟙{x i = true}` with respect to `fairBits I` (`bitLaw_eq_withDensity`). -/
noncomputable def bitLaw (i : I) : Measure (I → Bool) :=
  Measure.infinitePi (bitMarginal i)

/-- The law of independent fair bits is a probability measure. -/
instance : IsProbabilityMeasure (fairBits I) := by
  unfold fairBits
  infer_instance

/-- The law of a bit under `bitLaw i` is a probability measure. -/
instance (i t : I) : IsProbabilityMeasure (bitMarginal i t) := by
  unfold bitMarginal fairCoin
  split_ifs <;> infer_instance

/-- The law `bitLaw i` is a probability measure. -/
instance (i : I) : IsProbabilityMeasure (bitLaw i) := by
  unfold bitLaw
  infer_instance

/-- The bit `i` of `bitLaw i` is certainly `true`. -/
lemma bitMarginal_self (i : I) : bitMarginal i i = Measure.dirac true := by
  simp [bitMarginal]

/-- The bits other than `i` of `bitLaw i` are fair. -/
lemma bitMarginal_of_ne {i t : I} (h : t ≠ i) : bitMarginal i t = fairCoin := by
  simp [bitMarginal, h]

/-- The law of the bit `t` under `bitLaw i`. -/
lemma bitLaw_coord (i t : I) (b : Bool) : bitLaw i {x | x t = b} = bitMarginal i t {b} :=
  (measurePreserving_eval_infinitePi (bitMarginal i) t).measure_preimage
    (measurableSet_singleton b).nullMeasurableSet

/-- The set where the bit `t` is `b` is measurable. -/
lemma measurableSet_bit_eq (t : I) (b : Bool) : MeasurableSet {x : I → Bool | x t = b} :=
  measurableSet_eq_fun (measurable_pi_apply t) measurable_const

/-- The cylinder `{x i = true} ∩ pi s t` is a box over `insert i s`. -/
lemma setOf_bit_eq_true_inter_pi [DecidableEq I] (i : I) (s : Finset I) (t : I → Set Bool) :
    {x : I → Bool | x i = true} ∩ Set.pi (s : Set I) t =
      Set.pi ((insert i s : Finset I) : Set I)
        (Function.update t i (if i ∈ s then t i ∩ {true} else {true})) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_insert,
    Set.mem_insert_iff, Finset.mem_coe]
  constructor
  · rintro ⟨hx, hxs⟩ j (rfl | hj)
    · rw [Function.update_self]
      split_ifs with h
      · exact ⟨hxs _ h, hx⟩
      · exact hx
    · by_cases hji : j = i
      · subst hji
        rw [Function.update_self, ite_eq_left hj]
        exact ⟨hxs _ hj, hx⟩
      · rw [Function.update_of_ne hji]
        exact hxs j hj
  · intro h
    have hi' := h i (Or.inl rfl)
    rw [Function.update_self] at hi'
    refine ⟨?_, fun j hj ↦ ?_⟩
    · split_ifs at hi' with h'
      · exact hi'.2
      · exact hi'
    · by_cases hji : j = i
      · subst hji
        rw [ite_eq_left hj] at hi'
        exact hi'.1
      · have := h j (Or.inr hj)
        rwa [Function.update_of_ne hji] at this

/-- **`bitLaw i` has the density `2 * 𝟙{x i = true}` with respect to the fair bits**, the
definition of the paper. -/
theorem bitLaw_eq_withDensity (i : I) :
    bitLaw i = (fairBits I).withDensity fun x ↦ if x i then 2 else 0 := by
  classical
  refine (Measure.eq_infinitePi _ fun s t ht ↦ ?_).symm
  have hpi : MeasurableSet (Set.pi (s : Set I) t) :=
    MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i
  have hf : (fun x : I → Bool ↦ if x i then (2 : ℝ≥0∞) else 0) =
      {x | x i = true}.indicator (fun _ ↦ 2) := by
    ext x; by_cases h : x i <;> simp [h]
  rw [withDensity_apply _ hpi, hf, lintegral_indicator_const (measurableSet_bit_eq i true),
    Measure.restrict_apply (measurableSet_bit_eq i true), setOf_bit_eq_true_inter_pi, fairBits,
    Measure.infinitePi_pi _ fun i _ ↦ (Set.toFinite _).measurableSet]
  have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  by_cases his : i ∈ s
  · rw [Finset.insert_eq_of_mem his, ← Finset.mul_prod_erase s _ his,
      ← Finset.mul_prod_erase s (fun j ↦ bitMarginal i j (t j)) his]
    have h1 : ∏ j ∈ s.erase i, fairCoin (Function.update t i
        (if i ∈ s then t i ∩ {true} else {true}) j) =
        ∏ j ∈ s.erase i, bitMarginal i j (t j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [bitMarginal_of_ne (Finset.ne_of_mem_erase hj),
          Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [h1, ← mul_assoc]
    congr 1
    rw [Function.update_self, ite_eq_left his, bitMarginal_self]
    by_cases hti : true ∈ t i
    · rw [inter_eq_right.2 (singleton_subset_iff.2 hti), fairCoin_singleton, h2,
        Measure.dirac_apply_of_mem hti]
    · rw [inter_singleton_eq_empty.2 hti, measure_empty, mul_zero,
        Measure.dirac_apply' _ (Set.toFinite _).measurableSet, indicator_of_notMem hti]
  · rw [Finset.prod_insert his, Function.update_self, ite_eq_right his, fairCoin_singleton,
      ← mul_assoc, h2, one_mul]
    exact Finset.prod_congr rfl fun j hj ↦ by
      have : j ≠ i := fun h ↦ his (h ▸ hj)
      rw [Function.update_of_ne this, bitMarginal_of_ne this]

/-- The class is dominated by the fair bits. -/
lemma bitLaw_absolutelyContinuous (i : I) : bitLaw i ≪ fairBits I := by
  rw [bitLaw_eq_withDensity i]
  exact withDensity_absolutelyContinuous _ _

/-- Under `bitLaw i`, the bit `i` is `true` almost surely. -/
lemma ae_bitLaw_eq_true (i : I) : ∀ᵐ x ∂bitLaw i, x i = true := by
  rw [ae_iff]
  have : {x : I → Bool | ¬ x i = true} = {x | x i = false} := by ext; simp
  rw [this, bitLaw_coord, bitMarginal_self, Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp

/-- The relative entropy from `bitLaw i` to the fair bits is `log 2`: the density is `2` almost
surely under `bitLaw i`. -/
lemma klDiv_bitLaw_fairBits (i : I) :
    klDiv (bitLaw i) (fairBits I) = ENNReal.ofReal (Real.log 2) := by
  have hfm : Measurable fun x : I → Bool ↦ if x i then (2 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurableSet_bit_eq i true) measurable_const measurable_const
  have hac := bitLaw_absolutelyContinuous i
  have hllr : llr (bitLaw i) (fairBits I) =ᵐ[bitLaw i] fun _ ↦ Real.log 2 := by
    have h1 : (bitLaw i).rnDeriv (fairBits I) =ᵐ[bitLaw i]
        fun x : I → Bool ↦ if x i then (2 : ℝ≥0∞) else 0 := by
      refine hac.ae_le ?_
      rw [bitLaw_eq_withDensity i]
      exact Measure.rnDeriv_withDensity _ hfm
    filter_upwards [h1, ae_bitLaw_eq_true i] with x hx hx2
    simp [llr, hx, hx2]
  have hint : Integrable (llr (bitLaw i) (fairBits I)) (bitLaw i) :=
    (integrable_const (Real.log 2)).congr hllr.symm
  rw [klDiv_of_ac_of_integrable hac hint, integral_congr_ae hllr]
  simp

/-- The fair bits have rate `0` against themselves. -/
lemma bipolarRate_fairBits : bipolarRate (fairBits I) {fairBits I} = 0 := by
  rw [bipolarRate_singleton, klDiv_self]
  simp

/-! ### Distances -/

/-- The mass of a measurable set under `bitLaw i`: twice that of its part where the bit `i` is
`true`, under the fair bits. -/
lemma bitLaw_apply (i : I) {s : Set (I → Bool)} (hs : MeasurableSet s) :
    bitLaw i s = 2 * fairBits I ({x | x i = true} ∩ s) := by
  have hf : (fun x : I → Bool ↦ if x i then (2 : ℝ≥0∞) else 0) =
      {x | x i = true}.indicator (fun _ ↦ 2) := by
    ext x; by_cases h : x i <;> simp [h]
  rw [bitLaw_eq_withDensity, withDensity_apply _ hs, hf,
    lintegral_indicator_const (measurableSet_bit_eq i true),
    Measure.restrict_apply (measurableSet_bit_eq i true)]

/-- Two distinct bits of the fair bits take the values `true` and `false` with probability
`1/4`. -/
lemma fairBits_bit_eq_true_inter_bit_eq_false {i j : I} (hij : i ≠ j) :
    fairBits I ({x | x i = true} ∩ {x | x j = false}) = 2⁻¹ * 2⁻¹ := by
  classical
  have hset : {x : I → Bool | x i = true} ∩ {x | x j = false} =
      Set.pi (({i, j} : Finset I) : Set I) (Function.update (fun _ ↦ {false}) i {true}) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_insert,
      Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, Function.update_self, Function.update_of_ne hij.symm]
  rw [hset, fairBits, Measure.infinitePi_pi _ fun _ _ ↦ (Set.toFinite _).measurableSet,
    Finset.prod_pair hij, Function.update_self, Function.update_of_ne hij.symm,
    fairCoin_singleton, fairCoin_singleton]

/-- **Two alternatives are at total variation distance `1`**, Mathlib's `tvDist`, which is twice
the paper's distance `1/2` [DS26, Counterexample A.1]. The event `{x i = true}` has
probability `1` under `bitLaw i` and `1/2` under `bitLaw j`, and no event does better. -/
theorem tvDist_bitLaw {i j : I} (hij : i ≠ j) : tvDist (bitLaw i) (bitLaw j) = 1 := by
  have huniv : bitLaw i Set.univ = bitLaw j Set.univ := by simp
  refine le_antisymm ?_ ?_
  · -- every event has at most `1/2` more probability under `bitLaw i`
    have h := tvDist_le_two_mul_of_forall_measureReal_le_add huniv (c := 2⁻¹) fun s hs ↦ ?_
    · simpa using h
    have hle : bitLaw i s ≤ bitLaw j s + 2⁻¹ := by
      rw [bitLaw_apply i hs, bitLaw_apply j hs]
      have hsub : {x : I → Bool | x i = true} ∩ s ⊆
          ({x | x j = true} ∩ s) ∪ ({x | x i = true} ∩ {x | x j = false}) := by
        rintro x ⟨hxi, hxs⟩
        cases hxj : x j
        · exact Or.inr ⟨hxi, hxj⟩
        · exact Or.inl ⟨hxj, hxs⟩
      calc 2 * fairBits I ({x | x i = true} ∩ s)
          ≤ 2 * (fairBits I ({x | x j = true} ∩ s) +
              fairBits I ({x | x i = true} ∩ {x | x j = false})) :=
            by gcongr; exact (measure_mono hsub).trans (measure_union_le _ _)
        _ = 2 * fairBits I ({x | x j = true} ∩ s) + 2⁻¹ := by
            rw [mul_add, fairBits_bit_eq_true_inter_bit_eq_false hij, ← mul_assoc,
              ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2⁻¹),
      ← ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top]
    refine ENNReal.toReal_mono (by finiteness) (hle.trans_eq ?_)
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  · -- the event where the bit `i` is `true`
    have h := abs_measureReal_sub_measureReal_le_tvDist_div_two huniv (measurableSet_bit_eq i true)
    have h1 : (bitLaw i).real {x | x i = true} = 1 := by
      rw [measureReal_def, bitLaw_coord, bitMarginal_self,
        Measure.dirac_apply_of_mem (Set.mem_singleton true), ENNReal.toReal_one]
    have h2 : (bitLaw j).real {x | x i = true} = 2⁻¹ := by
      rw [measureReal_def, bitLaw_coord, bitMarginal_of_ne hij, fairCoin_singleton,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    rw [h1, h2] at h
    norm_num at h
    linarith

/-- **The class is not separable** in total variation when `I` is uncountable [DS26, Counterexample
A.1], in the sense of LMLExplore's `MeasureTheory.IsTVSeparable`: a countable subset that is dense
in it would give each alternative a member at distance less than `1/2`, a different one for each
alternative. -/
theorem not_isTVSeparable_range_bitLaw [Uncountable I] :
    ¬ IsTVSeparable (Set.range (bitLaw (I := I))) := by
  rw [isTVSeparable_iff]
  rintro ⟨D, hD, hDc, hdense⟩
  choose R hRD hR using fun i : I ↦ hdense (bitLaw i) ⟨i, rfl⟩ 2⁻¹ (by simp)
  have : Countable D := hDc.to_subtype
  refine not_countable (α := I) (Function.Injective.countable (f := fun i ↦ (⟨R i, hRD i⟩ : D))
    fun i j hij ↦ by_contra fun hne ↦ ?_)
  have hRij : R i = R j := congrArg Subtype.val hij
  have hj := hR j
  rw [etvDist_comm, ← hRij] at hj
  have hlt := (etvDist_triangle (bitLaw i) (R i) (bitLaw j)).trans_lt
    (ENNReal.add_lt_add (hR i) hj)
  rw [← ofReal_tvDist, tvDist_bitLaw hne, ENNReal.ofReal_one, ENNReal.inv_two_add_inv_two] at hlt
  exact lt_irrefl _ hlt

/-! ### Events of the observations -/

/-- **An event of the observations has the same probability under all the alternatives but
countably many and under the null.** It depends on countably many coordinates `(n, t)` of the
sequence of observations (`MeasureTheory.MeasurableSet.eq_preimage_restrict_countable`), and the
i.i.d. laws of `bitLaw i` and of the fair bits agree on the coordinates `(n, t)` with `t ≠ i`. -/
lemma exists_countable_forall_notMem_infinitePi_bitLaw {A : Set (ℕ → I → Bool)}
    (hA : MeasurableSet A) :
    ∃ T : Set I, T.Countable ∧ ∀ i ∉ T,
      Measure.infinitePi (fun _ : ℕ ↦ bitLaw i) A =
        Measure.infinitePi (fun _ : ℕ ↦ fairBits I) A := by
  -- the event as a set of `ℕ × I → Bool`
  set e := MeasurableEquiv.curry ℕ I Bool
  have hA' : MeasurableSet (e ⁻¹' A) := e.measurable hA
  obtain ⟨T', t, hT', ht⟩ := hA'.eq_preimage_restrict_countable
  refine ⟨Prod.snd '' T', hT'.image _, fun i hi ↦ ?_⟩
  have hcurry (μ : I → Measure Bool) [∀ t, IsProbabilityMeasure (μ t)] :
      Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi μ) A =
        Measure.infinitePi (fun p : ℕ × I ↦ μ p.2) (e ⁻¹' A) := by
    rw [← Measure.infinitePi_map_curry (fun (_ : ℕ) (t : I) ↦ μ t),
      Measure.map_apply e.measurable hA]
  rw [bitLaw, fairBits, hcurry, hcurry, ← lintegral_indicator_one hA',
    ← lintegral_indicator_one hA']
  refine Measure.lintegral_infinitePi_congr_of_dependsOn (s := T') (fun p hp ↦ ?_)
    (measurable_one.indicator hA') fun x y hxy ↦ ?_
  · exact bitMarginal_of_ne fun h ↦ hi ⟨p, hp, h⟩
  · rw [ht]
    exact congrArg (t.indicator 1) (funext fun p ↦ hxy p p.property)

/-! ### No e-process attains the rate, and no test has power one -/

/-- **No e-process attains the rate on the class** when `I` is uncountable [DS26, Counterexample
A.1], although the class is dominated by the fair bits. Under the null, an e-process grows at most
at the rate `0` of the null against itself
(`ProbabilityTheory.IsEProcess.ae_limsup_log_div_le_bipolarRate`). A measurable set of measure zero
contains the paths where it grows faster, and it has measure zero under the i.i.d. laws of all the
alternatives but countably many; at such an alternative the e-process does not grow at the rate
`log 2`. -/
theorem not_exists_isEProcess_attainsBipolarRate_bitLaw [Uncountable I] :
    ¬ ∃ E : ℕ → (ℕ → I → Bool) → ℝ≥0∞,
      IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ I → Bool)) (iidNull {fairBits I}) ∧
        AttainsBipolarRate E {fairBits I} (Set.range (bitLaw (I := I))) := by
  rintro ⟨E, hE, hatt⟩
  have hnull : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ fairBits I),
      limsup (fun n : ℕ ↦ ENNReal.log (E n ω) / (n : EReal)) atTop ≤ 0 := by
    have := hE.ae_limsup_log_div_le_bipolarRate (fairBits I)
      (fun P hP ↦ by rw [Set.mem_singleton_iff.1 hP]; infer_instance)
    simpa [bipolarRate_fairBits] using this
  -- a measurable null set that contains the paths of positive growth
  set N := {ω : ℕ → I → Bool | ¬ limsup (fun n : ℕ ↦ ENNReal.log (E n ω) / (n : EReal)) atTop ≤ 0}
  set M := toMeasurable (Measure.infinitePi fun _ : ℕ ↦ fairBits I) N
  have hM0 : Measure.infinitePi (fun _ : ℕ ↦ fairBits I) M = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.1 hnull
  obtain ⟨T, hT, hTM⟩ := exists_countable_forall_notMem_infinitePi_bitLaw
    (measurableSet_toMeasurable _ N)
  obtain ⟨i, hi⟩ := (ne_univ_iff_exists_notMem T).1 fun h ↦ not_countable_univ (h ▸ hT)
  have hMi : Measure.infinitePi (fun _ : ℕ ↦ bitLaw i) M = 0 := by rw [hTM i hi, hM0]
  have hgood : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ bitLaw i),
      limsup (fun n : ℕ ↦ ENNReal.log (E n ω) / (n : EReal)) atTop ≤ 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) hMi
    exact subset_toMeasurable _ N hω
  have hlim := hatt.ae_tendsto (bitLaw i) ⟨i, rfl⟩
  rw [bipolarRate_singleton, klDiv_bitLaw_fairBits, EReal.coe_ennreal_ofReal,
    max_eq_left (Real.log_nonneg one_le_two)] at hlim
  obtain ⟨ω, hω1, hω2⟩ := (hgood.and hlim).exists
  rw [hω2.limsup_eq] at hω1
  have : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  exact absurd hω1 (not_le.2 (EReal.coe_pos.2 this))

/-- **No test of level `α < 1` has power one against all the alternatives** when `I` is
uncountable [DS26, Counterexample A.1]: the event that the test stops has the same
probability, at most `α`, under the null and under the i.i.d. laws of all the alternatives but
countably many. -/
theorem not_exists_isLevelStoppingTime_forall_bitLaw [Uncountable I] {α : ℝ≥0∞} (hα : α < 1) :
    ¬ ∃ τ : (ℕ → I → Bool) → WithTop ℕ,
      IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ I → Bool)) (iidNull {fairBits I})
        α ∧ ∀ i, Measure.infinitePi (fun _ : ℕ ↦ bitLaw i) {ω | τ ω < ⊤} = 1 := by
  rintro ⟨τ, hτ, hpow⟩
  have hB : MeasurableSet {ω : ℕ → I → Bool | τ ω < ⊤} :=
    hτ.isStoppingTime.measurable' measurableSet_Iio
  obtain ⟨T, hT, hTB⟩ := exists_countable_forall_notMem_infinitePi_bitLaw hB
  obtain ⟨i, hi⟩ := (ne_univ_iff_exists_notMem T).1 fun h ↦ not_countable_univ (h ▸ hT)
  have hlevel := hτ.measure_lt_top_le _ (mem_iidNull.2 ⟨fairBits I, rfl, rfl⟩)
  rw [← hTB i hi, hpow i] at hlevel
  exact absurd (hlevel.trans_lt hα) (lt_irrefl 1)

end BanditRate
