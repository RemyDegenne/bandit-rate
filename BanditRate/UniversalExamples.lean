/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import BanditRate.UniversalExamplesAux
public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.KLInf
public import LMLExplore.EValues.Null.Basic
public import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Statlib.EValues.EVariable
public import Statlib.EValues.NumeraireExistence
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
import LMLExplore.InformationTheory.KullbackLeibler.Variational
import LMLExplore.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# A prior that charges every weak neighbourhood of the alternative and misses the rate

This file proves [DS26, Counterexample A.3]. An observation is a sequence of bits, an element of
`ℕ → Bool`, the alternative is the law `fairCoins` of independent fair bits, and the null is one
law `P` with `KL(fairCoins, P) < ∞`, so that the bipolar rate is `KL(fairCoins, P)`
(`ProbabilityTheory.bipolarRate_singleton`). The law `digitLaw k` has the density
`2 * 𝟙{x k = true}` with respect to `fairCoins`, and the prior `digitPrior` has the weights
`6 / (π² (k + 1)²)` on the laws `digitLaw k`. It charges every weak neighbourhood of `fairCoins`,
since `digitLaw k → fairCoins` weakly, but no Kullback–Leibler neighbourhood, since
`KL(fairCoins, digitLaw k) = ∞`. The numeraires of the `n`-sample null `{P ^ n}` under the
mixtures `∫ Q' ^ n digitPrior(dQ')` grow in expectation at most at the rate
`KL(fairCoins, P) - log 2`, below the bipolar rate.

## Main definitions

* `BanditRate.fairCoin`, `BanditRate.fairCoins`: the fair coin on `Bool`, and the law of
  independent fair bits on `ℕ → Bool`.
* `BanditRate.digitLaw k`: the law of the bits with bit `k` equal to `true` and the others fair.
* `BanditRate.digitPrior`: the prior of weights `6 / (π² (k + 1)²)` on the laws `digitLaw k`.

## Main statements

* `BanditRate.digitLaw_eq_withDensity`: the density of `digitLaw k` with respect to `fairCoins`.
* `BanditRate.tendsto_digitLaw_fairCoins`, `BanditRate.klDiv_fairCoins_digitLaw`,
  `BanditRate.limsup_eintegral_log_numeraire_digitPrior_div_le` [DS26, Counterexample A.3].

## Implementation notes

The bits are numbered from `0`, as in the paper, so `digitLaw k` is the paper's `Q_k`.

For `1/2 < s ≤ 1`, the expected logarithm of the numeraire after `n` observations, divided by `n`,
is at most `KL(fairCoins, P) + (1 - 1/s) log 2 + log (∑' k, w k ^ s) / (s n)`
(`eintegral_log_numeraire_digitPrior_div_le`), by Jensen's inequality on the `s`-th moment of the
density of the mixture. The bound of the paper follows as `n → ∞` and then `s → 1/2`.

## References

* [DS26] R. Degenne, G. Serré, *The optimal rates of sequential testing and bandit
  identification*, 2026.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BanditRate

/-! ### The laws of the bits -/

/-- The fair coin on `Bool`. -/
noncomputable def fairCoin : Measure Bool :=
  Ber(true, false, ⟨1 / ((2 : ℕ) : ℝ), by norm_num⟩)

/-- The law of independent fair digits, on `ℕ → Bool`: the image of Lebesgue measure on `[0, 1]`
by the binary expansion. -/
noncomputable def fairCoins : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ ↦ fairCoin

instance : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance

instance : IsProbabilityMeasure fairCoins := by
  unfold fairCoins
  infer_instance

/-- The law of the digit `i` under `digitLaw k`: certainly `true` for `i = k`, fair otherwise. -/
noncomputable def digitMarginal (k i : ℕ) : Measure Bool :=
  if i = k then Measure.dirac true else fairCoin

instance (k i : ℕ) : IsProbabilityMeasure (digitMarginal k i) := by
  unfold digitMarginal fairCoin
  split_ifs <;> infer_instance

/-- The law of independent digits in which the digit `k` is certainly `true` and the others are
fair: the law of density `2 * 𝟙{x k = true}` with respect to `fairCoins`
(`digitLaw_eq_withDensity`), the paper's `Q_k`. -/
noncomputable def digitLaw (k : ℕ) : Measure (ℕ → Bool) :=
  Measure.infinitePi (digitMarginal k)

instance (k : ℕ) : IsProbabilityMeasure (digitLaw k) := by
  unfold digitLaw
  infer_instance

/-- The fair coin gives mass `1/2` to each side. -/
lemma fairCoin_singleton (b : Bool) : fairCoin {b} = 2⁻¹ := by
  cases b
  · rw [fairCoin, bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _)
      (by simp) (by simp)]
    rw [← ENNReal.coe_inv_two, ENNReal.coe_inj, ← NNReal.coe_inj]
    simp [unitInterval.toNNReal]; norm_num; rfl
  · rw [fairCoin, bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _)
      (by simp) (by simp)]
    rw [← ENNReal.coe_inv_two, ENNReal.coe_inj, ← NNReal.coe_inj]
    simp [unitInterval.toNNReal]; rfl

/-- The digit `k` of `digitLaw k` is certainly `true`. -/
lemma digitMarginal_self (k : ℕ) : digitMarginal k k = Measure.dirac true := by
  simp [digitMarginal]

/-- The digits other than `k` of `digitLaw k` are fair. -/
lemma digitMarginal_of_ne {k i : ℕ} (h : i ≠ k) : digitMarginal k i = fairCoin := by
  simp [digitMarginal, h]

/-- The cylinder `{x k = true} ∩ pi s t` is a box over `insert k s`. -/
lemma setOf_eq_true_inter_pi (k : ℕ) (s : Finset ℕ) (t : ℕ → Set Bool) :
    {x : ℕ → Bool | x k = true} ∩ Set.pi (s : Set ℕ) t =
      Set.pi ((insert k s : Finset ℕ) : Set ℕ)
        (Function.update t k (if k ∈ s then t k ∩ {true} else {true})) := by
  classical
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_insert,
    Set.mem_insert_iff, Finset.mem_coe]
  constructor
  · rintro ⟨hx, hxs⟩ i (rfl | hi)
    · rw [Function.update_self]
      split_ifs with h
      · exact ⟨hxs _ h, hx⟩
      · exact hx
    · by_cases hik : i = k
      · subst hik
        rw [Function.update_self, ite_eq_left hi]
        exact ⟨hxs _ hi, hx⟩
      · rw [Function.update_of_ne hik]
        exact hxs i hi
  · intro h
    have hk' := h k (Or.inl rfl)
    rw [Function.update_self] at hk'
    refine ⟨?_, fun i hi ↦ ?_⟩
    · split_ifs at hk' with h'
      · exact hk'.2
      · exact hk'
    · by_cases hik : i = k
      · subst hik
        rw [ite_eq_left hi] at hk'
        exact hk'.1
      · have := h i (Or.inr hi)
        rwa [Function.update_of_ne hik] at this

/-- `digitLaw k` has the density `2 * 𝟙{x k = true}` with respect to `fairCoins`: the paper's
definition of `Q_k` [DS26, Counterexample A.3]. -/
theorem digitLaw_eq_withDensity (k : ℕ) :
    digitLaw k = fairCoins.withDensity fun x ↦ if x k then 2 else 0 := by
  classical
  refine (Measure.eq_infinitePi _ fun s t ht ↦ ?_).symm
  have hpi : MeasurableSet (Set.pi (s : Set ℕ) t) :=
    MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i
  have hk : MeasurableSet {x : ℕ → Bool | x k = true} :=
    measurableSet_eq_fun (measurable_pi_apply k) measurable_const
  have hf : (fun x : ℕ → Bool ↦ if x k then (2 : ℝ≥0∞) else 0) =
      {x | x k = true}.indicator (fun _ ↦ 2) := by
    ext x; by_cases h : x k <;> simp [h]
  rw [withDensity_apply _ hpi, hf, lintegral_indicator_const hk, Measure.restrict_apply hk,
    setOf_eq_true_inter_pi, fairCoins,
    Measure.infinitePi_pi _ fun i _ ↦ (Set.toFinite _).measurableSet]
  have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  by_cases hks : k ∈ s
  · rw [Finset.insert_eq_of_mem hks, ← Finset.mul_prod_erase s _ hks,
      ← Finset.mul_prod_erase s (fun i ↦ digitMarginal k i (t i)) hks]
    have h1 : ∏ i ∈ s.erase k, fairCoin (Function.update t k
        (if k ∈ s then t k ∩ {true} else {true}) i) =
        ∏ i ∈ s.erase k, digitMarginal k i (t i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [digitMarginal_of_ne (Finset.ne_of_mem_erase hi),
          Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [h1, ← mul_assoc]
    congr 1
    rw [Function.update_self, ite_eq_left hks, digitMarginal_self]
    by_cases htk : true ∈ t k
    · rw [inter_eq_right.2 (singleton_subset_iff.2 htk), fairCoin_singleton, h2,
        Measure.dirac_apply_of_mem htk]
    · rw [inter_singleton_eq_empty.2 htk, measure_empty, mul_zero,
        Measure.dirac_apply' _ (Set.toFinite _).measurableSet, indicator_of_notMem htk]
  · rw [Finset.prod_insert hks, Function.update_self, ite_eq_right hks, fairCoin_singleton,
      ← mul_assoc, h2, one_mul]
    exact Finset.prod_congr rfl fun i hi ↦ by
      have : i ≠ k := fun h ↦ hks (h ▸ hi)
      rw [Function.update_of_ne this, digitMarginal_of_ne this]

/-- The law of the digit `j` under `digitLaw k`. -/
lemma digitLaw_coord (k j : ℕ) (b : Bool) :
    digitLaw k {x | x j = b} = digitMarginal k j {b} :=
  (measurePreserving_eval_infinitePi (digitMarginal k) j).measure_preimage
    (measurableSet_singleton b).nullMeasurableSet

/-- Each digit of the fair digits is fair. -/
lemma fairCoins_coord (j : ℕ) (b : Bool) : fairCoins {x | x j = b} = 2⁻¹ := by
  rw [← fairCoin_singleton b]
  exact (measurePreserving_eval_infinitePi (fun _ ↦ fairCoin) j).measure_preimage
    (measurableSet_singleton b).nullMeasurableSet

/-- The `n`-fold product of `digitLaw k` has density `∏ i, 2 * 𝟙{x i k = true}` with respect to
the `n`-fold product of the fair digits. -/
lemma pi_digitLaw_eq_withDensity (n k : ℕ) :
    Measure.pi (fun _ : Fin n ↦ digitLaw k) = (Measure.pi fun _ : Fin n ↦ fairCoins).withDensity
      fun x ↦ ∏ i, if x i k then (2 : ℝ≥0∞) else 0 := by
  have hf : Measurable fun x : ℕ → Bool ↦ if x k then (2 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurableSet_eq_fun (measurable_pi_apply k) measurable_const)
      measurable_const measurable_const
  have : IsProbabilityMeasure (fairCoins.withDensity fun x ↦ if x k then (2 : ℝ≥0∞) else 0) := by
    rw [← digitLaw_eq_withDensity]; infer_instance
  simp_rw [digitLaw_eq_withDensity k]
  exact TauCeti.pi_withDensity _ fun _ ↦ hf

/-! ### Weak support is not enough -/

/-- The prior with weights `6 / (π² (k + 1)²)`, summing to `1`, on the digit laws `digitLaw k`. -/
noncomputable def digitPrior : Measure (Measure (ℕ → Bool)) :=
  Measure.sum fun k : ℕ ↦
    ENNReal.ofReal (((6 : ℕ) : ℝ) / (Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2)) •
      Measure.dirac (digitLaw k)

/-- **The digit laws converge weakly to the fair bits** [DS26, Counterexample A.3]: for the
product topology of `ℕ → Bool`, `digitLaw k → fairCoins` in `ProbabilityMeasure (ℕ → Bool)`, so
the prior `digitPrior` charges every weak neighbourhood of `fairCoins`. -/
theorem tendsto_digitLaw_fairCoins :
    Tendsto (β := ProbabilityMeasure (ℕ → Bool)) (fun k ↦ ⟨digitLaw k, inferInstance⟩) atTop
      (𝓝 ⟨fairCoins, inferInstance⟩) := by
  refine tendsto_of_forall_isOpen_le_liminf_nat' fun G hG ↦ ?_
  change fairCoins G ≤ liminf (fun k ↦ digitLaw k G) atTop
  -- the points whose first `K` digits force membership in `G`
  set GK : ℕ → Set (ℕ → Bool) := fun K ↦ {y | ∀ z : ℕ → Bool, (∀ i < K, z i = y i) → z ∈ G}
    with hGK
  have hGK_mono : Monotone GK := fun K K' hKK' y hy z hz ↦
    hy z fun i hi ↦ hz i (lt_of_lt_of_le hi hKK')
  have hGK_union : ⋃ K, GK K = G := by
    refine subset_antisymm (iUnion_subset fun K y hy ↦ hy y fun _ _ ↦ rfl) fun y hy ↦ ?_
    obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.1 hG y hy
    refine mem_iUnion.2 ⟨I.sup id + 1, fun z hz ↦ hIu fun i hi ↦ ?_⟩
    rw [hz i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))]
    exact (hu i hi).2
  have hGK_eq (K : ℕ) :
      GK K = (Finset.range K).restrict ⁻¹' ((Finset.range K).restrict '' GK K) := by
    refine subset_antisymm (fun y hy ↦ ⟨y, hy, rfl⟩) ?_
    rintro y ⟨y', hy', hyy'⟩ z hz
    refine hy' z fun i hi ↦ ?_
    rw [hz i hi]
    exact (congrFun hyy' ⟨i, Finset.mem_range.2 hi⟩).symm
  have hA (K : ℕ) : MeasurableSet ((Finset.range K).restrict '' GK K) :=
    (Set.toFinite _).measurableSet
  have hagree (K k : ℕ) (hk : K ≤ k) : digitLaw k (GK K) = fairCoins (GK K) := by
    rw [hGK_eq K, ← Measure.map_apply (Finset.measurable_restrict _) (hA K),
      ← Measure.map_apply (Finset.measurable_restrict _) (hA K), digitLaw, fairCoins,
      Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
    congr 2
    funext i
    exact digitMarginal_of_ne fun h ↦ by
      have := Finset.mem_range.1 i.property
      omega
  calc fairCoins G = ⨆ K, fairCoins (GK K) := by rw [← hGK_union, hGK_mono.measure_iUnion]
  _ ≤ liminf (fun k ↦ digitLaw k G) atTop := iSup_le fun K ↦
    le_liminf_of_le (by isBoundedDefault) (eventually_atTop.2 ⟨K, fun k hk ↦ by
      rw [← hagree K k hk]
      exact measure_mono (by rw [← hGK_union]; exact subset_iUnion GK K)⟩)

/-- **The fair bits are at infinite relative entropy from every digit law** [DS26, Counterexample
A.3]: `digitLaw k` gives mass `0` to the digit `k` equal to `false`. So `digitPrior` charges no
Kullback–Leibler neighbourhood of `fairCoins`. -/
theorem klDiv_fairCoins_digitLaw (k : ℕ) : klDiv fairCoins (digitLaw k) = ⊤ := by
  refine klDiv_of_not_ac fun hac ↦ ?_
  have h0 : digitLaw k {x | x k = false} = 0 := by
    rw [digitLaw_coord, digitMarginal_self, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  have := hac h0
  rw [fairCoins_coord] at this
  simp at this

lemma digitPrior_eq :
    digitPrior = Measure.sum fun k : ℕ ↦ digitPriorWeight k • Measure.dirac (digitLaw k) :=
  rfl

/-- The density `∏ i, 2 * 𝟙{x i k}` of `n` observations of `digitLaw k` is measurable. -/
lemma measurable_prod_digitDensity (n k : ℕ) :
    Measurable fun x : Fin n → ℕ → Bool ↦ ∏ i, if x i k then (2 : ℝ≥0∞) else 0 :=
  Finset.measurable_prod _ fun i _ ↦ Measurable.ite
    (measurableSet_eq_fun ((measurable_pi_apply k).comp (measurable_pi_apply i)) measurable_const)
    measurable_const measurable_const

lemma measurableSet_forall_digit_eq_true (n k : ℕ) :
    MeasurableSet {x : Fin n → ℕ → Bool | ∀ i, x i k = true} := by
  have : {x : Fin n → ℕ → Bool | ∀ i, x i k = true} = ⋂ i, {x | x i k = true} := by
    ext
    simp
  rw [this]
  exact MeasurableSet.iInter fun i ↦ measurableSet_eq_fun
    ((measurable_pi_apply k).comp (measurable_pi_apply i)) measurable_const

/-- The density of `n` observations of `digitLaw k` is `2 ^ n` on the event that every digit `k`
is `true`, and `0` elsewhere. -/
lemma prod_digitDensity_eq_indicator (n k : ℕ) (x : Fin n → ℕ → Bool) :
    (∏ i, if x i k then (2 : ℝ≥0∞) else 0) =
      {y : Fin n → ℕ → Bool | ∀ i, y i k = true}.indicator (fun _ ↦ 2 ^ n) x := by
  by_cases h : ∀ i, x i k = true
  · rw [indicator_of_mem (show x ∈ {y : Fin n → ℕ → Bool | ∀ i, y i k = true} from h)]
    simp [h]
  · rw [indicator_of_notMem (show x ∉ {y : Fin n → ℕ → Bool | ∀ i, y i k = true} from h)]
    obtain ⟨i, hi⟩ := not_forall.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Under `n` observations, the probability of a measurable `B` under `digitLaw k` is `2 ^ n`
times the probability under the fair digits of `B` and the event that every digit `k` is
`true`. -/
lemma pi_digitLaw_apply_eq (n k : ℕ) {B : Set (Fin n → ℕ → Bool)} (hB : MeasurableSet B) :
    Measure.pi (fun _ : Fin n ↦ digitLaw k) B = 2 ^ n *
      Measure.pi (fun _ : Fin n ↦ fairCoins) ({x | ∀ i, x i k = true} ∩ B) := by
  rw [pi_digitLaw_eq_withDensity, withDensity_apply _ hB]
  simp_rw [prod_digitDensity_eq_indicator]
  rw [lintegral_indicator_const (measurableSet_forall_digit_eq_true n k),
    Measure.restrict_apply (measurableSet_forall_digit_eq_true n k)]

/-- Under the fair digits, the probability that every digit `k` of `n` observations is `true` is
`2 ^ (-n)`. -/
lemma pi_fairCoins_forall_digit_eq_true (n k : ℕ) :
    Measure.pi (fun _ : Fin n ↦ fairCoins) {x | ∀ i, x i k = true} = (2 ^ n)⁻¹ := by
  have h := pi_digitLaw_apply_eq n k MeasurableSet.univ
  rw [measure_univ, inter_univ] at h
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h.symm)

/-- The digits of `n` observations in a finite set `F` that does not contain `k` have the same law
under `digitLaw k` as under the fair digits. -/
lemma map_restrict_pi_digitLaw (n : ℕ) {k : ℕ} {F : Finset ℕ} (hk : k ∉ F) :
    (Measure.pi fun _ : Fin n ↦ digitLaw k).map (fun x i ↦ F.restrict (x i)) =
      (Measure.pi fun _ : Fin n ↦ fairCoins).map (fun x i ↦ F.restrict (x i)) := by
  rw [Measure.pi_map_pi (fun _ ↦ (Finset.measurable_restrict F).aemeasurable),
    Measure.pi_map_pi (fun _ ↦ (Finset.measurable_restrict F).aemeasurable)]
  congr 1
  funext i
  rw [digitLaw, fairCoins, Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  congr 1
  funext j
  exact digitMarginal_of_ne fun h ↦ hk (h ▸ j.property)

lemma pi_digitLaw_preimage_restrict (n : ℕ) {k : ℕ} {F : Finset ℕ} (hk : k ∉ F)
    {C : Set (Fin n → F → Bool)} (hC : MeasurableSet C) :
    Measure.pi (fun _ : Fin n ↦ digitLaw k) ((fun x i ↦ F.restrict (x i)) ⁻¹' C) =
      Measure.pi (fun _ : Fin n ↦ fairCoins) ((fun x i ↦ F.restrict (x i)) ⁻¹' C) := by
  have hm : Measurable fun x : Fin n → ℕ → Bool ↦ fun i ↦ F.restrict (x i) :=
    Measurable.of_eval fun i ↦ (Finset.measurable_restrict F).comp (measurable_pi_apply i)
  rw [← Measure.map_apply hm hC, ← Measure.map_apply hm hC, map_restrict_pi_digitLaw n hk]

/-- **Some digit is `true` in all `n` observations**, almost surely under the fair digits: the
events that the digit `k` is `true` in all of them are independent, of probability `2 ^ (-n)`, so
the probability that none of the first `K` occurs is `(1 - 2 ^ (-n)) ^ K`. -/
lemma pi_fairCoins_forall_not_forall_digit_eq_true (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ fairCoins) {x | ∀ k, ¬ ∀ i, x i k = true} = 0 := by
  set B : ℕ → Set (Fin n → ℕ → Bool) := fun K ↦ {x | ∀ k < K, ¬ ∀ i, x i k = true} with hB
  have hBpre (K : ℕ) : B K = (fun x i ↦ (Finset.range K).restrict (x i)) ⁻¹'
      {y : Fin n → Finset.range K → Bool | ∀ k : Finset.range K, ¬ ∀ i, y i k = true} := by
    ext x
    simp [hB, Finset.restrict]
  have hCm (K : ℕ) : MeasurableSet
      {y : Fin n → Finset.range K → Bool | ∀ k : Finset.range K, ¬ ∀ i, y i k = true} :=
    (Set.to_countable _).measurableSet
  have hBm (K : ℕ) : MeasurableSet (B K) := by
    rw [hBpre K]
    exact (Measurable.of_eval fun i ↦ (Finset.measurable_restrict _).comp
      (measurable_pi_apply i)) (hCm K)
  have hp : (2 ^ n : ℝ≥0∞) ≠ 0 := by simp
  have hp' : (2 ^ n : ℝ≥0∞) ≠ ∞ := by simp
  have hstep (K : ℕ) : Measure.pi (fun _ : Fin n ↦ fairCoins) (B (K + 1)) =
      (1 - (2 ^ n)⁻¹) * Measure.pi (fun _ : Fin n ↦ fairCoins) (B K) := by
    have hsplit : B (K + 1) = B K \ {x | ∀ i, x i K = true} := by
      ext x
      simp only [hB, mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · intro h
        exact ⟨fun k hk ↦ h k (by omega), h K (by omega)⟩
      · rintro ⟨h1, h2⟩ k hk
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · exact h1 k hk
        · exact h2
    have hinter : 2 ^ n * Measure.pi (fun _ : Fin n ↦ fairCoins)
        ({x | ∀ i, x i K = true} ∩ B K) = Measure.pi (fun _ : Fin n ↦ fairCoins) (B K) := by
      rw [← pi_digitLaw_apply_eq n K (hBm K), hBpre K,
        pi_digitLaw_preimage_restrict n (by simp) (hCm K)]
    have hadd := measure_inter_add_sdiff (μ := Measure.pi (fun _ : Fin n ↦ fairCoins)) (B K)
      (measurableSet_forall_digit_eq_true n K)
    have hy : Measure.pi (fun _ : Fin n ↦ fairCoins) (B K ∩ {x | ∀ i, x i K = true}) =
        (2 ^ n)⁻¹ * Measure.pi (fun _ : Fin n ↦ fairCoins) (B K) := by
      rw [← hinter, inter_comm, ENNReal.inv_mul_cancel_left hp hp']
    rw [hy] at hadd
    rw [hsplit, ENNReal.sub_mul fun _ _ ↦ measure_ne_top _ _, one_mul]
    exact ENNReal.eq_sub_of_add_eq (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
      (by rw [add_comm]; exact hadd)
  have hBK (K : ℕ) : Measure.pi (fun _ : Fin n ↦ fairCoins) (B K) = (1 - (2 ^ n)⁻¹) ^ K := by
    induction K with
    | zero => simp [hB]
    | succ K ih => rw [hstep, ih, pow_succ, mul_comm]
  have hlt : (1 : ℝ≥0∞) - (2 ^ n)⁻¹ < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.inv_ne_zero.2 hp')
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt)
    fun K ↦ ?_) zero_le
  rw [← hBK K]
  exact measure_mono fun x hx k _ ↦ hx k

/-- The mixture of `n` observations under `digitPrior`, on a measurable set. -/
lemma digitPrior_bind_apply (n : ℕ) {B : Set (Fin n → ℕ → Bool)} (hB : MeasurableSet B) :
    (digitPrior.bind fun Q' ↦ Measure.pi fun _ : Fin n ↦ Q') B =
      ∑' k, digitPriorWeight k * Measure.pi (fun _ : Fin n ↦ digitLaw k) B := by
  have hfin : MeasurableSet {μ : Measure (ℕ → Bool) | IsFiniteMeasure μ} := by
    have : {μ : Measure (ℕ → Bool) | IsFiniteMeasure μ} = (fun μ ↦ μ univ) ⁻¹' Iio ∞ := by
      ext μ
      simp [isFiniteMeasure_iff]
    rw [this]
    exact Measure.measurable_coe MeasurableSet.univ measurableSet_Iio
  have hae : ∀ᵐ μ ∂digitPrior, IsFiniteMeasure μ := by
    rw [digitPrior_eq, Measure.ae_sum_iff' hfin]
    intro k
    refine Measure.ae_smul_measure ?_ _
    rw [ae_dirac_iff hfin]
    infer_instance
  have hκ : AEMeasurable (fun Q' : Measure (ℕ → Bool) ↦ Measure.pi fun _ : Fin n ↦ Q')
      digitPrior := Measure.aemeasurable_pi_self hae
  rw [Measure.bind_apply hB hκ, digitPrior_eq, lintegral_sum_measure]
  refine tsum_congr fun k ↦ ?_
  have hk : Measure.dirac (digitLaw k) ≪ digitPrior :=
    (Measure.absolutelyContinuous_smul (digitPriorWeight_ne_zero k)).trans
      (Measure.absolutelyContinuous_of_le (by
        rw [digitPrior_eq]
        exact Measure.le_sum (fun k ↦ digitPriorWeight k • Measure.dirac (digitLaw k)) k))
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac_of_aemeasurable
    (f := fun Q' ↦ (Measure.pi fun _ : Fin n ↦ Q') B)
    ((Measure.measurable_coe hB).comp_aemeasurable (hκ.mono_ac hk))]

/-- The density of the mixture of `n` observations under `digitPrior` with respect to the fair
digits. -/
noncomputable def digitMixtureDensity (n : ℕ) (x : Fin n → ℕ → Bool) : ℝ≥0∞ :=
  ∑' k, digitPriorWeight k * ∏ i, if x i k then (2 : ℝ≥0∞) else 0

lemma measurable_digitMixtureDensity (n : ℕ) : Measurable (digitMixtureDensity n) :=
  Measurable.tsum fun k ↦ (measurable_prod_digitDensity n k).const_mul _

lemma digitPrior_bind_eq_withDensity (n : ℕ) :
    (digitPrior.bind fun Q' ↦ Measure.pi fun _ : Fin n ↦ Q') =
      (Measure.pi fun _ : Fin n ↦ fairCoins).withDensity (digitMixtureDensity n) := by
  ext B hB
  rw [digitPrior_bind_apply n hB, withDensity_apply _ hB]
  unfold digitMixtureDensity
  rw [lintegral_tsum fun k ↦ ((measurable_prod_digitDensity n k).const_mul _).aemeasurable]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_const_mul _ (measurable_prod_digitDensity n k), pi_digitLaw_eq_withDensity,
    withDensity_apply _ hB]

lemma isProbabilityMeasure_digitPrior_bind (n : ℕ) :
    IsProbabilityMeasure (digitPrior.bind fun Q' ↦ Measure.pi fun _ : Fin n ↦ Q') :=
  ⟨by simp [digitPrior_bind_apply n MeasurableSet.univ, tsum_digitPriorWeight]⟩

lemma ae_digitMixtureDensity_ne_zero (n : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ fairCoins), digitMixtureDensity n x ≠ 0 := by
  rw [ae_iff]
  refine measure_mono_null ?_ (pi_fairCoins_forall_not_forall_digit_eq_true n)
  intro x hx k hk
  simp only [mem_ofPred_eq, not_not, digitMixtureDensity, tsum_eq_zero_iff,
    mul_eq_zero] at hx
  rcases hx k with h | h
  · exact digitPriorWeight_ne_zero k h
  · rw [prod_digitDensity_eq_indicator, indicator_of_mem (show x ∈
      {y : Fin n → ℕ → Bool | ∀ i, y i k = true} from hk)] at h
    simp at h

/-- The `s`-th moment of the density of the mixture, for `0 < s ≤ 1`: at most
`(∑' k, w k ^ s) 2 ^ (n s) 2 ^ (-n)`. -/
lemma lintegral_digitMixtureDensity_rpow_le (n : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∫⁻ x, digitMixtureDensity n x ^ s ∂Measure.pi (fun _ : Fin n ↦ fairCoins) ≤
      (∑' k, digitPriorWeight k ^ s) * ((2 ^ n) ^ s * (2 ^ n)⁻¹) := by
  have hA := measurableSet_forall_digit_eq_true n
  calc ∫⁻ x, digitMixtureDensity n x ^ s ∂Measure.pi (fun _ : Fin n ↦ fairCoins)
      ≤ ∫⁻ x, ∑' k, digitPriorWeight k ^ s *
          {y : Fin n → ℕ → Bool | ∀ i, y i k = true}.indicator (fun _ ↦ ((2 : ℝ≥0∞) ^ n) ^ s) x
          ∂Measure.pi (fun _ : Fin n ↦ fairCoins) := by
        refine lintegral_mono fun x ↦ (rpow_tsum_le_tsum_rpow _ hs0 hs1).trans_eq
          (tsum_congr fun k ↦ ?_)
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, prod_digitDensity_eq_indicator]
        by_cases hx : x ∈ {y : Fin n → ℕ → Bool | ∀ i, y i k = true}
        · rw [indicator_of_mem hx, indicator_of_mem hx]
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hs0]
    _ = ∑' k, digitPriorWeight k ^ s * ((2 ^ n) ^ s * (2 ^ n)⁻¹) := by
        rw [lintegral_tsum fun k ↦ ((measurable_const.indicator (hA k)).const_mul _).aemeasurable]
        refine tsum_congr fun k ↦ ?_
        rw [lintegral_const_mul _ (measurable_const.indicator (hA k)),
          lintegral_indicator_const (hA k), pi_fairCoins_forall_digit_eq_true]
    _ = (∑' k, digitPriorWeight k ^ s) * ((2 ^ n) ^ s * (2 ^ n)⁻¹) := ENNReal.tsum_mul_right

/-- **The bound at one sample size.** For `1/2 < s ≤ 1` and `n ≥ 1`, the expected logarithm under
`fairCoins ^ n` of the numeraire of `P ^ n` under the mixture, divided by `n`, is at most
`KL(fairCoins, P) + (1 - 1/s) log 2 + log C_s / (s n)`, with `C_s = ∑' k, w k ^ s`. -/
lemma eintegral_log_numeraire_digitPrior_div_le (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P]
    (hP : klDiv fairCoins P ≠ ⊤) {s : ℝ} (hs : 1 / 2 < s) (hs1 : s ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    (∫ᵉ x, ENNReal.log (numeraire (digitPrior.bind fun Q' ↦ Measure.pi fun _ : Fin n ↦ Q')
        (sampleNull {P} n) x) ∂Measure.pi (fun _ : Fin n ↦ fairCoins)) / (n : EReal) ≤
      (((klDiv fairCoins P).toReal + (s - 1) / s * Real.log 2 +
        Real.log (∑' k, digitPriorWeight k ^ s).toReal / s / n : ℝ) : EReal) := by
  have hs0 : 0 < s := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set C := (∑' k, digitPriorWeight k ^ s).toReal with hC
  have hC0 : 0 < C := ENNReal.toReal_pos (tsum_digitPriorWeight_rpow_ne_zero s)
    (tsum_digitPriorWeight_rpow_ne_top hs)
  set KL := (klDiv fairCoins P).toReal with hKL
  have hprob : IsProbabilityMeasure ((Measure.pi fun _ : Fin n ↦ fairCoins).withDensity
      (digitMixtureDensity n)) := by
    rw [← digitPrior_bind_eq_withDensity]
    exact isProbabilityMeasure_digitPrior_bind n
  have hKLn : klDiv (Measure.pi fun _ : Fin n ↦ fairCoins) (Measure.pi fun _ : Fin n ↦ P) =
      n * klDiv fairCoins P := by
    rw [klDiv_pi_const, Fintype.card_fin]
  have hKLne : klDiv (Measure.pi fun _ : Fin n ↦ fairCoins) (Measure.pi fun _ : Fin n ↦ P) ≠ ∞ := by
    rw [hKLn]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hP
  have hKLcoe : (klDiv (Measure.pi fun _ : Fin n ↦ fairCoins) (Measure.pi fun _ : Fin n ↦ P) :
      EReal) = ((n * KL : ℝ) : EReal) := by
    rw [← EReal.coe_ennreal_toReal hKLne, hKLn, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  -- Jensen's inequality with the exponent `s`
  have hJ : (s : EReal) * ∫ᵉ x, ENNReal.log (digitMixtureDensity n x)
      ∂Measure.pi (fun _ : Fin n ↦ fairCoins) ≤
        (((s - 1) * n * Real.log 2 + Real.log C : ℝ) : EReal) := by
    refine (coe_mul_eintegral_log_le_log_lintegral_rpow (measurable_digitMixtureDensity n)
      hs0.le).trans ((ENNReal.log_le_log (lintegral_digitMixtureDensity_rpow_le n hs0 hs1)).trans
        (le_of_eq ?_))
    have hpos : (∑' k, digitPriorWeight k ^ s) * (((2 : ℝ≥0∞) ^ n) ^ s * (2 ^ n)⁻¹) =
        ENNReal.ofReal (C * (((2 : ℝ) ^ n) ^ s * ((2 : ℝ) ^ n)⁻¹)) := by
      rw [ENNReal.ofReal_mul hC0.le, hC,
        ENNReal.ofReal_toReal (tsum_digitPriorWeight_rpow_ne_top hs),
        ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0.le,
        ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
      norm_num
    rw [hpos, ENNReal.log_ofReal_of_pos (by positivity), Real.log_mul hC0.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity), Real.log_inv,
      Real.log_pow]
    congr 1
    ring
  have hT := le_coe_div_of_coe_mul_le hs0 hJ
  rw [sampleNull_singleton, digitPrior_bind_eq_withDensity,
    eintegral_log_numeraire_withDensity_singleton hKLne (measurable_digitMixtureDensity n)
      (ae_digitMixtureDensity_ne_zero n), hKLcoe]
  have hsum := add_le_add hT (le_refl ((n * KL : ℝ) : EReal))
  rw [← EReal.coe_add] at hsum
  refine (EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' n) hsum).trans (le_of_eq ?_)
  rw [← EReal.coe_natCast, ← EReal.coe_div]
  congr 1
  field_simp
  ring

/-- **A prior that charges every weak neighbourhood of the alternative and misses the rate**
[DS26, Counterexample A.3]. Let `P` be a probability measure on `ℕ → Bool` with
`KL(fairCoins, P) < ∞`, so that the bipolar rate of the fair digits against `{P}` is
`KL(fairCoins, P)` (`ProbabilityTheory.bipolarRate_singleton`). The expected logarithm under
`fairCoins ^ n` of the numeraire of `P ^ n` under the mixture `∫ Q' ^ n digitPrior(dQ')`, divided
by `n`, has `limsup` at most `KL(fairCoins, P) - log 2`. -/
theorem limsup_eintegral_log_numeraire_digitPrior_div_le (P : Measure (ℕ → Bool))
    [IsProbabilityMeasure P] (hP : klDiv fairCoins P ≠ ⊤) :
    limsup (fun n : ℕ ↦ (∫ᵉ x, ENNReal.log (numeraire
        (digitPrior.bind fun Q' ↦ Measure.pi fun _ : Fin n ↦ Q') (sampleNull {P} n) x)
        ∂Measure.pi (fun _ : Fin n ↦ fairCoins)) / (n : EReal)) atTop ≤
      (klDiv fairCoins P : EReal) - Real.log 2 := by
  have hP' : (klDiv fairCoins P : EReal) - Real.log 2 =
      (((klDiv fairCoins P).toReal - Real.log 2 : ℝ) : EReal) := by
    rw [EReal.coe_sub, EReal.coe_ennreal_toReal hP]
  rw [hP']
  set KL := (klDiv fairCoins P).toReal with hKL
  -- for every exponent `s ∈ (1/2, 1]`, the upper limit is at most `KL + (1 - 1/s) log 2`
  have hbound (s : ℝ) (hs : 1 / 2 < s) (hs1 : s ≤ 1) :
      limsup (fun n : ℕ ↦ (∫ᵉ x, ENNReal.log (numeraire
        (digitPrior.bind fun Q' ↦ Measure.pi fun _ : Fin n ↦ Q') (sampleNull {P} n) x)
        ∂Measure.pi (fun _ : Fin n ↦ fairCoins)) / (n : EReal)) atTop ≤
        ((KL + (s - 1) / s * Real.log 2 : ℝ) : EReal) := by
    set C := (∑' k, digitPriorWeight k ^ s).toReal
    have htend : Tendsto (fun n : ℕ ↦
        ((KL + (s - 1) / s * Real.log 2 + Real.log C / s / n : ℝ) : EReal)) atTop
        (𝓝 ((KL + (s - 1) / s * Real.log 2 : ℝ) : EReal)) := by
      refine (continuous_coe_real_ereal.tendsto _).comp ?_
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (Real.log C / s))
    rw [← htend.limsup_eq]
    exact limsup_le_limsup (eventually_atTop.2 ⟨1, fun n hn ↦
      eintegral_log_numeraire_digitPrior_div_le P hP hs hs1 hn⟩)
  -- let `s` decrease to `1/2`
  have hlim : Tendsto (fun s : ℝ ↦ ((KL + (s - 1) / s * Real.log 2 : ℝ) : EReal))
      (𝓝[>] (1 / 2)) (𝓝 ((KL - Real.log 2 : ℝ) : EReal)) := by
    have hc : ContinuousAt (fun s : ℝ ↦ KL + (s - 1) / s * Real.log 2) (1 / 2) :=
      continuousAt_const.add (((continuousAt_id.sub continuousAt_const).div continuousAt_id
        (by norm_num)).mul continuousAt_const)
    have h12 : KL + (1 / 2 - 1) / (1 / 2) * Real.log 2 = KL - Real.log 2 := by ring
    rw [← h12]
    exact (continuous_coe_real_ereal.tendsto _).comp (hc.tendsto.mono_left nhdsWithin_le_nhds)
  exact ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1))
    fun s hs ↦ hbound s hs.1 hs.2.le)

end BanditRate
