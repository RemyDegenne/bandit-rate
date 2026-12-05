/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.Bandits.ArrayModel.Stopping
public import LMLExplore.EValues.BipolarRate.AlmostSure
public import LMLExplore.EValues.BipolarRate.AttainsRate
public import LMLExplore.EValues.BipolarRate.BahadurSlope
public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.BipolarRate.Countable
public import LMLExplore.EValues.BipolarRate.Design.Algorithm
public import LMLExplore.EValues.BipolarRate.Design.Basic
public import LMLExplore.EValues.BipolarRate.Design.Countable
public import LMLExplore.EValues.BipolarRate.Design.Finite
public import LMLExplore.EValues.BipolarRate.Design.Growth
public import LMLExplore.EValues.BipolarRate.Design.SequentialTest
public import LMLExplore.EValues.BipolarRate.Design.TestEnvelope
public import LMLExplore.EValues.BipolarRate.Design.Transportation
public import LMLExplore.EValues.BipolarRate.Design.WeakCompact
public import LMLExplore.EValues.BipolarRate.Envelope
public import LMLExplore.EValues.BipolarRate.Finite
public import LMLExplore.EValues.BipolarRate.Game
public import LMLExplore.EValues.BipolarRate.GeneralizedNullLaws
public import LMLExplore.EValues.BipolarRate.MixtureNumeraire
public import LMLExplore.EValues.BipolarRate.MixtureRegret
public import LMLExplore.EValues.BipolarRate.Numeraire.Basic
public import LMLExplore.EValues.BipolarRate.Partition
public import LMLExplore.EValues.BipolarRate.Saturation
public import LMLExplore.EValues.BipolarRate.SequentialTest
public import LMLExplore.EValues.BipolarRate.SingleLetter
public import LMLExplore.EValues.BipolarRate.Stein
public import LMLExplore.EValues.BipolarRate.StoppingTime
public import LMLExplore.EValues.BipolarRate.Universal
public import LMLExplore.EValues.ConstraintNull.Attainment
public import LMLExplore.EValues.ConstraintNull.Basic
public import LMLExplore.EValues.ConstraintNull.CompleteClass
public import LMLExplore.EValues.ConstraintNull.KLInf
public import LMLExplore.EValues.ConstraintNull.Numeraire
public import LMLExplore.EValues.EProcess.LevelStoppingTime
public import LMLExplore.EValues.EffectiveSet.Basic
public import LMLExplore.EValues.EffectiveSet.CountableSample
public import LMLExplore.EValues.Examples.BipolarRate.Circle
public import LMLExplore.EValues.Examples.BipolarRate.ClosedNull.Basic
public import LMLExplore.EValues.Examples.BipolarRate.ClosedNull.Design
public import LMLExplore.EValues.Examples.BipolarRate.ClosedNull.Identification
public import LMLExplore.EValues.Examples.BipolarRate.ClosedNull.PointwiseClosure
public import LMLExplore.EValues.Examples.BipolarRate.Envelope
public import LMLExplore.EValues.Examples.BipolarRate.FiniteSupport
public import LMLExplore.EValues.Examples.MeanZeroNull
public import LMLExplore.EValues.KLInf
public import LMLExplore.EValues.Null.Basic
public import LMLExplore.EValues.Null.GeneralizedNullLaws
public import LMLExplore.EValues.Null.PointwiseClosure
public import LMLExplore.EValues.PartitionDivergence
public import LMLExplore.Identification.ChangeOfMeasure
public import LMLExplore.Identification.DesignLearning.Basic
public import LMLExplore.Identification.DesignLearning.CharTime
public import LMLExplore.Identification.DesignLearning.Classes
public import LMLExplore.Identification.DesignLearning.Correctness
public import LMLExplore.Identification.DesignLearning.Guarantees
public import LMLExplore.Identification.DesignRateLowerBound
public import LMLExplore.Identification.Task.BestArm.DesignRate
public import LMLExplore.Identification.Task.BestArm.RealLaws
public import LMLExplore.Identification.Task.Classical
public import LMLExplore.Identification.Task.DesignRate.Basic
public import LMLExplore.Identification.Task.DesignRate.Finite
public import LMLExplore.Identification.Task.DesignRate.TestEnvelope
public import LMLExplore.Identification.Task.DesignRate.WeakCompact
public import LMLExplore.Identification.Task.Expert.Dominated
public import LMLExplore.Identification.Task.Expert.OfAlgorithm
public import LMLExplore.Identification.Task.Expert.Separable
public import LMLExplore.Identification.Task.Expert.TestFunction
public import LMLExplore.Identification.Task.Expert.WeakCompact
public import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli
public import LMLExplore.MeasureTheory.Measure.AddContent.YosidaHewitt
public import LMLExplore.MeasureTheory.Measure.TauEnvelope
public import LMLExplore.MeasureTheory.Measure.TotalVariation.Separable

/-!
# The declarations of the paper in LMLExplore

Most of the results of [DS26] are proved in LMLExplore, and through it in Statlib and LML. This file
declares nothing: it imports the modules of LMLExplore that hold the declarations that the paper
cites, so that the library `BanditRate` contains every declaration of the paper and of its
blueprint (`lake exe checkdecls blueprint/lean_decls` checks that each exists).

## References

* [DS26] R. Degenne, G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673, 2026.
-/
