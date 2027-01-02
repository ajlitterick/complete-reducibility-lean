/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
-- Preserve the previous full import, including the E₈ enumeration.
import AlgGroups.RootData.LeviSubsystems
import ReductiveReps.Projection
import ReductiveReps.TensorFactor
import ReductiveReps.Clifford
import ReductiveReps.ScalarExtension
import ReductiveReps.ReductiveModule
import ReductiveReps.TensorCover
import ReductiveReps.ConnectedAction
import ReductiveReps.Isotypic
import ReductiveReps.TensorForms
import ReductiveReps.ComoduleTensor
import ReductiveReps.SL2.TensorFactor
import ReductiveReps.CommutingOperators
import ReductiveReps.ComodulePoints
import ReductiveReps.SimpleFactors
import ReductiveReps.Weights.Rational
import ReductiveReps.Weights.RootOperators
import ReductiveReps.Weights.TopWeight
import ReductiveReps.Weights.MinusOne
import ReductiveReps.Weights.Intervals
import ReductiveReps.Weights.Subquotients
import ReductiveReps.Weights.Splitting
import ReductiveReps.Weights.Forms
import ReductiveReps.Weights.Orbits
import ReductiveReps.Weights.SignedPerm
import ReductiveReps.Weights.TypeB
import ReductiveReps.Weights.TypeBGroup
import ReductiveReps.Weights.Symplectic
import ReductiveReps.Weights.TypeB3
import ReductiveReps.Weights.Equivariant
import ReductiveReps.Weights.FourWeights
import ReductiveReps.Weights.SmallModules
import ReductiveReps.Weights.Linearise
import ReductiveReps.HighestWeight.Basic
import ReductiveReps.HighestWeight.Restricted
import ReductiveReps.HighestWeight.Twist
import ReductiveReps.HighestWeight.Steinberg
import ReductiveReps.HighestWeight.Normal
import ReductiveReps.HighestWeight.Primitive
import ReductiveReps.HighestWeight.Multiples
import ReductiveReps.HighestWeight.Divide
import ReductiveReps.HighestWeight.Existence
import ReductiveReps.Existence.ChevalleyAlgebra
import ReductiveReps.Existence.ChevalleyGroup
import ReductiveReps.Existence.DiagonalTorus
import ReductiveReps.Existence.E8
import ReductiveReps.Existence.FixedReductive
import ReductiveReps.Existence.UnimodularForm
import ReductiveReps.HighestWeight.Casimir
import ReductiveReps.HighestWeight.LieAction
import ReductiveReps.HighestWeight.Linked
import ReductiveReps.HighestWeight.LinkedLevi
import ReductiveReps.HighestWeight.PAdic
import ReductiveReps.HighestWeight.Premet
import ReductiveReps.HighestWeight.RestrictedReduction
import ReductiveReps.Isomorphism.GenericWords
import ReductiveReps.Isomorphism.IsogenyData
import ReductiveReps.Isomorphism.KummerExtension
import ReductiveReps.Isomorphism.Pinning
import ReductiveReps.Isomorphism.SemisimpleGeneration
import ReductiveReps.SL2.SkewForms
import ReductiveReps.SL2.Restricted
import ReductiveReps.SL2.SLComodule
import ReductiveReps.SL2.PolynomialReps
import ReductiveReps.SL2.ExtSimple
import ReductiveReps.SL2.SmallForm
import ReductiveReps.Weights.MajorCount
import ReductiveReps.Weights.RankOneDigits
import ReductiveReps.Weights.RankOneSmall
import ReductiveReps.Weights.ShortRootModule
import ReductiveReps.Existence.DiagramAutomorphism
import ReductiveReps.Existence.FixedTorus
import ReductiveReps.Existence.FoldedElements
import ReductiveReps.Existence.FoldedReductive
import ReductiveReps.Existence.FoldedRootDatum
import ReductiveReps.Existence.Folding
import ReductiveReps.GIT.CellPlace
import ReductiveReps.GIT.HilbertMumford
import ReductiveReps.GIT.OrbitLimit
import ReductiveReps.HighestWeight.DominantCoroot
import ReductiveReps.HighestWeight.AdjointRep
import ReductiveReps.Isomorphism.CentralStep
import ReductiveReps.Isomorphism.CoverGroup
import ReductiveReps.Isomorphism.DisconnectedLeviCovers
import ReductiveReps.Isomorphism.Graph
import ReductiveReps.Isomorphism.HighestCoefficient
import ReductiveReps.Isomorphism.LeviComponentCovers
import ReductiveReps.Isomorphism.RegularHom
import ReductiveReps.Isomorphism.SemiInvariant
import ReductiveReps.Isomorphism.SimplyConnected
import ReductiveReps.Isomorphism.SimplyConnectedCover
import ReductiveReps.Isomorphism.TranslationField
import ReductiveReps.SmallModules.RootData
import ReductiveReps.SmallModules.LabelledBase
import ReductiveReps.SmallModules.SaturatedWeights
import ReductiveReps.SmallModules.Preliminaries
import ReductiveReps.SmallModules.LargeWeights
import ReductiveReps.SmallModules.Linkage
import ReductiveReps.SmallModules.LabelData
import ReductiveReps.SmallModules.Extensions
import ReductiveReps.SmallModules.Reduction
import ReductiveReps.SmallModules.CountBCD
import ReductiveReps.SmallModules.Labels
import ReductiveReps.SmallModules.TypeA
import ReductiveReps.SmallModules.TypeB2
import ReductiveReps.SmallModules.TypeG2
import ReductiveReps.SmallModules.TypeBCD
import ReductiveReps.SmallModules.TypeE
import ReductiveReps.SmallModules.TypeF4
import ReductiveReps.SmallModules.Main
import ReductiveReps.ComponentAveraging
import ReductiveReps.GIT.BasisTupleBoundary
import ReductiveReps.GIT.FiniteExtension
import ReductiveReps.GIT.ParabolicDetector
import ReductiveReps.GIT.TupleOrbits.Descent
import ReductiveReps.GIT.TupleOrbits.HilbertMumford
import ReductiveReps.GIT.TupleOrbits.Limit
import ReductiveReps.GIT.TupleOrbits.QuotientDescent
import ReductiveReps.GIT.VectorLimits
import ReductiveReps.GIT.VectorOrbitBoundary
import ReductiveReps.GIT.VectorOrbitCriterion
import ReductiveReps.InvariantGraphs
import ReductiveReps.Lie.BasisDestabilisation
import ReductiveReps.Lie.LeviConjugator
import ReductiveReps.Lie.NormaliserAction
import ReductiveReps.Lie.PositiveConjugacy
import ReductiveReps.Lie.PositiveOrbit
import ReductiveReps.Lie.PositiveRootAction
import ReductiveReps.Lie.PositiveStabiliser
import ReductiveReps.LowHeight.AdjointWeights
import ReductiveReps.LowHeight.ClassicalEstimate
import ReductiveReps.LowHeight.ConjugateCurve
import ReductiveReps.LowHeight.CoxeterRank
import ReductiveReps.LowHeight.Definition
import ReductiveReps.LowHeight.DividedPowers
import ReductiveReps.LowHeight.ExceptionalInduction
import ReductiveReps.LowHeight.FactorCover
import ReductiveReps.LowHeight.FilteredAction
import ReductiveReps.LowHeight.Filtration
import ReductiveReps.LowHeight.HeightFormula
import ReductiveReps.LowHeight.HeightProperties
import ReductiveReps.LowHeight.LabelledOrbit
import ReductiveReps.LowHeight.LeviVanishing
import ReductiveReps.LowHeight.LinkageCriterion
import ReductiveReps.LowHeight.LinkedSections
import ReductiveReps.LowHeight.NondegenerateRank
import ReductiveReps.LowHeight.OperatorHeight
import ReductiveReps.LowHeight.PowerComponent
import ReductiveReps.LowHeight.PowerCurve
import ReductiveReps.LowHeight.Pullback
import ReductiveReps.LowHeight.RankTwo
import ReductiveReps.LowHeight.Restriction
import ReductiveReps.LowHeight.RootCurve
import ReductiveReps.LowHeight.RootRestriction
import ReductiveReps.LowHeight.Semisimplicity
import ReductiveReps.LowHeight.SimpleReduction
import ReductiveReps.LowHeight.TangentWeight
import ReductiveReps.LowHeight.Translation
import ReductiveReps.LowHeight.TranslationCollision
import ReductiveReps.LowHeight.TranslationData
import ReductiveReps.LowHeight.TranslationEstimate
import ReductiveReps.LowHeight.TranslationShift
import ReductiveReps.LowHeight.TypeA
import ReductiveReps.LowHeight.TypeBCD
import ReductiveReps.LowHeight.TypeEF
import ReductiveReps.OperatorAlgebra
import ReductiveReps.OperatorSubgroups
import ReductiveReps.Separability.AdjointComplement
import ReductiveReps.Separability.CoverDifferential
import ReductiveReps.Separability.OtherTypes
import ReductiveReps.Separability.RootDifferentials
import ReductiveReps.Separability.SimpleGroup
import ReductiveReps.Separability.SimplyConnected
import ReductiveReps.Separability.TraceGram
import ReductiveReps.Separability.TraceModule
import ReductiveReps.Separability.TraceProjection
import ReductiveReps.Separability.TypeA
import ReductiveReps.SmallDimension.Alternating
import ReductiveReps.SmallDimension.Coordinates
import ReductiveReps.SmallDimension.ExteriorHeight
import ReductiveReps.SmallDimension.Natural
import ReductiveReps.SmallDimension.NaturalLabels
import ReductiveReps.SmallDimension.Projective
import ReductiveReps.SmallDimension.RestrictedHeight
import ReductiveReps.SmallDimension.RestrictedStrings
import ReductiveReps.SmallDimension.Scalars
import ReductiveReps.SmallDimension.Sums
import ReductiveReps.SmallDimension.TensorInclusion
import ReductiveReps.UnipotentRadical
import ReductiveReps.Weights.BlockEmbedding
import ReductiveReps.Weights.EndomorphismAction
import ReductiveReps.Weights.LinearCoordinates
import ReductiveReps.Weights.OperatorEntries
import ReductiveReps.HighestWeight
import ReductiveReps.Rational
import ReductiveReps.Semisimplicity
import ReductiveReps.Weights
import ReductiveReps.CharZeroSemisimple

/-!
# Representation theory of reductive groups

A separate library for modules of reductive groups. It may import `AlgGroups`, but not `CompleteReducibility`.

* `ReductiveReps.Projection`: a representation is semisimple iff every invariant subspace is the image of an equivariant projection.
* `ReductiveReps.TensorFactor`: Serre's theorem that `E` is semisimple if `E ⊗ B` is and `dim B ≠ 0` in `k`.
* `ReductiveReps.Clifford`: restriction of a semisimple representation to a normal subgroup.
* `ReductiveReps.ScalarExtension`: semisimplicity for a group which acts through a subgroup and scalars.
* `ReductiveReps.ReductiveModule`: the unipotent radical acts trivially on a semisimple module, semisimplicity is
  detected by the derived subgroup, and semisimple groups have no characters.
* `ReductiveReps.TensorCover`: a connected semisimple group acting on both factors of a module on which a connected group
  acts by operators `t ⊗ s`.
* `ReductiveReps.ConnectedAction`: a connected group which permutes finitely many subspaces stabilises each.
* `ReductiveReps.Isotypic`: isotypic components `U ⊗ W` and the action of a group which normalises.
* `ReductiveReps.TensorForms`: invariant bilinear forms on `U ⊗ W`.
* `ReductiveReps.ComoduleTensor`: tensor products of comodules, and restriction along a homomorphism of groups.
* `ReductiveReps.SL2.TensorFactor`: for `p > 2` and `K` equal to `SL₂` or one of its Frobenius kernels, `E` is semisimple if `E ⊗ C` is
  semisimple and `C ≠ 0`. The other files in `ReductiveReps/SL2` contain the proof, in terms of divided power operators.
* `ReductiveReps.CommutingOperators`: a space which is semisimple for each of finitely many commuting sets of operators is semisimple for their union.
* `ReductiveReps.SimpleFactors`: a module for a connected reductive group is semisimple if it is semisimple for each simple factor.
* `ReductiveReps.ComodulePoints`: a comodule is completely reducible iff the representation of the group of `k`-points is semisimple; the theorem on
  tensor factors for `SL₂(k)`.
* `ReductiveReps.Weights`: weights of rational modules for a maximal torus, root operators, and modules with invariant forms. If every module of
  dimension less than `b` is semisimple, then a nonsemisimple module `V` with a nondegenerate invariant form has `dim V > b` if `-1` is in the Weyl group
  (`Forms`), and `dim V ≥ 2b` if the form is alternating and the group has type `G₂`, `B₃` or `B_r` with `r` large (`Symplectic`, `TypeB3`).
  `Linearise`: a rational representation is given by a homomorphism to `GL_m`.
* `ReductiveReps.HighestWeight`: simple modules are classified by the dominant weights (`Existence`), a simple module with restricted highest weight is
  generated by a highest weight vector over the algebra of first-order root operators (`Restricted`), and Steinberg's tensor product theorem
  (`Steinberg`, `PAdic`). Further files treat Casimir operators and linkage (`Casimir`, `Linked`, `LinkedLevi`), the weights of restricted simple modules
  (`Premet`) and reduction to them (`RestrictedReduction`).
* `ReductiveReps.SmallModules`: for a simply connected group of simple type and rank at least two in characteristic `p ≠ 2`, rational modules of
  dimension less than `2p` are semisimple (`Main`).
* `ReductiveReps.SL2.SmallForm`: rational `SL₂`-modules of dimension less than `2p` with a nondegenerate invariant form are semisimple.
* `ReductiveReps.Existence`: a simple group of type `E₈` in every characteristic, from its Lie algebra. (The existence of simple modules is in
  `ReductiveReps.HighestWeight.Existence`.)
* `ReductiveReps.Isomorphism`: pinnings, generation by root subgroups and isogenies between reductive groups.
-/
