import AlgGroups.Foundations.Action
import AlgGroups.Foundations.BaseChange
import AlgGroups.Foundations.Basic
import AlgGroups.Foundations.Diagonalizable
import AlgGroups.Foundations.Dimension
import AlgGroups.Foundations.GLReductive.Main
import AlgGroups.Foundations.GLReductive.NormalUnipotent
import AlgGroups.Foundations.GLReductive.Points
import AlgGroups.Foundations.GLReductive.Smooth
import AlgGroups.Foundations.GLReductive.UnipotentPowers
import AlgGroups.Foundations.IdentityComponent
import AlgGroups.Foundations.Lie.Adjoint
import AlgGroups.Foundations.LieAlgebra
import AlgGroups.Foundations.Linear
import AlgGroups.Foundations.ReductiveGroup
import AlgGroups.Foundations.Representations
import AlgGroups.Foundations.Subgroup
import AlgGroups.Foundations.SubgroupOrder
import AlgGroups.RootData.DynkinClassification
import AlgGroups.RootData.PrimeTables
import AlgGroups.Structure.AffineWeyl
import AlgGroups.Structure.BMRLemma62
import AlgGroups.Structure.BorelConjugacy
import AlgGroups.Structure.BorelFixedPoint
import AlgGroups.Structure.CenterDerived
import AlgGroups.Structure.CentralizerE
import AlgGroups.Structure.CentreQuotient
import AlgGroups.Structure.CentreQuotientWeyl
import AlgGroups.Structure.ChevalleyQuotient
import AlgGroups.Structure.Dynamic.CommutingCocharacters
import AlgGroups.Structure.Dynamic.Dynamic
import AlgGroups.Structure.Dynamic.DynamicCell
import AlgGroups.Structure.Dynamic.DynamicScheme
import AlgGroups.Structure.Dynamic.DynamicSmooth
import AlgGroups.Structure.Dynamic.ParabolicsReduced
import AlgGroups.Structure.Dynamic.RParabolic
import AlgGroups.Structure.Dynamic.SchemeContainment
import AlgGroups.Structure.FixedRadical
import AlgGroups.Structure.Frobenius
import AlgGroups.Structure.Herpel
import AlgGroups.Structure.InvariantEigenReps
import AlgGroups.Structure.JordanKolchin
import AlgGroups.Structure.Lemma62
import AlgGroups.Structure.Lemma62ii
import AlgGroups.Structure.LeviCentre
import AlgGroups.Structure.LeviConjugacy
import AlgGroups.Structure.LeviNormalizer
import AlgGroups.Structure.LeviParabolic
import AlgGroups.Structure.LeviTorus
import AlgGroups.Structure.LeviWeyl
import AlgGroups.Structure.Luna
import AlgGroups.Structure.MaximalTorus
import AlgGroups.Structure.NilpotentH1
import AlgGroups.Structure.Radical
import AlgGroups.Structure.RankOne
import AlgGroups.Structure.ReflectionParabolic
import AlgGroups.Structure.Reflections
import AlgGroups.Structure.Regular
import AlgGroups.Structure.RootDatumBridge
import AlgGroups.Structure.Roots
import AlgGroups.Structure.SemisimpleAut
import AlgGroups.Structure.SolvableTori
import AlgGroups.Structure.SteinbergTorsion
import AlgGroups.Structure.ToriRigidity
import AlgGroups.Structure.TorusCent
import AlgGroups.Structure.TwistedCover
import AlgGroups.Structure.UnipotentRadicalParabolic
import AlgGroups.Structure.UnipotentRadicalRelative
import AlgGroups.Structure.VeryGoodCentralizers

/-!
# `AlgGroups`: affine group schemes and the structure theory of reductive groups

Barrel import for the general part of the library. Layers (no upward imports):
* `AlgGroups.Foundations`: group schemes, closed subgroups, actions, linear groups,
  diagonalisable groups, comodules, tangent groups, identity component, dimension.
* `AlgGroups.RootData`: Dynkin types, prime tables, Cartan matrix classification (Mathlib only).
* `AlgGroups.Structure`: everything else (dynamic subgroups in `Structure.Dynamic`, tori, Borel
  subgroups, roots, Levi subgroups, Weyl groups, centralisers, ...).
See `README.md`.
-/
