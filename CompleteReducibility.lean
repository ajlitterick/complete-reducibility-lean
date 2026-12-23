/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups
import CompleteReducibility.GCR
import CompleteReducibility.OptimalCocharacter
import CompleteReducibility.LeviConjugacyCR
import CompleteReducibility.LeviConjugate
import CompleteReducibility.MathlibBridge
import CompleteReducibility.RelativeCR
import CompleteReducibility.ReductivePair
import CompleteReducibility.SchemeCR
import CompleteReducibility.Tuples
import CompleteReducibility.UnipotentRadicalCR
import CompleteReducibility.UnipotentConjugacy
import CompleteReducibility.AdjoinCentralisingTorus
import CompleteReducibility.CitedResults
import CompleteReducibility.NormalSubgroupCR
import CompleteReducibility.ReductiveCentraliser
import CompleteReducibility.NormaliserProduct
import CompleteReducibility.Hereditary
import CompleteReducibility.HereditaryExamples
import CompleteReducibility.CitedLinearlyReductive
import CompleteReducibility.DoubleCentraliser
import CompleteReducibility.UnipotentCentraliser
import CompleteReducibility.AffineClosedSubgroupCR
import CompleteReducibility.CommutingProducts
import CompleteReducibility.CommutingSubgroups
import CompleteReducibility.ComponentIndex
import CompleteReducibility.CitedProducts
import CompleteReducibility.CommutingReductive
import CompleteReducibility.SimpleFactorCR
import CompleteReducibility.SpecialLinearCR
import CompleteReducibility.BialgEquivTransportCR
import CompleteReducibility.BlockReductivePair
import CompleteReducibility.BlockReductivePairB
import CompleteReducibility.BlockReductivePairSO
import CompleteReducibility.CitedClassical
import CompleteReducibility.CitedCommuting
import CompleteReducibility.CitedEpiCR
import CompleteReducibility.CitedExistence
import CompleteReducibility.CitedIrreducible
import CompleteReducibility.CitedIsogenyCR
import CompleteReducibility.CitedSeparability
import CompleteReducibility.CitedSubgroupStructure
import CompleteReducibility.ClassicalGCR
import CompleteReducibility.DescentLevi
import CompleteReducibility.FlagVariety
import CompleteReducibility.FlagVarietyCharts
import CompleteReducibility.FlagVarietyComponents
import CompleteReducibility.FlagVarietyPoints
import CompleteReducibility.FlagVarietySmooth
import CompleteReducibility.IrreducibleCocharForm
import CompleteReducibility.NonDescendingWitness
import CompleteReducibility.OptimalCocharacterDisc
import CompleteReducibility.OverSubfield
import CompleteReducibility.PPowFixed
import CompleteReducibility.SimpleFactorIrreducible
import CompleteReducibility.SimpleFactorType
import CompleteReducibility.SimplyConnectedOfTypeConcrete
import CompleteReducibility.SimplyConnectedOfTypeDetOne
import CompleteReducibility.SurjectiveCR
import CompleteReducibility.TorusWeylCR
import CompleteReducibility.BorelTits
import CompleteReducibility.CharZeroCR
import CompleteReducibility.CharZeroSemisimple
import CompleteReducibility.ClassicalFormsCR
import CompleteReducibility.CoxeterS3G2
import CompleteReducibility.DisconnectedKempf
import CompleteReducibility.EpimorphismCR
import CompleteReducibility.FiniteIndexCR
import CompleteReducibility.FiniteOrderCR
import CompleteReducibility.FixedPointsCR
import CompleteReducibility.IrreducibleCentraliser
import CompleteReducibility.KempfConsequences
import CompleteReducibility.LeviCR
import CompleteReducibility.LinearlyReductiveExtension
import CompleteReducibility.LinearlyReductiveSubgroupCR
import CompleteReducibility.NormalCentraliserCR
import CompleteReducibility.NormalSubgroupRelative
import CompleteReducibility.ParabolicOverSubfield
import CompleteReducibility.ProductIdentityComponentCR
import CompleteReducibility.ReductivePairClosedSubsystem
import CompleteReducibility.SemidirectHopf

/-!
# `CompleteReducibility`

Barrel import for the complete-reducibility modules built on `AlgGroups` (affine group schemes and
the structure theory of reductive groups): `G`-complete reducibility and `G`-irreducibility on
points and on closed subgroup schemes, relative complete reducibility, Lemma 2.6(ii) of
Attenborough–Bate–Gruchot–Litterick–Röhrle, optimal cocharacters of `G`-completely reducible
stabilisers (Kempf, Bate–Martin–Röhrle), adjoining a centralising torus, reductivity of centralisers
(Bate–Martin–Röhrle), reductive pairs and `G`-cr implies `H`-cr (modulo
`UnipotentFixedDimEqLieFixed`), tuples with closed orbits, `G`-hereditary subgroups, double
centralisers and commuting products of `G`-cr subgroups, complete reducibility and the simple
factors (BMR 2008, Lemma 4.2, as a hypothesis; `(∗)` for `G` iff for every simple factor), comparisons with Mathlib.
See `README.md` for the layout, and `docs/` for a description of every module and the main results.
-/
