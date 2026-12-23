/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.FlagVariety.BasePoint
import AlgGroups.Structure.FlagVariety.LocalRing

/-!
# Tangent space and local dimension of `(G/P_λ)^J` at a closed point

Let `G = Spec A` be an affine group scheme of finite type over `k = k̄`, let `ν` be a cocharacter
of `G` and let `J ≤ G(k)`. The scheme `(G/P_λ)^J` is covered by open immersions
`i : C_{U_{-ν}}(J) ⟶ (G/P_λ)^J`, for suitable `ν`, sending the identity to a given `k`-point. An
open immersion induces isomorphisms of local rings, and the local ring of `C_{U_{-ν}}(J)` at the
identity is the localisation of its coordinate ring at the augmentation ideal. So the invariants of
the local ring at the given point are those computed in
`AlgGroups.Structure.FlagVariety.LocalRing`.

## Main results

* `exists_isLocalisation_stalk_of_isOpenImmersion`: for a Hopf algebra `B` and an open immersion
  `i : Spec B ⟶ Y`, the stalk of `Y` at `i(1)` is a localisation of `B` at the augmentation ideal.
* `finrank_cotangentSpace_and_ringKrullDim_stalk`: if `i : C_{U_{-ν}}(J) ⟶ Y` is an open immersion
  and `y = i(1)`, then the tangent space of `Y` at `y` has dimension `dim (Lie G)^J ∩ Lie U_{-ν}`,
  and the local dimension of `Y` at `y` is `dim C_{U_{-ν}}(J)`.
-/

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory WithConv
open scoped CategoryTheory.MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

section Stalk

variable {k B : Type u} [Field k] [CommRing B] [HopfAlgebra k B]

/-- The identity of `Spec B`, as a point of the underlying space, is the augmentation ideal. -/
private lemma asIdeal_one_left (z : (𝟙_ (Over (Spec ↧k))).left) :
    PrimeSpectrum.asIdeal ((η[Spec[k] B]).left z : Spec ↧B) = augIdeal k B := by
  have hz : z = IsLocalRing.closedPoint k := Subsingleton.elim (α := PrimeSpectrum k) _ _
  subst hz
  change (IsLocalRing.maximalIdeal k).comap (Bialgebra.counitAlgHom k B).toRingHom = _
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl

/-- Let `f : Spec R ⟶ Z` be an open immersion and `b` a point of `Spec R` with prime ideal `𝔭`. Then
the stalk of `Z` at `f(b)` is a localisation of `R` at `𝔭`. -/
private lemma exists_isLocalisation_stalk {R : Type u} [CommRing R] {Z : Scheme.{u}}
    (f : Spec ↧R ⟶ Z) [IsOpenImmersion f] (b : Spec ↧R) (p : Ideal R) [hp : p.IsPrime]
    (hb : PrimeSpectrum.asIdeal b = p) :
    ∃ _ : Algebra R (Z.presheaf.stalk (f b)),
      IsLocalization.AtPrime (Z.presheaf.stalk (f b)) p := by
  subst hb
  let e : (Spec ↧R).presheaf.stalk b ≃+* Z.presheaf.stalk (f b) :=
    (asIso (f.stalkMap b)).commRingCatIsoToRingEquiv.symm
  let : Algebra R ((Spec ↧R).presheaf.stalk b) := StructureSheaf.stalkAlgebra R b
  have hloc : IsLocalization.AtPrime ((Spec ↧R).presheaf.stalk b) (PrimeSpectrum.asIdeal b) :=
    StructureSheaf.IsLocalization.to_stalk R b
  let alg : Algebra R (Z.presheaf.stalk (f b)) :=
    (e.toRingHom.comp (algebraMap R ((Spec ↧R).presheaf.stalk b))).toAlgebra
  exact ⟨alg, IsLocalization.isLocalization_of_algEquiv (PrimeSpectrum.asIdeal b).primeCompl
    (AlgEquiv.ofCommutes e fun _ => rfl)⟩

/-- **The local ring at the identity of a chart.** Let `Spec B` be an affine group scheme over a
field and `i : Spec B ⟶ Y` an open immersion. Then the stalk of `Y` at `y = i(1)` is a localisation
of `B` at the augmentation ideal. -/
theorem exists_isLocalisation_stalk_of_isOpenImmersion {Y : Over (Spec ↧k)}
    (i : Spec[k] B ⟶ Y) (hi : IsOpenImmersion i.left) (y : Y.left)
    (hy : y ∈ Set.range (η[Spec[k] B] ≫ i).left) :
    ∃ _ : Algebra B (Y.left.presheaf.stalk y),
      IsLocalization.AtPrime (Y.left.presheaf.stalk y) (augIdeal k B) := by
  obtain ⟨z, rfl⟩ := hy
  have : IsOpenImmersion (Y := Y.left) (X := Spec ↧B) i.left := hi
  exact exists_isLocalisation_stalk (Z := Y.left) i.left _ (augIdeal k B) (asIdeal_one_left z)

end Stalk

section Chart

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

/-- **Tangent space and local dimension.** Let `i : C_{U_{-ν}}(J) ⟶ Y` be an open immersion and let
`y` be the closed point of `Y` underlying the `k`-point `x = i(1)`. In the application `Y` is
`(G/P_λ)^J`, and such an `i` exists for every `k`-point `x` and a suitable `ν`.

* The first number is the dimension of the tangent space of `Y` at `y`, i.e. of the dual of the
  cotangent space `𝔪_y/𝔪_y²` over the residue field. It equals `dim (Lie G)^J ∩ Lie U_{-ν}`, which
  is `dim Lie(U_{-ν})^J`.
* The second number is the local dimension of `Y` at `y`, i.e. the Krull dimension of the local
  ring of `Y` at `y`. It equals `dim C_{U_{-ν}}(J)`.

The first statement is an equality of dimensions only: no identification of the tangent space with
`Lie(U_{-ν})^J` is claimed. -/
theorem finrank_cotangentSpace_and_ringKrullDim_stalk
    {ν : Cocharacter k (Spec[k] A)}
    {J : Subgroup (WithConv (A →ₐ[k] k))} {Y : Over (Spec ↧k)}
    (i : (unipotentFixedScheme ν.neg J).carrier ⟶ Y) [IsOpenImmersion i.left]
    (x : 𝟙_ (Over (Spec ↧k)) ⟶ Y) (hx : η ≫ i = x) (y : Y.left) (hy : y ∈ Set.range x.left) :
    Module.finrank (IsLocalRing.ResidueField (Y.left.presheaf.stalk y))
        (IsLocalRing.CotangentSpace (Y.left.presheaf.stalk y)) =
      Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k)
        (dynamicUnipotentIdeal k A ν.neg) : Submodule k (PointDerivation k A)) ∧
    ringKrullDim (Y.left.presheaf.stalk y) =
      algDim (A ⧸ (dynamicUnipotentIdeal k A ν.neg ⊔ centraliserPtsIdeal J)) := by
  subst hx
  obtain ⟨_, _⟩ := exists_isLocalisation_stalk_of_isOpenImmersion (k := k)
    (B := A ⧸ (dynamicUnipotentIdeal k A ν.neg ⊔ centraliserPtsIdeal J)) i
    ‹IsOpenImmersion i.left› y hy
  exact ⟨finrank_cotangentSpace_localisation_cellFixed ν.neg J _,
    ringKrullDim_localisation_cellFixed ν.neg J _⟩

end Chart

end GroupScheme

end AlgebraicGeometry
