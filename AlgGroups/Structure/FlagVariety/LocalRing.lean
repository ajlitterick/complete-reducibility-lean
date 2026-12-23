/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Transporter.Cell
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.Height

/-!
# The local ring of an affine group scheme at the identity

Let `H = Spec B` be an affine group scheme of finite type over a field `k`, possibly nonreduced and
possibly disconnected, and let `𝔪 = augIdeal k B` be the maximal ideal of the identity. For a local
ring `S` which is a localisation of `B` at `𝔪` (for instance the stalk of `H` at the identity) we
compute the two invariants which decide whether `H` is smooth at the identity.

## Main results

* `bijective_mapCotangent_localisation`: for a maximal ideal `𝔪` of any commutative ring `R` and a
  localisation `S` of `R` at `𝔪`, with maximal ideal `𝔫`, the natural map `𝔪/𝔪² → 𝔫/𝔫²` is
  bijective.
* `finrank_cotangentSpace_localisation_augIdeal`: the cotangent space of `S` has dimension
  `dim Lie H`.
* `ringKrullDim_localisation_augIdeal`: over `k = k̄`, the Krull dimension of `S` is `dim H`.
* `finrank_cotangentSpace_localisation_cellFixed`, `ringKrullDim_localisation_cellFixed`: the case
  `H = C_Q(J)`, where `Q = U_G(λ)` and `J ≤ G(k)`. The two numbers are `dim (Lie G)^J ∩ Lie Q` and
  `dim C_Q(J)`.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u v

namespace AlgebraicGeometry

namespace GroupScheme

section Localization

variable {R : Type u} [CommRing R] (m : Ideal R) [m.IsMaximal]
  (S : Type v) [CommRing S] [Algebra R S] [IsLocalRing S] [IsLocalization.AtPrime S m]

/-- The maximal ideal of a localisation of `R` at `𝔪` lies over `𝔪`. -/
lemma le_comap_maximalIdeal_localisation :
    m ≤ (IsLocalRing.maximalIdeal S).comap (Algebra.ofId R S) := fun x hx =>
  (IsLocalization.AtPrime.to_map_mem_maximal_iff S m x).2 hx

/-- **Cotangent spaces and localisation.** For a localisation `S` of `R` at a maximal ideal `𝔪`,
with maximal ideal `𝔫`, the natural map `𝔪/𝔪² → 𝔫/𝔫²` is bijective. -/
theorem bijective_mapCotangent_localisation :
    Function.Bijective (Ideal.mapCotangent m (IsLocalRing.maximalIdeal S) (Algebra.ofId R S)
      (le_comap_maximalIdeal_localisation m S)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x, rfl⟩ := m.toCotangent_surjective x
    rw [Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq_zero] at hx
    rw [Ideal.toCotangent_eq_zero, ← Ideal.Quotient.eq_zero_iff_mem]
    apply (IsLocalization.AtPrime.equivQuotMaximalIdealPow m S 2).injective
    rw [map_zero, IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hx
  · intro y
    obtain ⟨y, rfl⟩ := (IsLocalRing.maximalIdeal S).toCotangent_surjective y
    obtain ⟨z, hz⟩ := (IsLocalization.AtPrime.equivQuotMaximalIdealPow m S 2).surjective
      (Ideal.Quotient.mk _ (y : S))
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk, Ideal.Quotient.eq] at hz
    have hx : x ∈ m := by
      rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff S m x]
      have := add_mem (Ideal.pow_le_self two_ne_zero hz) y.2
      rwa [sub_add_cancel] at this
    refine ⟨m.toCotangent ⟨x, hx⟩, ?_⟩
    rw [Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq]
    exact hz

end Localization

section Identity

variable {k B : Type u} [Field k] [CommRing B] [HopfAlgebra k B]

/-- The augmentation ideal of a Hopf algebra over a field is maximal. -/
instance isMaximal_augIdeal : (augIdeal k B).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun x =>
    ⟨algebraMap k B x, (Bialgebra.counitAlgHom k B).commutes x⟩

variable (k B) in
/-- **The cotangent space at the identity.** For `H = Spec B` an affine group scheme of finite type
over a field `k` and `S` a localisation of `B` at the augmentation ideal, the cotangent space of `S`
over its residue field has dimension `dim Lie H`. -/
theorem finrank_cotangentSpace_localisation_augIdeal [Algebra.FiniteType k B]
    (S : Type v) [CommRing S] [Algebra B S] [IsLocalRing S]
    [IsLocalization.AtPrime S (augIdeal k B)] :
    Module.finrank (IsLocalRing.ResidueField S) (IsLocalRing.CotangentSpace S) =
      Module.finrank k (PointDerivation k B) := by
  rw [← PointDerivation.finrank_cotangent_eq]
  let i : k →+* IsLocalRing.ResidueField S :=
    (IsLocalRing.residue S).comp ((algebraMap B S).comp (algebraMap k B))
  have hi : Function.Bijective i := by
    refine ⟨i.injective, fun y => ?_⟩
    obtain ⟨z, rfl⟩ :=
      (IsLocalization.AtPrime.equivQuotMaximalIdeal (augIdeal k B) S).surjective y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨Coalgebra.counit (R := k) b, ?_⟩
    change IsLocalization.AtPrime.equivQuotMaximalIdeal (augIdeal k B) S
      (Ideal.Quotient.mk _ (algebraMap k B (Coalgebra.counit (R := k) b))) = _
    congr 1
    rw [Ideal.Quotient.eq, mem_augIdeal]
    simp
  let j : (augIdeal k B).Cotangent ≃+ IsLocalRing.CotangentSpace S :=
    AddEquiv.ofBijective (Ideal.mapCotangent (augIdeal k B) (IsLocalRing.maximalIdeal S)
      (Algebra.ofId B S) (le_comap_maximalIdeal_localisation _ S)).toAddMonoidHom
      (bijective_mapCotangent_localisation (augIdeal k B) S)
  have hj : ∀ (r : k) (x : (augIdeal k B).Cotangent), j (r • x) = i r • j x := by
    intro r x
    rw [← algebraMap_smul B r x]
    refine (map_smul (Ideal.mapCotangent (augIdeal k B) (IsLocalRing.maximalIdeal S)
      (Algebra.ofId B S) (le_comap_maximalIdeal_localisation _ S)) (algebraMap k B r) x).trans ?_
    exact (algebraMap_smul S (algebraMap k B r) _).symm
  have h := lift_rank_eq_of_equiv_equiv i j hi hj
  simpa [Module.finrank] using (congrArg Cardinal.toNat h).symm

variable (k B) in
/-- **The local dimension at the identity.** For `H = Spec B` an affine group scheme of finite type
over `k = k̄` and `S` a localisation of `B` at the augmentation ideal, `dim S = dim H`. -/
theorem ringKrullDim_localisation_augIdeal [IsAlgClosed k] [Algebra.FiniteType k B]
    (S : Type v) [CommRing S] [Algebra B S] [IsLocalization.AtPrime S (augIdeal k B)] :
    ringKrullDim S = algDim B := by
  have : Nontrivial B := (Bialgebra.counitAlgHom k B).toRingHom.domain_nontrivial
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (augIdeal k B) S,
    ← ringKrullDim_eq_algDim (k := k) (A := B), ← height_ker_one (k := k) (A := B)]
  rfl

end Identity

section CellFixed

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  (c : Cocharacter k (Spec[k] A)) (J : Subgroup (WithConv (A →ₐ[k] k)))

omit [Algebra.FiniteType k A] in
/-- **`Lie C_Q(J) = (Lie G)^J ∩ Lie Q`** (dimensions), for `Q = U_G(λ)` and `J ≤ G(k)`. -/
theorem finrank_pointDerivation_cellFixed :
    Module.finrank k
        (PointDerivation k (A ⧸ (dynamicUnipotentIdeal k A c ⊔ centraliserPtsIdeal J))) =
      Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k)
        (dynamicUnipotentIdeal k A c) : Submodule k (PointDerivation k A)) := by
  rw [(pointDerivationQuotEquiv (k := k)
      (dynamicUnipotentIdeal k A c ⊔ centraliserPtsIdeal J)).finrank_eq,
    pointDerivationKill_sup, pointDerivationKill_centraliserPtsIdeal, inf_comm]

/-- **The cotangent space of `C_Q(J)` at the identity**, for `Q = U_G(λ)` and `J ≤ G(k)`: it has
dimension `dim (Lie G)^J ∩ Lie Q`. Here `S` is any localisation of `k[C_Q(J)]` at the augmentation
ideal. -/
theorem finrank_cotangentSpace_localisation_cellFixed (S : Type v) [CommRing S]
    [Algebra (A ⧸ (dynamicUnipotentIdeal k A c ⊔ centraliserPtsIdeal J)) S] [IsLocalRing S]
    [IsLocalization.AtPrime S
      (augIdeal k (A ⧸ (dynamicUnipotentIdeal k A c ⊔ centraliserPtsIdeal J)))] :
    Module.finrank (IsLocalRing.ResidueField S) (IsLocalRing.CotangentSpace S) =
      Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k)
        (dynamicUnipotentIdeal k A c) : Submodule k (PointDerivation k A)) := by
  rw [finrank_cotangentSpace_localisation_augIdeal k
    (A ⧸ (dynamicUnipotentIdeal k A c ⊔ centraliserPtsIdeal J)) S,
    finrank_pointDerivation_cellFixed]

/-- **The local dimension of `C_Q(J)` at the identity** is `dim C_Q(J)`, for `k = k̄`,
`Q = U_G(λ)` and `J ≤ G(k)`. -/
theorem ringKrullDim_localisation_cellFixed [IsAlgClosed k] (S : Type v) [CommRing S]
    [Algebra (A ⧸ (dynamicUnipotentIdeal k A c ⊔ centraliserPtsIdeal J)) S]
    [IsLocalization.AtPrime S
      (augIdeal k (A ⧸ (dynamicUnipotentIdeal k A c ⊔ centraliserPtsIdeal J)))] :
    ringKrullDim S = algDim (A ⧸ (dynamicUnipotentIdeal k A c ⊔ centraliserPtsIdeal J)) :=
  ringKrullDim_localisation_augIdeal k
    (A ⧸ (dynamicUnipotentIdeal k A c ⊔ centraliserPtsIdeal J)) S

end CellFixed

end GroupScheme

end AlgebraicGeometry
