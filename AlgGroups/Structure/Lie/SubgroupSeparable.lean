/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Lie.SubgroupRoots
import AlgGroups.Structure.Lie.LeviSeparable

/-!
# Separability in a closed subgroup

Let `K = Spec (A ⧸ I)` be a reduced closed subgroup of `G = Spec A` and `X ≤ K(k)`, with image `J`
in `G(k)`.

* `centraliserPtsIdeal_quotient`: the ideal of `C_K(X)` in `A ⧸ I` is the image of that of `C_G(J)`.
* `map_subgroupLieMap_lieFixed`: `Lie(K)^X`, carried into `Lie G`, is `Lie(G)^J ∩ Lie K`.
* `isSeparablePts_quotient_iff`: `X` is separable in `K` iff `dim (Lie(G)^J ∩ Lie K) = dim (K ∩ C_G(J))`.
* `isSeparablePts_levi_iff`: for a Levi subgroup `L = L_λ` and `X ≤ L(k)` with `dim Q_{±λ}^J = dim (Lie Q_{±λ})^J`,
  `X` is separable in `G` iff it is separable in `L`.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv

namespace AlgebraicGeometry
namespace GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

section Subgroup

variable (I : Ideal A) [I.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I)]
  (X : Subgroup (WithConv ((A ⧸ I) →ₐ[k] k)))

/-- The ideal of `C_K(X)` in `k[K] = A ⧸ I` is the image of the ideal of `C_G(X)`. -/
theorem centraliserPtsIdeal_quotient :
    centraliserPtsIdeal X =
      (centraliserPtsIdeal (X.map (kPointsPullHom (k := k)
        (Bialgebra.Quotient.mkBialgHom (R := k) I)))).map (Ideal.Quotient.mk I) := by
  rw [centraliserPtsIdeal, centraliserPtsIdeal, Ideal.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨g, hg, a, rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨_, ⟨_, Subgroup.mem_map_of_mem _ hg, a, rfl⟩, ?_⟩
    rw [map_sub]
    exact congrArg (· - Ideal.Quotient.mk I a) (mk_conjAlgEquiv_pointsPullHom I g a)
  · rintro ⟨_, ⟨_, ⟨g, hg, rfl⟩, a, rfl⟩, rfl⟩
    refine ⟨g, hg, Ideal.Quotient.mk I a, ?_⟩
    rw [map_sub]
    exact congrArg (· - Ideal.Quotient.mk I a) (mk_conjAlgEquiv_pointsPullHom I g a)

/-- `Lie(K)^X`, carried into `Lie G`, is `Lie(G)^X ∩ Lie K`. -/
theorem map_subgroupLieMap_lieFixed :
    (lieFixed X).map (subgroupLieMap k I) =
      lieFixed (X.map (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I))) ⊓
        pointDerivationKill (k := k) I := by
  ext D
  constructor
  · rintro ⟨D', hD', rfl⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨g, hg, rfl⟩
      have h := subgroupLieMap_Ad I g D'
      rw [hD' g hg] at h
      exact h.symm
    · rw [← range_subgroupLieMap]; exact ⟨D', rfl⟩
  · rintro ⟨h1, h2⟩
    rw [← range_subgroupLieMap] at h2
    obtain ⟨D', rfl⟩ := h2
    refine ⟨D', fun g hg => subgroupLieMap_injective I ?_, rfl⟩
    rw [subgroupLieMap_Ad]
    exact h1 _ (Subgroup.mem_map_of_mem _ hg)

/-- `X ≤ K(k)` is separable in `K` iff `dim (Lie(G)^X ∩ Lie K) = dim (K ∩ C_G(X))`. -/
theorem isSeparablePts_quotient_iff :
    IsSeparablePts X ↔
      Module.finrank k (lieFixed (X.map (kPointsPullHom (k := k)
          (Bialgebra.Quotient.mkBialgHom (R := k) I))) ⊓
        pointDerivationKill (k := k) I : Submodule k (PointDerivation k A)) =
      algDim (A ⧸ (I ⊔ centraliserPtsIdeal (X.map (kPointsPullHom (k := k)
          (Bialgebra.Quotient.mkBialgHom (R := k) I))))) := by
  rw [isSeparablePts_iff_algDim_eq_finrank, algDim_quotient_radical, centraliserPtsIdeal_quotient,
    algDim_quot_map_mk, ← map_subgroupLieMap_lieFixed, finrank_map_subgroupLieMap, eq_comm]

end Subgroup

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- The image in `G(k)` of a subgroup of `L_λ(k)`, for the closed subgroup `L_λ = Spec (A ⧸ I_L)`, lies in
`leviSubgroup k k λ`. -/
lemma map_kPointsPullHom_levi_le (c : Cocharacter k (Spec[k] A))
    (X : Subgroup (WithConv ((A ⧸ dynamicLeviIdeal k A c) →ₐ[k] k))) :
    X.map (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k)
      (dynamicLeviIdeal k A c))) ≤ leviSubgroup k k c := by
  rintro _ ⟨g, -, rfl⟩
  refine (killsIdeal_levi_iff (R := k) (c := c) k _).1 fun a ha => ?_
  change g.ofConv (Ideal.Quotient.mk _ a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

/-- **Separability in a Levi subgroup.** Let `L = L_λ` and `X ≤ L(k)`. If
`dim Q_{±λ}^X = dim (Lie Q_{±λ})^X`, then `X` is separable in `G` iff it is separable in `L`. -/
theorem isSeparablePts_levi_iff [_root_.IsReduced A] (c : Cocharacter k (Spec[k] A))
    [_root_.IsReduced (A ⧸ dynamicLeviIdeal k A c)]
    (X : Subgroup (WithConv ((A ⧸ dynamicLeviIdeal k A c) →ₐ[k] k)))
    (h : ∀ c' ∈ ({c, c.neg} : Set (Cocharacter k (Spec[k] A))),
      algDim (A ⧸ (dynamicUnipotentIdeal k A c' ⊔ centraliserPtsIdeal (X.map (kPointsPullHom (k := k)
          (Bialgebra.Quotient.mkBialgHom (R := k) (dynamicLeviIdeal k A c)))))) =
        Module.finrank k (lieFixed (X.map (kPointsPullHom (k := k)
            (Bialgebra.Quotient.mkBialgHom (R := k) (dynamicLeviIdeal k A c)))) ⊓
          pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c') :
          Submodule k (PointDerivation k A))) :
    IsSeparablePts (X.map (kPointsPullHom (k := k)
        (Bialgebra.Quotient.mkBialgHom (R := k) (dynamicLeviIdeal k A c)))) ↔ IsSeparablePts X := by
  rw [isSeparablePts_quotient_iff]
  refine isSeparablePts_iff_levi ?_ (h _ (Or.inr rfl)) (h _ (Or.inl rfl))
  exact map_kPointsPullHom_levi_le c X

end GroupScheme
end AlgebraicGeometry
