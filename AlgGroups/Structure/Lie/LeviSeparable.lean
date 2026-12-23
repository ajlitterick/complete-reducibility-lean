/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Lie.FixedUnipotent

/-!
# Fixed points and centralisers on the group side

For `k = k̄`, `A` of finite type, a cocharacter `λ` and `J ≤ L_λ(k)`:

* `algDim_centraliser_eq_add_add`: `dim C_G(J) = dim Q_{-λ}^J + dim C_L(J) + dim Q_λ^J`, where
  `X^J = X ∩ C_G(J)` scheme-theoretically.
* `finrank_lieFixed_sub_algDim_centraliser`: the defect `dim (Lie G)^J - dim C_G(J)` is the sum of
  the defects `dim (Lie X)^J - dim X^J` over `X = Q_{-λ}, L_λ, Q_λ`.
* `isSeparablePts_iff_levi`: if `dim Q_{±λ}^J = dim (Lie Q_{±λ})^J`, then `J` is separable in `G`
  iff `dim (Lie L_λ)^J = dim C_L(J)`.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv

namespace AlgebraicGeometry

namespace GroupScheme

section LeviSeparable

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- `algDim (A ⧸ (I ⊔ X)) = algDim ((A ⧸ I) ⧸ X·(A ⧸ I))`. -/
lemma algDim_quot_map_mk (I X : Ideal A) :
    algDim ((A ⧸ I) ⧸ X.map (Ideal.Quotient.mk I)) = algDim (A ⧸ (I ⊔ X)) :=
  algDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup I X)

/-- Inserting a radical: `algDim (A ⧸ (X ⊔ I)) = algDim (A ⧸ (I.radical ⊔ X))`. -/
lemma algDim_sup_eq_radical_sup (I X : Ideal A) :
    algDim (A ⧸ (X ⊔ I)) = algDim (A ⧸ (I.radical ⊔ X)) := by
  have hrad : (X ⊔ I).radical = (I.radical ⊔ X).radical := by
    rw [Ideal.radical_sup, Ideal.radical_sup I.radical, Ideal.radical_idem, sup_comm]
  rw [← algDim_quotient_radical (X ⊔ I), hrad, algDim_quotient_radical]

variable [IsAlgClosed k] [Algebra.FiniteType k A]

/-- **Open cell in a closed subgroup.** For a reduced closed subgroup `H = Spec (A ⧸ I)` through
which `λ` factors: `dim H = dim (H ∩ U_G(-λ)) + dim (H ∩ L_G(λ)) + dim (H ∩ U_G(λ))`. -/
theorem algDim_quot_eq_add_add (I : Ideal A) [I.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I)]
    (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c) :
    algDim (A ⧸ I) =
      algDim (A ⧸ (I ⊔ dynamicUnipotentIdeal k A c.neg)) +
        algDim (A ⧸ (I ⊔ dynamicLeviIdeal k A c)) +
        algDim (A ⧸ (I ⊔ dynamicUnipotentIdeal k A c)) := by
  have _ : Algebra.FiniteType k (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  have h := algDim_dynamicUnipotent_neg_add_levi_add_pos (k := k) (A := A ⧸ I)
    (cocharRestrict I c hc)
  rw [← cocharRestrict_neg I c hc, ← map_mk_dynamicUnipotentIdeal I c.neg (CocharFactorsThrough.neg I hc),
    ← map_mk_dynamicLeviIdeal I c hc, ← map_mk_dynamicUnipotentIdeal I c hc,
    algDim_quot_map_mk, algDim_quot_map_mk, algDim_quot_map_mk] at h
  exact h.symm

/-- **Dimension of `C_G(J)`.** For `J ≤ L_λ(k)`:
`dim C_G(J) = dim Q_{-λ}^J + dim C_L(J) + dim Q_λ^J`. -/
theorem algDim_centraliser_eq_add_add
    {c : Cocharacter k (Spec[k] A)} {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : J ≤ leviSubgroup k k c) :
    algDim (A ⧸ centraliserPtsIdeal J) =
      algDim (A ⧸ (dynamicUnipotentIdeal k A c.neg ⊔ centraliserPtsIdeal J)) +
        algDim (A ⧸ (dynamicLeviIdeal k A c ⊔ centraliserPtsIdeal J)) +
        algDim (A ⧸ (dynamicUnipotentIdeal k A c ⊔ centraliserPtsIdeal J)) := by
  have _ : _root_.IsReduced (A ⧸ (centraliserPtsIdeal J).radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  rw [← algDim_quotient_radical (centraliserPtsIdeal J),
    algDim_sup_eq_radical_sup (centraliserPtsIdeal J) (dynamicUnipotentIdeal k A c.neg),
    algDim_sup_eq_radical_sup (centraliserPtsIdeal J) (dynamicLeviIdeal k A c),
    algDim_sup_eq_radical_sup (centraliserPtsIdeal J) (dynamicUnipotentIdeal k A c)]
  exact algDim_quot_eq_add_add _ c (cocharFactorsThrough_radical_centraliserPtsIdeal hJ)

/-- **The separability defect.** For `J ≤ L_λ(k)`, the defect `dim (Lie G)^J - dim C_G(J)` is the
sum of the defects `dim (Lie X)^J - dim X^J` for `X = Q_{-λ}, L_λ, Q_λ`. -/
theorem finrank_lieFixed_sub_algDim_centraliser
    {c : Cocharacter k (Spec[k] A)} {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : J ≤ leviSubgroup k k c) :
    (Module.finrank k (lieFixed J) : ℤ) - algDim (A ⧸ centraliserPtsIdeal J) =
      ((Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k)
          (dynamicUnipotentIdeal k A c.neg) : Submodule k (PointDerivation k A)) : ℤ) -
        algDim (A ⧸ (dynamicUnipotentIdeal k A c.neg ⊔ centraliserPtsIdeal J))) +
      ((Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k)
          (dynamicLeviIdeal k A c) : Submodule k (PointDerivation k A)) : ℤ) -
        algDim (A ⧸ (dynamicLeviIdeal k A c ⊔ centraliserPtsIdeal J))) +
      ((Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k)
          (dynamicUnipotentIdeal k A c) : Submodule k (PointDerivation k A)) : ℤ) -
        algDim (A ⧸ (dynamicUnipotentIdeal k A c ⊔ centraliserPtsIdeal J))) := by
  rw [finrank_lieFixed_eq_add_add hJ, algDim_centraliser_eq_add_add hJ]
  push_cast
  ring

/-- **Separability criterion**. For `J ≤ L_λ(k)` with `dim Q_{±λ}^J = dim (Lie Q_{±λ})^J`,
the action of `J` on `G` is separable iff
`dim (Lie L_λ)^J = dim C_L(J)`. -/
theorem isSeparablePts_iff_levi
    {c : Cocharacter k (Spec[k] A)} {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : J ≤ leviSubgroup k k c)
    (hneg : algDim (A ⧸ (dynamicUnipotentIdeal k A c.neg ⊔ centraliserPtsIdeal J)) =
      Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k)
        (dynamicUnipotentIdeal k A c.neg) : Submodule k (PointDerivation k A)))
    (hpos : algDim (A ⧸ (dynamicUnipotentIdeal k A c ⊔ centraliserPtsIdeal J)) =
      Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k)
        (dynamicUnipotentIdeal k A c) : Submodule k (PointDerivation k A))) :
    IsSeparablePts J ↔
      Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k)
        (dynamicLeviIdeal k A c) : Submodule k (PointDerivation k A)) =
        algDim (A ⧸ (dynamicLeviIdeal k A c ⊔ centraliserPtsIdeal J)) := by
  rw [isSeparablePts_iff_algDim_eq_finrank, algDim_quotient_radical,
    algDim_centraliser_eq_add_add hJ, finrank_lieFixed_eq_add_add hJ, hneg, hpos]
  omega

end LeviSeparable

end GroupScheme

end AlgebraicGeometry
