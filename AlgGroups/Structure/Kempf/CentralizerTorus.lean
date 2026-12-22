import AlgGroups.Structure.CocharImage
import AlgGroups.Structure.CentralizerE
import AlgGroups.Structure.Transporter.Cell

/-!
# A cocharacter centralising `J` and a maximal torus of `C_G(J)°` factors through that torus

Let `k` be algebraically closed, `G = Spec A` an affine algebraic group over `k`, `X ≤ G(k)` a
subgroup, `C = C_G(X)°` the identity component of its centraliser, and `S` a maximal torus of `C`.
If `γ` is a cocharacter of `G` with `X ≤ L_γ = C_G(γ)` and `S ≤ L_γ`, then `γ` factors through `S`,
i.e. `γ ∈ Y(S)`.

The usual argument is: `γ(k*)` and `S` commute, so `γ(k*) S` is
a torus centralising `X`, hence lies in `C`; by maximality `γ(k*) S = S`. Here we avoid forming the product torus: `γ` centralises `X`, so
it is a cocharacter of `C` (`cocharFactorsThrough_of_forall_isDomain`); inside the connected group
`C` the maximal torus `S` lies in the Levi subgroup `L_C(γ)`, and a cocharacter whose Levi
subgroup contains a maximal torus factors through it
(`cocharFactorsThrough_of_dynamicLeviIdeal_le`).
No reductivity of `G` is needed.

## Conventions

* `C = Spec (A ⧸ JC)` with `JC` a Hopf ideal and `A ⧸ JC` a domain. In the general theorem, the
  property used of `C` is only that it contains `C_G(X)°`, in the form of
  `cocharFactorsThrough_of_forall_isDomain`: `JC ≤ I` for every Hopf ideal `I` with `A ⧸ I` a
  domain and `centralizerPtsIdeal X ≤ I`.
* `S = Spec ((A ⧸ JC) ⧸ I)` with `IsMaxTorusIdeal k (A ⧸ JC) I` (a maximal torus of `C`, minimal
  among torus ideals of `A ⧸ JC`); its ideal in `A` is `I.comap (Ideal.Quotient.mk JC)`.
* `X ≤ L_γ` is `∀ λ, ∀ x ∈ X, Commute x (γ λ)`; `S ≤ L_γ` is
  `dynamicLeviIdeal k A γ ≤ I.comap (Ideal.Quotient.mk JC)`.

## Main results

* `cocharFactorsThrough_maxTorus_of_centralizes`: the general statement above.
* `cocharFactorsThrough_maxTorus_centralizerIdentity`: the same with `C` the library's identity
  component of the centraliser, `JC = centralizerIdentityIdeal k A X` (CentralizerE.lean).
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- **A cocharacter centralising `X` and a maximal torus `S` of `C ⊇ C_G(X)°` factors through
`S`**. Here `C = Spec (A ⧸ JC)` is a connected closed
subgroup containing every connected closed subgroup of `C_G(X)` (hypothesis `hJC`), `S` is a
maximal torus of `C` given by `IsMaxTorusIdeal k (A ⧸ JC) I`, and `γ` centralises `X` and `S`. -/
theorem cocharFactorsThrough_maxTorus_of_centralizes [Algebra.FiniteType k A]
    (X : Subgroup (WithConv (A →ₐ[k] k))) (JC : Ideal A) [JC.IsHopfIdeal k] [IsDomain (A ⧸ JC)]
    (hJC : ∀ I : Ideal A, I.IsHopfIdeal k → IsDomain (A ⧸ I) → centralizerPtsIdeal X ≤ I →
      JC ≤ I)
    {I : Ideal (A ⧸ JC)} (hS : IsMaxTorusIdeal k (A ⧸ JC) I)
    (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hX : ∀ lam : kˣ, ∀ x ∈ X, Commute x (cocharEval (k := k) γ lam))
    (hSγ : dynamicLeviIdeal k A γ ≤ I.comap (Ideal.Quotient.mk JC)) :
    CocharFactorsThrough (I.comap (Ideal.Quotient.mk JC)) γ := by
  have _ : Algebra.FiniteType k (A ⧸ JC) := finiteType_quotient JC
  have _ := hS.isDomain
  have hc : CocharFactorsThrough JC γ := cocharFactorsThrough_of_forall_isDomain X γ hX JC hJC
  set γ' := cocharRestrict JC γ hc with hγ'
  set ι := pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) JC) k
  have hι : Function.Injective ι := kPointsPullHom_mk_injective JC
  have hev : ∀ lam : kˣ, ι (cocharEval (k := k) γ' lam) = cocharEval (k := k) γ lam :=
    pointsPullHom_cocharEval_cocharRestrict JC γ hc
  -- `S ≤ L_C(γ')`
  have hle : dynamicLeviIdeal k (A ⧸ JC) γ' ≤ I := by
    refine le_of_forall_killsIdeal (k := k) _ I fun g hg => ?_
    refine (killsIdeal_dynamicLeviIdeal_iff_commute γ' g).mpr fun lam => hι ?_
    have hg' : KillsIdeal k A (dynamicLeviIdeal k A γ) (ι g) := fun a ha => by
      rw [pointsPullHom_ofConv_apply]
      exact hg _ (hSγ ha)
    rw [map_mul, map_mul, hev]
    exact (killsIdeal_dynamicLeviIdeal_iff_commute γ (ι g)).mp hg' lam
  have h' : CocharFactorsThrough I γ' := cocharFactorsThrough_of_dynamicLeviIdeal_le γ' hS hle
  rw [cocharFactorsThrough_iff_forall_cocharEval] at h' ⊢
  intro lam a ha
  rw [← hev, pointsPullHom_ofConv_apply]
  exact h' lam _ ha

/-- The library's `C_G(X)° = centralizerIdentityIdeal k A X` contains every connected closed
subgroup of the scheme-theoretic centraliser `Spec (A ⧸ centralizerPtsIdeal X)`. -/
lemma centralizerIdentityIdeal_le_of_centralizerPtsIdeal_le [Algebra.FiniteType k A]
    (X : Subgroup (WithConv (A →ₐ[k] k))) (I : Ideal A) (_ : I.IsHopfIdeal k)
    (_ : IsDomain (A ⧸ I)) (hI : centralizerPtsIdeal X ≤ I) :
    centralizerIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k))) ≤ I := by
  have _ : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp inferInstance
  refine centralizerIdentityIdeal_le k A _ I fun g hg => ?_
  have h := (killsIdeal_centralizerPtsIdeal_iff X g).mp fun a ha => hg a (hI ha)
  rw [Subgroup.mem_centralizer_iff]
  intro x hx
  have hx' := h x hx
  have hpt : ptT k x = x := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro y
    rw [convPost_ofConv_apply]; rfl
  rw [hpt, mul_inv_eq_iff_eq_mul] at hx'
  exact hx'

/-- **A cocharacter centralising `X` and `S` factors through `S`.** Let `C = C_G(X)°` (the library's
`centralizerIdentityIdeal k A X`) and `S` a maximal torus of `C`. If the cocharacter `γ`
centralises `X` and `S`, then `γ` factors through `S`. -/
theorem cocharFactorsThrough_maxTorus_centralizerIdentity [Algebra.FiniteType k A]
    (X : Subgroup (WithConv (A →ₐ[k] k)))
    {I : Ideal (A ⧸ centralizerIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k))))}
    (hS : IsMaxTorusIdeal k (A ⧸ centralizerIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k)))) I)
    (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hX : ∀ lam : kˣ, ∀ x ∈ X, Commute x (cocharEval (k := k) γ lam))
    (hSγ : dynamicLeviIdeal k A γ ≤
      I.comap (Ideal.Quotient.mk (centralizerIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k)))))) :
    CocharFactorsThrough
      (I.comap (Ideal.Quotient.mk (centralizerIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k))))))
      γ :=
  cocharFactorsThrough_maxTorus_of_centralizes X _
    (centralizerIdentityIdeal_le_of_centralizerPtsIdeal_le X) hS γ hX hSγ

end GroupScheme
end AlgebraicGeometry
