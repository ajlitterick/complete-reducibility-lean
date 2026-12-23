/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.RootSubgroups.SL2Diff
import AlgGroups.Structure.Lie.FormComplement
import AlgGroups.Structure.Lie.WeightSpaceMap

/-!
# The value of an invariant form on a root pair

Let `b` be an `Ad(G(k))`-invariant bilinear form on `Lie G` and `K = Spec (A ⧸ IK)` a connected
reductive closed subgroup with maximal torus `T_K`.  For a root `η` of `K` and a cocharacter `c` of
`G` which, as a cocharacter of `K`, is a cocharacter `γ` of `T_K` realising `η^∨`, we have
`2 b(D_η, c₀ D_{-η}) = b(dc(1), dc(1))` for a nonzero scalar `c₀`, where `D_{±η}` span the Lie
algebras of the root subgroups `U_{±η}` of `K` (this is `2 b(e, f) = b(h, h)` from `[e, f] = h`,
`[f, h] = 2 f` and `ad`-invariance).

* `subgroupLieMap_cocharDer`: `d(γ)(1) ∈ Lie K` maps to `dc(1) ∈ Lie G` when `c` extends `γ`.
* `exists_two_mul_bilin_eq_of_coroot`: the identity above, with `x ∈ Lie U_η`, `y ∈ Lie U_{-η}`.
* `exists_cochar_map_of_subgroup`: every cocharacter of `K` is a cocharacter of `G`.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- A cocharacter `γ` of `K = Spec (A ⧸ IK)` is a cocharacter `c` of `G` (its comorphism is
`cocharAlg γ ∘ (A → A ⧸ IK)`). -/
theorem exists_cochar_map_of_subgroup (IK : Ideal A) [IK.IsHopfIdeal k]
    (γ : Cocharacter k (Spec[k] (A ⧸ IK))) :
    ∃ c : Cocharacter k (Spec[k] A),
      ∀ a, cocharAlg k c a = cocharAlg k γ (Ideal.Quotient.mk IK a) :=
  ⟨Cocharacter.map k (ofBialgHom (Bialgebra.Quotient.mkBialgHom (R := k) IK)) γ, fun a =>
    AlgHom.congr_fun (cocharAlg_map (Bialgebra.Quotient.mkBialgHom (R := k) IK) γ) a⟩

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- The differential of a cocharacter of `K` carried into `Lie G`. -/
theorem subgroupLieMap_cocharDer (IK : Ideal A) [IK.IsHopfIdeal k]
    (γ : Cocharacter k (Spec[k] (A ⧸ IK)))
    (c : Cocharacter k (Spec[k] A))
    (hc : ∀ a, cocharAlg k c a = cocharAlg k γ (Ideal.Quotient.mk IK a)) :
    subgroupLieMap k IK (cocharDer k γ) = cocharDer k c := by
  ext a
  rw [subgroupLieMap_apply, cocharDer_apply, cocharDer_apply, hc]

variable [IsDomain A]

omit [IsDomain A] in
/-- **`2 b(e, f) = b(h, h)`** for the root `η` of `K` (see the module docstring). -/
theorem exists_two_mul_bilin_eq_of_coroot
    (b : LinearMap.BilinForm k (PointDerivation k A))
    (hb : ∀ (g : WithConv (A →ₐ[k] k)) (x y : PointDerivation k A), b (Ad g x) (Ad g y) = b x y)
    (IK : Ideal A) [IK.IsHopfIdeal k] [IsDomain (A ⧸ IK)]
    (hKred : IsReductive k (Spec[k] (A ⧸ IK)))
    (TK : Ideal (A ⧸ IK)) [TK.IsHopfIdeal k] [IsDomain ((A ⧸ IK) ⧸ TK)] (hT : IsMaxTorusIdeal k (A ⧸ IK) TK)
    {η : CharLattice k TK} (hη : η ∈ rootSet TK hT.isTorus)
    (γ : Cocharacter k (Spec[k] (A ⧸ IK))) (hγ : CocharFactorsThrough TK γ)
    (hγη : cocharLatticeOf TK γ hγ =
      (weylRootDatum TK hKred hT).coroot η)
    (c : Cocharacter k (Spec[k] A))
    (hc : ∀ a, cocharAlg k c a = cocharAlg k γ (Ideal.Quotient.mk IK a)) :
    ∃ x ∈ pointDerivationKill (k := k)
        ((rootSubgroupIdeal TK hT η).comap (Ideal.Quotient.mk IK)),
      ∃ y ∈ pointDerivationKill (k := k)
        ((rootSubgroupIdeal TK hT (-η)).comap (Ideal.Quotient.mk IK)),
      2 * b x y = b (cocharDer k c) (cocharDer k c) := by
  let φ := subgroupLieMap k IK
  let b' : LinearMap.BilinForm k (PointDerivation k (A ⧸ IK)) := b.compl₁₂ φ φ
  have hb' : ∀ (g : WithConv ((A ⧸ IK) →ₐ[k] k)) (x y : PointDerivation k (A ⧸ IK)),
      b' (Ad g x) (Ad g y) = b' x y := by
    intro g x y
    simp only [b', LinearMap.compl₁₂_apply, φ, subgroupLieMap_Ad, hb]
  obtain ⟨c0, hc0, hm, -, hsl⟩ := exists_sl2Hom TK hKred hT hη
  obtain ⟨ψ, -, -, -, hE, hF, hH⟩ := hsl γ hγ hγη
  set e := rootDer TK hKred hT hη
  set f := c0 • rootDer TK hKred hT (neg_mem_rootSet TK hKred hT hη)
  set h := cocharDer k γ
  have hef : ⁅e, f⁆ = h := by
    rw [← hE, ← hF, ← hH, ← PointDerivation.map_lie, SL2.lie_lieE_lieF]
  have hhf : ⁅h, f⁆ = -((2 : k) • f) := by
    rw [← hF, ← hH, ← PointDerivation.map_lie, SL2.lie_lieH_lieF, map_neg, map_smul]
  have key := PointDerivation.lie_left_eq_lie_right_of_Ad_invariant b' hb' e f h
  rw [hef, ← lie_skew f h, hhf, neg_neg, map_smul] at key
  refine ⟨φ e, ?_, φ f, ?_, ?_⟩
  · rw [← map_subgroupLieMap_pointDerivationKill]
    exact Submodule.mem_map_of_mem (rootDer_mem_pointDerivationKill TK hKred hT hη)
  · rw [← map_subgroupLieMap_pointDerivationKill]
    refine Submodule.mem_map_of_mem (Submodule.smul_mem _ _ ?_)
    exact rootDer_mem_pointDerivationKill TK hKred hT (neg_mem_rootSet TK hKred hT hη)
  · have : b (cocharDer k c) (cocharDer k c) = b' h h := by
      simp only [b', LinearMap.compl₁₂_apply, φ, h, subgroupLieMap_cocharDer IK γ c hc]
    rw [this, key]
    simp only [b', LinearMap.compl₁₂_apply, smul_eq_mul]

end GroupScheme
end AlgebraicGeometry
