import AlgGroups.Structure.CocharImage
import AlgGroups.Structure.Regular
import AlgGroups.Structure.Reflections
import AlgGroups.Structure.RootSubgroups.ProductIso
import AlgGroups.Structure.Lie.Cochar

/-!
# The Lie algebra of a closed subgroup inside `Lie G`

For a closed subgroup `K = Spec (A ⧸ J)` of `G = Spec A`, the point derivations of `A ⧸ J`
are carried into `Lie G = PointDerivation k A` by composing with `A → A ⧸ J`. This file sets up
that map and transports to `Lie G` the facts about `K` that are proved intrinsically for `K`:
its Lie subalgebras, the adjoint action of `K(k)`, its unipotent subgroups `U_K(λ)` and its
root decomposition.

## Main results

* `subgroupLieMap J : Lie K →ₗ Lie G`, injective with image `Lie K = pointDerivationKill J`.
* `map_subgroupLieMap_pointDerivationKill`: the image of `Lie (Spec ((A ⧸ J) ⧸ I))` is
  `Lie (Spec (A ⧸ I'))` with `I'` the preimage of `I`.
* `map_subgroupLieMap_dynamicUnipotentIdeal`: `Lie U_K(λ) = Lie K ∩ Lie U_G(λ)` inside `Lie G`.
* `subgroupLieMap_Ad`: the map intertwines `Ad` of `K(k)` with `Ad` of its image in `G(k)`.
* `subgroupRootSet`: the roots of a closed subgroup containing `T`, as characters of `T`.
* `map_subgroupLieMap_dynamicUnipotentIdeal_eq_iSup`, `finrank_map_subgroupLieMap_pdWeightSpace`:
  the root decomposition of `Lie U_K(λ)` for `λ` in a maximal torus `T_K` of a connected reductive
  `K`, and the one-dimensionality of the root spaces of `K`, carried into `Lie G`.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry

namespace GroupScheme

variable {k : Type u} [Field k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A]

section Map

variable (J : Ideal A) [J.IsHopfIdeal k]

variable (k) in
/-- `Lie K → Lie G` for `K = Spec (A ⧸ J)`: precomposition with `A → A ⧸ J`. -/
noncomputable def subgroupLieMap : PointDerivation k (A ⧸ J) →ₗ[k] PointDerivation k A :=
  (pointDerivationKill (k := k) J).subtype ∘ₗ (pointDerivationQuotEquiv (k := k) J).toLinearMap

@[simp]
lemma subgroupLieMap_apply (D : PointDerivation k (A ⧸ J)) (a : A) :
    subgroupLieMap k J D a = D (Ideal.Quotient.mk J a) := rfl

lemma subgroupLieMap_injective : Function.Injective (subgroupLieMap k J) :=
  Subtype.val_injective.comp (pointDerivationQuotEquiv (k := k) J).injective

lemma subgroupLieMap_symm (D : PointDerivation k A) (hD : D ∈ pointDerivationKill (k := k) J) :
    subgroupLieMap k J ((pointDerivationQuotEquiv (k := k) J).symm ⟨D, hD⟩) = D := by
  simp only [subgroupLieMap, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, Submodule.subtype_apply]

/-- `Lie (Spec ((A ⧸ J) ⧸ I))`, carried into `Lie G`, is `Lie (Spec (A ⧸ I'))` for the preimage
`I'` of `I` in `A`. -/
theorem map_subgroupLieMap_pointDerivationKill (I : Ideal (A ⧸ J)) :
    (pointDerivationKill (k := k) I).map (subgroupLieMap k J) =
      pointDerivationKill (k := k) (I.comap (Ideal.Quotient.mk J)) := by
  ext D
  constructor
  · rintro ⟨D', hD', rfl⟩ x hx
    exact hD' _ hx
  · intro hD
    have hJ : D ∈ pointDerivationKill (k := k) J := fun x hx => hD x (by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact I.zero_mem)
    refine ⟨(pointDerivationQuotEquiv (k := k) J).symm ⟨D, hJ⟩, fun x' hx' => ?_,
      subgroupLieMap_symm J D hJ⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x'
    change subgroupLieMap k J ((pointDerivationQuotEquiv (k := k) J).symm ⟨D, hJ⟩) x = 0
    rw [subgroupLieMap_symm]
    exact hD x hx'

/-- The image of `subgroupLieMap` is `Lie K`. -/
theorem range_subgroupLieMap :
    LinearMap.range (subgroupLieMap k J) = pointDerivationKill (k := k) J := by
  ext D
  constructor
  · rintro ⟨D', rfl⟩
    exact ((pointDerivationQuotEquiv (k := k) J) D').2
  · intro hD
    exact ⟨_, subgroupLieMap_symm J D hD⟩

/-- `finrank` is preserved by `subgroupLieMap`. -/
lemma finrank_map_subgroupLieMap (V : Submodule k (PointDerivation k (A ⧸ J))) :
    Module.finrank k (V.map (subgroupLieMap k J)) = Module.finrank k V :=
  (Submodule.equivMapOfInjective _ (subgroupLieMap_injective J) V).finrank_eq.symm

/-- **`Lie U_K(λ) = Lie K ∩ Lie U_G(λ)`** inside `Lie G`, for a cocharacter `λ` of `G` factoring
through `K = Spec (A ⧸ J)`. -/
theorem map_subgroupLieMap_dynamicUnipotentIdeal
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough J c) :
    (pointDerivationKill (k := k)
        (dynamicUnipotentIdeal k (A ⧸ J) (cocharRestrict J c hc))).map (subgroupLieMap k J) =
      pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) ⊓
        pointDerivationKill (k := k) J := by
  rw [map_subgroupLieMap_pointDerivationKill, ← map_mk_dynamicUnipotentIdeal J c hc,
    Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
    pointDerivationKill_sup]

end Map

section Ad

variable [IsAlgClosed k] [Algebra.FiniteType k A] (J : Ideal A) [J.IsHopfIdeal k]
  [_root_.IsReduced (A ⧸ J)]

/-- `A → A ⧸ J` intertwines conjugation by `g ∈ K(k)` with conjugation by its image in `G(k)`. -/
lemma mk_conjAlgEquiv_pointsPullHom (g : WithConv ((A ⧸ J) →ₐ[k] k)) (a : A) :
    Ideal.Quotient.mk J
        (conjAlgEquiv (pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J) k g) a) =
      conjAlgEquiv g (Ideal.Quotient.mk J a) := by
  have _ : Algebra.FiniteType k (A ⧸ J) := finiteType_quotient J
  apply sub_eq_zero.mp
  refine (isNilpotent_of_forall_algHom_eq_zero (k := k) fun ψ => ?_).eq_zero
  let π := pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J) k
  let x : WithConv ((A ⧸ J) →ₐ[k] k) := WithConv.toConv ψ
  have h1 := AlgHom.congr_fun (comp_conjAlgEquiv (π x) (π g)) a
  have h2 := AlgHom.congr_fun (comp_conjAlgEquiv x g) (Ideal.Quotient.mk J a)
  change (π x).ofConv (conjAlgEquiv (π g) a) = (π g * π x * (π g)⁻¹).ofConv a at h1
  change ψ (conjAlgEquiv g (Ideal.Quotient.mk J a)) =
    (g * x * g⁻¹).ofConv (Ideal.Quotient.mk J a) at h2
  rw [map_sub]
  change (π x).ofConv (conjAlgEquiv (π g) a) - ψ (conjAlgEquiv g (Ideal.Quotient.mk J a)) = 0
  rw [h1, h2, ← map_inv, ← map_mul, ← map_mul]
  exact sub_self _

/-- **`Ad` commutes with `Lie K → Lie G`**: `Ad(g) ∘ ι = ι ∘ Ad(g)` for `g ∈ K(k)`. -/
theorem subgroupLieMap_Ad (g : WithConv ((A ⧸ J) →ₐ[k] k)) (D : PointDerivation k (A ⧸ J)) :
    subgroupLieMap k J (Ad g D) =
      Ad (pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J) k g) (subgroupLieMap k J D) := by
  ext a
  rw [subgroupLieMap_apply, Ad_apply, Ad_apply, subgroupLieMap_apply,
    mk_conjAlgEquiv_pointsPullHom]

end Ad

section Roots

variable [IsAlgClosed k] [Algebra.FiniteType k A] (J : Ideal A) [J.IsHopfIdeal k]

/-- **Root decomposition of `Lie U_K(λ)` inside `Lie G`.** For a torus `T_K = Spec ((A ⧸ J) ⧸ I)`
of `K = Spec (A ⧸ J)` and a cocharacter `λ` of `K` through `T_K`, the image of `Lie U_K(λ)` in
`Lie G` is the sum of the images of the weight spaces of `T_K` on `Lie K` with `⟨β, λ⟩ > 0`. -/
theorem map_subgroupLieMap_dynamicUnipotentIdeal_eq_iSup (I : Ideal (A ⧸ J)) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧((A ⧸ J) ⧸ I)).asOver (Spec ↧k)))
    (c : Cocharacter k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c) :
    (pointDerivationKill (k := k) (dynamicUnipotentIdeal k (A ⧸ J) c)).map (subgroupLieMap k J) =
      ⨆ β, ⨆ (_ : 0 < cocharLatticeOf I c hc β),
        (pdWeightSpace I hT β).map (subgroupLieMap k J) := by
  have _ : Algebra.FiniteType k (A ⧸ J) := finiteType_quotient J
  rw [pointDerivationKill_dynamicUnipotentIdeal_eq_iSup I hT c hc, Submodule.map_iSup]
  simp_rw [Submodule.map_iSup]

/-- **The root spaces of a connected reductive `K` are one-dimensional**, also inside `Lie G`. -/
theorem finrank_map_subgroupLieMap_pdWeightSpace [IsDomain (A ⧸ J)] (I : Ideal (A ⧸ J))
    [I.IsHopfIdeal k] (hred : IsReductive k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k (A ⧸ J) I) {β : CharLattice k I} (hβ : β ∈ rootSet I hT.isTorus) :
    Module.finrank k ((pdWeightSpace I hT.isTorus β).map (subgroupLieMap k J)) = 1 := by
  have _ : Algebra.FiniteType k (A ⧸ J) := finiteType_quotient J
  rw [finrank_map_subgroupLieMap, ← pointDerivationKill_rootSubgroupIdeal I hred hT hβ,
    finrank_pointDerivationKill_rootSubgroupIdeal I hred hT hβ]

end Roots

variable (k A) in
/-- The roots of a closed subgroup `H = Spec (A ⧸ I_H)` containing the maximal torus `T = Spec (A ⧸ I)`
of `G = Spec A`: the nonzero characters `α ∈ X(T)` such that the `α`-weight space of `Lie G`
meets `Lie H` nontrivially. -/
def subgroupRootSet [IsAlgClosed k] (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) (I_H : Ideal A) :
    Set (CharLattice k I) :=
  {α | α ≠ 0 ∧ pdWeightSpace I hT α ⊓ pointDerivationKill (k := k) I_H ≠ ⊥}

end GroupScheme

end AlgebraicGeometry
