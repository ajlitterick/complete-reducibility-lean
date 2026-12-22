import AlgGroups.Structure.FlagVariety.BasePoint
import CompleteReducibility.FlagVarietyPoints

/-!
# Charts of `(G/P_λ)^J` at its rational points

Let `G = Spec A` be an affine group scheme over a field `k`, let `λ` be a cocharacter of `G` and
let `π : G ⟶ G/P_λ` be the quotient by the dynamic parabolic subgroup scheme `P_λ`. Let `J` be a
subgroup of `G(k)` and let `(G/P_λ)^J` be the closed subscheme of `G/P_λ` of points fixed by `J`.

* `IsQuotient.exists_chart_of_le_leviSubgroup`: let `g ∈ G(k)` and let `ν` be a cocharacter with
  `P_ν = gP_λg⁻¹` and `J ≤ L_ν(k)`. Then `u ↦ u • gP_λ` is an open immersion
  `C_{U_{-ν}}(J) ⟶ (G/P_λ)^J`. Indeed `y ↦ ygP_λ` exhibits `G/P_λ` as the quotient `G/P_ν`, with
  the same action of `G`, and the statement becomes that of the chart at the base point of `G/P_ν`.
* `IsQuotient.exists_chart_of_cell`: if `k` is algebraically closed, `G` is reductive and `J` is
  `G`-completely reducible, then every `k`-point `x` of `(G/P_λ)^J` is of the form `gP_λ` with `g`
  and `ν` as above. So there is a chart `C_{U_{-ν}}(J) ⟶ (G/P_λ)^J`, `u ↦ u • x`, sending `1`
  to `x`.

Both results take as a hypothesis that the multiplication `U_{-ν} × P_ν ⟶ G` is an open immersion
for every cocharacter `ν` (the open cell). Here "parabolic subgroup" means a subgroup of the form
`P_λ`, for a cocharacter `λ` of `G`.
-/

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory WithConv
open scoped CategoryTheory.MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-- The orbit map of the point `gH` of `G/H` is `y ↦ ygH`, the quotient morphism with translated
base point. -/
private lemma IsQuotient.orbitMap_comp_eq {S : Scheme.{u}} {G X : Over S} [GrpObj G]
    {H : ClosedSubgroupScheme G} {π : G ⟶ X} (hq : IsQuotient H π) (g : kPoints G) :
    hq.action.orbitMap (g ≫ π) = lift (𝟙 G) (toUnit G ≫ g) ≫ μ[G] ≫ π := by
  have h := hq.smulPoints_comp (𝟙 G : Points G G) (toUnit G ≫ g)
  rw [Hom.mul_def, Category.assoc, Category.assoc] at h
  exact h

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
  {X : Over (Spec ↧k)} {π : (Spec ↧A).asOver (Spec ↧k) ⟶ X}

/-- **Chart at `gP_λ`**: let `g ∈ G(k)`, let `ν` be a cocharacter with `P_ν = gP_λg⁻¹`, and let
`J ≤ L_ν(k)` be any subgroup. If `U_{-ν} × P_ν ⟶ G` is an open immersion for all `ν`, then
`u ↦ u • gP_λ` is an open immersion `C_{U_{-ν}}(J) ⟶ (G/P_λ)^J`. -/
theorem IsQuotient.exists_chart_of_le_leviSubgroup
    (hq : IsQuotient (dynamicParabolicScheme k A c) π)
    (hopen : ∀ ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
      IsOpenImmersion (((dynamicUnipotentScheme k A ν.neg).incl ⊗ₘ
        (dynamicParabolicScheme k A ν).incl) ≫ μ[(Spec ↧A).asOver (Spec ↧k)]).left)
    {g : WithConv (A →ₐ[k] k)} {ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (hν : dynamicParabolicIdeal k A ν = dynamicParabolicIdeal k A (cocharConj g c))
    {J : Subgroup (WithConv (A →ₐ[k] k))} (hJ : J ≤ leviSubgroup k k ν) :
    ∃ i : (unipotentFixedScheme ν.neg J).carrier ⟶ hq.fixed J, IsOpenImmersion i.left ∧
      i ≫ hq.action.fixedByIncl _ =
        (unipotentFixedScheme ν.neg J).incl ≫ hq.action.orbitMap (ratPt g ≫ π) := by
  have hq' := hq.translate (ratPt g) (dynamicParabolicScheme k A ν)
    (mem_dynamicParabolicScheme_pointsSubgroup_iff_conj hν)
  have key := hq'.exists_chart_basePoint_of_isOpenImmersion
    (hq'.isOpenImmersion_comp _ (hopen ν)) hJ
  rw [IsQuotient.orbitMap_comp_eq]
  unfold IsQuotient.fixed at key ⊢
  rwa [hq.action_translate (ratPt g) _ hq'] at key

/-- **Every rational point of `(G/P_λ)^J` has a chart.** Let `G` be reductive over an algebraically
closed field, let `J ≤ G(k)` be `G`-completely reducible and let `x ∈ (G/P_λ)^J(k)`. If
`U_{-ν} × P_ν ⟶ G` is an open immersion for all `ν`, then there are `g ∈ G(k)` with `x = gP_λ` and a
cocharacter `ν` with `P_ν = gP_λg⁻¹` and `J ≤ L_ν(k)`, such that `u ↦ u • x` is an open immersion
`C_{U_{-ν}}(J) ⟶ (G/P_λ)^J`; it sends `1` to `x`. -/
theorem IsQuotient.exists_chart_of_cell [IsAlgClosed k] [Algebra.FiniteType k A]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hq : IsQuotient (dynamicParabolicScheme k A c) π)
    (hopen : ∀ ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
      IsOpenImmersion (((dynamicUnipotentScheme k A ν.neg).incl ⊗ₘ
        (dynamicParabolicScheme k A ν).incl) ≫ μ[(Spec ↧A).asOver (Spec ↧k)]).left)
    {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : IsGCompletelyReducible k A
      (J.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    (x : 𝟙_ (Over (Spec ↧k)) ⟶ hq.fixed J) :
    ∃ (g : WithConv (A →ₐ[k] k)) (ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
      (i : (unipotentFixedScheme ν.neg J).carrier ⟶ hq.fixed J),
      x ≫ hq.action.fixedByIncl _ = ratPt g ≫ π ∧
      dynamicParabolicIdeal k A ν = dynamicParabolicIdeal k A (cocharConj g c) ∧
      J ≤ leviSubgroup k k ν ∧ IsOpenImmersion i.left ∧ η ≫ i = x ∧
      i ≫ hq.action.fixedByIncl _ =
        (unipotentFixedScheme ν.neg J).incl ≫ hq.action.orbitMap (ratPt g ≫ π) := by
  have h1T : ∀ y : kPoints ((Spec ↧A).asOver (Spec ↧k)),
      toUnit (𝟙_ (Over (Spec ↧k))) ≫ y = y := fun y => by
    rw [toUnit_unique (toUnit (𝟙_ (Over (Spec ↧k)))) (𝟙 _), Category.id_comp]
  obtain ⟨y, hy⟩ := hq.exists_kPoints_comp_eq (x ≫ hq.action.fixedByIncl _)
  obtain ⟨g, rfl⟩ := ratPt_bijective.2 y
  have hg : ∀ j ∈ J, g⁻¹ * j * g ∈ parSubgroup k k c := fun j hj => by
    have h1 := (hq.exists_comp_fixedByIncl_iff J (ratPt g ≫ π)).1 ⟨x, hy.symm⟩ j⁻¹ (inv_mem hj)
    rw [h1T, hq.smulPoints_comp, hq.comp_eq_comp_iff, ← ratPt_mul, ← ratPt_inv, ← ratPt_mul,
      mul_inv_rev, inv_inv] at h1
    exact (killsIdeal_parabolic_iff (R := k) (A := A) (c := c) k _).1 ((ratPt_mem_iff _ _).1 h1)
  obtain ⟨ν, hν, hJν⟩ :=
    exists_cocharacter_le_leviSubgroup_of_conj_le_parSubgroup hred hJ c g hg
  obtain ⟨i, hi, hc⟩ := hq.exists_chart_of_le_leviSubgroup hopen hν hJν
  refine ⟨g, ν, i, hy.symm, hν, hJν, hi, ?_, hc⟩
  have h1 : (η : 𝟙_ (Over (Spec ↧k)) ⟶ (Spec ↧A).asOver (Spec ↧k)) =
    (1 : Points ((Spec ↧A).asOver (Spec ↧k)) (𝟙_ (Over (Spec ↧k)))) := (kPoints_one _).symm
  rw [← cancel_mono (hq.action.fixedByIncl _), Category.assoc, hc, ← Category.assoc,
    IsMonHom.one_hom, Action.comp_orbitMap, h1, Action.smulPoints_one, ← Category.assoc, h1T, hy]

end GroupScheme

end AlgebraicGeometry
