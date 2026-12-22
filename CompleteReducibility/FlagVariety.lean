import AlgGroups.Structure.FlagVariety.Exists
import CompleteReducibility.FlagVarietySmooth

/-!
# Fixed points of completely reducible subgroups on flag varieties

Let `G = Spec A` be a reduced algebraic group over an algebraically closed field `k`, let `P_λ` be
the subgroup attached to a cocharacter `λ` (for `G` reductive, a parabolic subgroup; "parabolic
subgroup" always means some `P_λ`), and let `π : G ⟶ X` be a quotient of `G` by `P_λ`
(`IsQuotient`; it exists by `exists_isQuotient_dynamicParabolicScheme`, and it is unique up to a
unique isomorphism).  For `J ≤ G(k)` let `(G/P_λ)^J` be the fixed-point scheme `hq.fixed J`.

* `IsQuotient.exists_chart_basePoint`: if `J ≤ L_λ`, then `u ↦ uP_λ` is an open immersion
  `C_{U_{-λ}}(J) ⟶ (G/P_λ)^J`.
* `IsQuotient.exists_chart`: if `G` is reductive and `J` is `G`-completely reducible, then every
  closed point of `(G/P_λ)^J` has such a chart.
* `IsQuotient.smooth_fixed_iff`: smoothness of one `(G/P_λ)^J`.
* `forall_smooth_fixed_iff`: for `J` `G`-completely reducible, all the schemes `(G/P)^J` are smooth
  iff `dim C_Q(J) = dim Lie(Q)^J` for the unipotent radical `Q` of every parabolic subgroup with a
  Levi subgroup containing `J`.
-/

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory WithConv
open scoped CategoryTheory.MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
variable [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]

/-- **Chart at the base point**: for `J ≤ L_λ`, `u ↦ uP_λ` is an open immersion
`C_{U_{-λ}}(J) ⟶ (G/P_λ)^J`. -/
theorem IsQuotient.exists_chart_basePoint {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    {X : Over (Spec ↧k)} {π : (Spec ↧A).asOver (Spec ↧k) ⟶ X}
    (hq : IsQuotient (dynamicParabolicScheme k A c) π)
    {J : Subgroup (WithConv (A →ₐ[k] k))} (hJ : J ≤ leviSubgroup k k c) :
    ∃ i : (unipotentFixedScheme c.neg J).carrier ⟶ hq.fixed J, IsOpenImmersion i.left ∧
      i ≫ hq.action.fixedByIncl _ = (unipotentFixedScheme c.neg J).incl ≫ π :=
  hq.exists_chart_basePoint_of_isOpenImmersion hq.isOpenImmersion_cell hJ

/-- **Every closed point has a chart**: for `G` reductive, `J` `G`-completely reducible and
`x ∈ (G/P_λ)^J(k)` there are `g ∈ G(k)` with `x = gP_λ` and a cocharacter `ν` with
`P_ν = gP_λg⁻¹`, `J ≤ L_ν`, such that `u ↦ u • x` is an open immersion
`C_{U_{-ν}}(J) ⟶ (G/P_λ)^J`. -/
theorem IsQuotient.exists_chart (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    {X : Over (Spec ↧k)} {π : (Spec ↧A).asOver (Spec ↧k) ⟶ X}
    (hq : IsQuotient (dynamicParabolicScheme k A c) π)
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
        (unipotentFixedScheme ν.neg J).incl ≫ hq.action.orbitMap (ratPt g ≫ π) :=
  hq.exists_chart_of_cell hred (fun ν => isOpenImmersion_cellMul ν) hJ x

/-- **Smoothness of one fixed-point scheme**: for `G` reductive and `J` `G`-completely reducible,
`(G/P_λ)^J` is smooth iff `dim C_Q(J) = dim Lie(Q)^J` for the unipotent radicals `Q` of the
opposites of the conjugates of `P_λ`, with respect to Levi subgroups containing `J`. -/
theorem IsQuotient.smooth_fixed_iff (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    {X : Over (Spec ↧k)} {π : (Spec ↧A).asOver (Spec ↧k) ⟶ X}
    (hq : IsQuotient (dynamicParabolicScheme k A c) π)
    {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : IsGCompletelyReducible k A
      (J.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    Smooth (hq.fixed J).hom ↔
      ∀ (g : WithConv (A →ₐ[k] k)) (ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))),
        dynamicParabolicIdeal k A ν = dynamicParabolicIdeal k A (cocharConj g c) →
        J ≤ leviSubgroup k k ν →
        algDim (A ⧸ (dynamicUnipotentIdeal k A ν.neg ⊔ centralizerPtsIdeal J)) =
          Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k)
            (dynamicUnipotentIdeal k A ν.neg) : Submodule k (PointDerivation k A)) :=
  hq.smooth_fixed_iff_of_cell hred (fun ν => isOpenImmersion_cellMul ν) hJ

/-- **Smoothness of all fixed-point schemes on flag varieties**: for `G` reductive and
`J` `G`-completely reducible, all the schemes `(G/P)^J` are smooth iff `dim C_Q(J) = dim Lie(Q)^J`
for every parabolic subgroup with a Levi subgroup containing `J` and unipotent radical `Q`.
Here `P` runs over the subgroups `P_λ`, and `G/P` over all quotients in the sense of
`IsQuotient`. -/
theorem forall_smooth_fixed_iff (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : IsGCompletelyReducible k A
      (J.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    (∀ (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (X : Over (Spec ↧k))
        (π : (Spec ↧A).asOver (Spec ↧k) ⟶ X)
        (hq : IsQuotient (dynamicParabolicScheme k A c) π), Smooth (hq.fixed J).hom) ↔
      ∀ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)), J ≤ leviSubgroup k k c →
        algDim (A ⧸ (dynamicUnipotentIdeal k A c ⊔ centralizerPtsIdeal J)) =
          Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k)
            (dynamicUnipotentIdeal k A c) : Submodule k (PointDerivation k A)) := by
  constructor
  · intro h c hc
    obtain ⟨X, π, hq⟩ := exists_isQuotient_dynamicParabolicScheme (k := k) (A := A) c.neg
    have hc' : J ≤ leviSubgroup k k c.neg := (leviSubgroup_neg c k).symm ▸ hc
    have := hq.smooth_unipotentFixed_of_smooth_fixed (fun ν => isOpenImmersion_cellMul ν) hc' (h _ X π hq)
    rwa [Cocharacter.neg_neg_eq] at this
  · intro h c X π hq
    refine (hq.smooth_fixed_iff hred hJ).mpr fun g ν _ hν => h ν.neg ?_
    rw [leviSubgroup_neg]
    exact hν

end GroupScheme

end AlgebraicGeometry
