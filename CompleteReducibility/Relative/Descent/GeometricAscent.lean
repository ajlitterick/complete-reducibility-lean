import CompleteReducibility.Relative.Descent.InvariantParabolic
import CompleteReducibility.Relative.Descent.Obstruction

/-! # Geometric obstructions over separable algebraic extensions -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u

namespace AlgebraicGeometry.GroupScheme

variable {F E k A : Type u} [Field F] [Field E] [Field k]
  [Algebra F k] [CommRing A] [HopfAlgebra F A]
  [IsAlgClosed k] [Algebra.FiniteType F A]
  {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A))}
  {H : Subgroup (Points (Spec[k] (k ⊗[F] A)) (baseSpec k))}
local notation:max "Gr" => (k ⊗[F] A)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I

private theorem exists_connected_actor (hK : K.IsReductive k)
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) :
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra k B) (_ : IsDomain B)
      (_ : Algebra.FiniteType k B) (f : Gr →ₐc[k] B), ConnectedActor K f ∧
      ∀ (γ : k ≃ₐ[F] k) (u : Pt B), twist γ (pull f u) ∈ (pull f).range := by
  obtain ⟨I,_,h₁,h₂⟩ := K.exists_ofHopfIdeal_equiv
  have hi := isReductive_quotient_of_le_of_le K hK I h₁ h₂
  have := isReduced_of_isReductive hi
  let J := (identityComponentIdeal k (Gr ⧸ I)).comap (Ideal.Quotient.mk I)
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) I (identityComponentIdeal k (Gr ⧸ I))
  have : IsDomain (Gr ⧸ J) := isDomain_of_bialgEquiv e
  have ha := connectedActor_component (k := k) I
  have he (X : Over (Spec ↧k)) : K.pointsSubgroup X =
      (ClosedSubgroupScheme.ofHopfIdeal k Gr I).pointsSubgroup X :=
    le_antisymm (ClosedSubgroupScheme.pointsSubgroup_mono h₁ X)
      (ClosedSubgroupScheme.pointsSubgroup_mono h₂ X)
  refine ⟨Gr ⧸ J,inferInstance,inferInstance,inferInstance,inferInstance,mkH J,?_,?_⟩
  · refine ⟨ha.surj,fun x => ?_,fun c hc => ?_,fun c hc x hu hx => ?_⟩
    · rw [he]
      exact ha.point x
    · rw [he] at hc
      exact ha.full _ hc
    · rw [he] at hc hx
      exact ha.adjust _ hc _ hu hx
  · intro γ u
    rw [inc_range]
    rw [he] at hf
    exact twist_component I hf γ _ ((inc_range J).le ⟨u,rfl⟩)

variable [Algebra F E] [Algebra E k] [IsScalarTower F E k] [Algebra.IsAlgebraic F k]

/-- With H defined over F, a proper geometric obstruction over a
separable field already obstructs relative complete reducibility over F. -/
theorem ascent_geometric [Algebra.IsSeparable F E] (hG : IsReductive k (Spec[k] Gr))
    (hK : K.IsReductive k) (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (hh : IsDefinedOver F H) (h : IsRelativelyGCompletelyReducibleOver F K H) :
    GeometricWitnessTest E K H := by
  intro c hr hc hp
  by_contra hn
  have : Normal F k := { splits' := fun _ => IsAlgClosed.splits _ }
  obtain ⟨L,_,_,hL⟩ := hr.separable.finite_field
  obtain ⟨B,_,_,_,_,f,ha,hs⟩ := exists_connected_actor hK hf
  obtain ⟨a,ha',hi⟩ := ha.invariant hG hK hf hs hh (c := c) (E := L) ⟨hL,hc⟩ ⟨hp,hn⟩
  exact obstruction_of_twist_invariant hG a.2.1.separable a.2.2 ha' hi h

end AlgebraicGeometry.GroupScheme
