import ReductiveReps.LowHeight.LinkageCriterion

/-!
# Semisimplicity and linked pairs in a Levi subgroup

A semisimple highest weight module projects onto every one of its
simple sections. Each such section has the same highest weight.
-/

open CategoryTheory AlgebraicGeometry ReflectionParabolic
universe u v

namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}

theorem noLinks_of_semisimple {p : ℕ}
    (h : ∀ (n : ℕ) (σ : Representation k (WithConv (A →ₐ[k] k)) (Fin n → k)),
      IsRational σ → BelowSerreBound I hr hT b σ p → σ.IsSemisimpleRepresentation) :
    NoLinks b p := by
  rintro μ ν ⟨n,σ,v,hσ,hv,Y,Z,_,hμ⟩ hν
  obtain ⟨U,hU⟩ := (h n σ hσ (highest_bound (hv.isHighest hσ) hν)).exists_isCompl Z
  have hu : IsCompl Z.toSubmodule U.toSubmodule := by
    rw [isCompl_iff,disjoint_iff,codisjoint_iff] at hU ⊢
    exact ⟨congrArg Subrepresentation.toSubmodule hU.1,
      congrArg Subrepresentation.toSubmodule hU.2⟩
  let α := Z.toSubmodule.projectionOnto U.toSubmodule hu
  have ha : ∀ g x, α (σ g x) = subRepOf Z g (α x) := by
    intro g x
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ Z.toSubmodule ⊔ U.toSubmodule by rw [hu.sup_eq_top]; trivial)
    rw [map_add,map_add,map_add]
    simp only [α,Submodule.projectionOnto_apply_of_mem_left hu hy,
      Submodule.projectionOnto_apply_of_mem_left hu (Z.apply_mem_toSubmodule g hy),
      Submodule.projectionOnto_apply_of_mem_right hu hz,
      Submodule.projectionOnto_apply_of_mem_right hu (U.apply_mem_toSubmodule g hz),add_zero]
    rfl
  let π : (Fin n → k) →ₗ[k] Subquot Y Z :=
    (Y.toSubmodule.comap Z.toSubmodule.subtype).mkQ.comp α
  have hs : Function.Surjective π := (Submodule.mkQ_surjective _).comp
    (Submodule.projectionOnto_surjective hu)
  have he : ∀ g x, π (σ g x) = subquotRep Y Z g (π x) := fun g x => by
    simp only [π,LinearMap.comp_apply,ha]
    rfl
  have hn : π v ≠ 0 := by
    intro hz
    have hk := hv.gen (LinearMap.ker π) (fun g x hx => by
      rw [LinearMap.mem_ker,he,LinearMap.mem_ker.mp hx,map_zero]) hz
    obtain ⟨w,_,hw⟩ := (wt I _ μ).ne_bot_iff.mp hμ.ne_bot
    obtain ⟨z,rfl⟩ := hs w
    exact hw (LinearMap.mem_ker.mp (by rw [hk]; trivial))
  exact hμ.unique ((hv.of_surjective π hs he hn).isHighest (isRational_subquot hσ Y Z))

end AlgebraicGeometry.GroupScheme.LowHeight
