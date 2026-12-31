import ReductiveReps.Isomorphism.SimplyConnectedCover
import CompleteReducibility.Semisimplicity.ComponentCriterion
import CompleteReducibility.Semisimplicity.Steinberg
import CompleteReducibility.SerreRankBound.Classical.Isogeny

/-! # Passing to a simply connected cover of a semisimple group -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.BHMR

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {p : ℕ} [Fact p.Prime] [CharP k p]
  {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W] [Nontrivial W]
local notation:max "Pt" D:max => WithConv (D →ₐ[k] k)
local notation:max "ev" D:max => Spec.mapMulEquiv (R := k) (S := D) (T := k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

theorem simple_semisimple
    (hss : IsSemisimpleGroup I hr hT) (ρ : Representation k (Pt A) W)
    (hρ : IsRational ρ) (hs : NoSub ρ) (hd : Module.finrank k W ≤ p)
    (Y : Subgroup (Pt A)) (hc : IsGCompletelyReducible k A (Y.map (ev A).toMonoidHom)) :
    (ρ.restrict Y).IsSemisimpleRepresentation := by
  obtain ⟨B,_,_,_,_,hr',J,_,_,hT',f,hle,hf⟩ :=
    centralIsogenyFromSimplyConnected k A hr I hT hss
  have hsur := kPointsPullHom_surjective_of_injective f hf.2.1
  let Y' := Y.comap (pull f)
  have hc' : IsGCompletelyReducible k B (Y'.map (ev B).toMonoidHom) := by
    rw [← isGCompletelyReducible_map_iff_of_finite_ker hr' f hf.2.1 hf.finite_ker hr]
    unfold Y'
    rwa [Subgroup.map_comap_eq_self_of_surjective hsur]
  have hρ' := hρ.comp_pull f
  have hs' : NoSub (ρ.comp (pull f)) := by
    intro U hU
    apply hs U
    intro x
    obtain ⟨y,rfl⟩ := hsur x
    exact hU y
  have := finite_rootSet_subtype J hT'
  have := moduleFinite_charLattice J hT'.isTorus
  have := isReduced_reductiveRootDatum J hr' hT'
  obtain ⟨b⟩ := nonempty_base_of_rootDatum (reductiveRootDatum J hr' hT')
  have hb : HasFundamental b := HasFundamental.of_isSimplyConnected hf.2.2.1
  obtain ⟨_,hl⟩ := exists_isHighest b hρ' hs'
  have hh := simple hb Y' hc' _ hρ' hs' hl hd
  refine hh.of_same_operators (fun x => ⟨⟨_,x.2⟩,rfl⟩) ?_
  intro g
  obtain ⟨x,hx⟩ := hsur g.val
  exact ⟨⟨x,show pull f x ∈ Y from hx.symm ▸ g.prop⟩,congrArg ρ hx⟩

end AlgebraicGeometry.GroupScheme.BHMR
