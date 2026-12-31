import AlgGroups.Structure.Radical.DerivedSemisimple
import AlgGroups.Structure.Radical.ReductiveDecomposition
import ReductiveReps.SmallDimension.Projective
import CompleteReducibility.Semisimplicity.Cover

/-! # From a connected reductive group to its derived subgroup

Given Y in G, use the preimage of YZ(G)/Z(G) in G' = [G,G].
It is G'-completely reducible since both maps to G/Z(G) have central
kernel. On every simple G-module its operators agree up to scalars with
those of Y. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.BHMR

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A]
local notation:max "Pt" D:max => WithConv (D →ₐ[k] k)
local notation:max "ev" D:max => Spec.mapMulEquiv (R := k) (S := D) (T := k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation "I" => derivedIdeal k A
local notation "D" => A ⧸ I
local notation "j" => Bialgebra.Quotient.mkBialgHom (R := k) I

section Quotient

variable {Q : Type u} [CommRing Q] [HopfAlgebra k Q] [Algebra.FiniteType k Q]
  [IsDomain Q] (hr : IsReductive k (Spec[k] A)) (q : Q →ₐc[k] A) (hq : IsCentreQuotient q)

include hr hq

omit [Algebra.FiniteType k Q] [IsDomain Q] in
theorem derived_surjective : Function.Surjective ((pull q).comp (pull j)) := by
  intro y
  obtain ⟨x,rfl⟩ := hq.surjective_kPoints y
  obtain ⟨z,hz,d,hd,rfl⟩ := exists_radical_mul_derived hr x
  obtain ⟨g,rfl⟩ := exists_kPointsPullHom_mk_eq I ((killsIdeal_derivedIdeal_iff _).mpr hd)
  have he := (hq.kPointsPullHom_eq_one_iff z).mpr
    (mem_center_iff.mpr fun x => radicalPoints_central hr x hz)
  exact ⟨g,by rw [map_mul,he,one_mul]; rfl⟩

private theorem cr_mod_centre {B : Type u} [CommRing B] [HopfAlgebra k B]
    [Algebra.FiniteType k B] [IsDomain B] (hB : IsReductive k (Spec[k] B))
    (i : A →ₐc[k] B) (hi : Function.Injective (pull i))
    (hs : Function.Surjective ((pull q).comp (pull i))) (Y : Subgroup (Pt A))
    (hc : IsGCompletelyReducible k A (Y.map (ev A).toMonoidHom)) :
    IsGCompletelyReducible k B (((Y.map (pull q)).comap ((pull q).comp (pull i))).map
      (ev B).toMonoidHom) := by
  have hq' := hq.isReductive hr
  have hy := (isGCompletelyReducible_map_iff_of_central_ker hr q hq.injective
    (fun x => (hq.kPointsPullHom_eq_one_iff x).mp) hq' Y).mpr hc
  let f := i.comp q
  rw [← kPointsPullHom_comp] at hs ⊢
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    apply eq_zero_of_forall_ofConv (k := k)
    intro x
    obtain ⟨g,rfl⟩ := hs x
    change g.ofConv (f a) = 0
    rw [ha,map_zero]
  have hk : ∀ g, pull f g = 1 → g ∈ center (Pt B) := by
    intro g hg
    unfold f at hg
    rw [kPointsPullHom_comp,MonoidHom.comp_apply] at hg
    have hz := (hq.kPointsPullHom_eq_one_iff (pull i g)).mp hg
    exact mem_center_iff.mpr fun x => hi (by rw [map_mul,map_mul,mem_center_iff.mp hz])
  exact (isGCompletelyReducible_comap_iff_of_central_ker hB f hf hk hq' _).mp hy

end Quotient

variable {p : ℕ} [Fact p.Prime] [CharP k p]
  {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W] [Nontrivial W]

theorem simple_reductive (hr : IsReductive k (Spec[k] A))
    (ρ : Representation k (Pt A) W) (hρ : IsRational ρ) (hs : NoSub ρ)
    (hd : Module.finrank k W ≤ p) (Y : Subgroup (Pt A))
    (hc : IsGCompletelyReducible k A (Y.map (ev A).toMonoidHom)) :
    (ρ.restrict Y).IsSemisimpleRepresentation := by
  obtain ⟨Q,_,_,_,_,q,hq⟩ := exists_isCentreQuotient (k := k) A
  have hk := fun x => (hq.kPointsPullHom_eq_one_iff x).mp
  have hf := derived_surjective hr q hq
  obtain ⟨T,hT⟩ := exists_isMaxTorusIdeal (k := k) A
  have := hT.isHopfIdeal
  have := hT.isDomain
  obtain ⟨T',hT',hle⟩ := exists_maxTorus_derived_le T hT
  have := hT'.isHopfIdeal
  have := hT'.isDomain
  have hss := isSemisimpleGroup_derived T hr hT T' (isReductive_derivedSubgroup hr) hT' hle
  exact semisimple_mod_centre (pull q) hk (pull j) hf hs Y
    (simple_semisimple hss _ (hρ.comp_pull j) (noSub_pull (pull q) hk (pull j) hf hs)
      hd _ (cr_mod_centre (B := D) hr q hq (isReductive_derivedSubgroup hr) j
        (kPointsPullHom_mk_injective I) hf Y hc))

end AlgebraicGeometry.GroupScheme.BHMR
