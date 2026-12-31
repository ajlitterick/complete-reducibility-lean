import AlgGroups.Structure.Morphisms.Quotient.InvariantDescent
import AlgGroups.Structure.Radical.UnipotentRadicalParabolic

/-! # The image of a ground representation after scalar extension -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.GroundQuotient

variable {F k D E : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing D] [HopfAlgebra F D] [CommRing E] [HopfAlgebra F E]
local notation:max "Geo" R:max => (k ⊗[F] R)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

/-- An equation on ground comorphisms implies triviality on the
geometric points of the subgroup. -/
theorem kills_subgroup (q : D →ₐc[F] E) {B : Type u} [CommRing B] [HopfAlgebra F B]
    (p : B →ₐc[F] D) (hc : ∀ b, q (p b) = algebraMap F E (Coalgebra.counit (R := F) (p b))) :
    (pull (extendMap k q)).range ≤ (pull (extendMap k p)).ker := by
  rintro _ ⟨y,rfl⟩
  apply MonoidHom.mem_ker.mpr
  apply (extPts F k B k).injective
  rw [ground_pull,ground_pull,map_one]
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro b
  change (extPts F k E k y).ofConv (q (p b)) = algebraMap F k (Coalgebra.counit (R := F) b)
  rw [hc,AlgHom.commutes]
  exact congrArg (algebraMap F k) (LinearMap.congr_fun p.counit_comp b)

variable [IsAlgClosed k] [Algebra.FiniteType F D] [_root_.IsReduced (k ⊗[F] D)]
  {A : Type u} [CommRing A] [HopfAlgebra F A] [Algebra.FiniteType F A]

/-- Factor through the image over F. Scalar extension preserves the
injection into the coordinate algebra of the source. -/
theorem ground_image (f : A →ₐc[F] D) :
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra F B) (_ : Algebra.FiniteType F B)
      (_ : _root_.IsReduced (Geo B)) (p : B →ₐc[F] D),
      Function.Surjective (pull (extendMap k p)) ∧ p.toAlgHom.range ≤ f.toAlgHom.range ∧
      (extendMap k f).toAlgHom.range ≤ (extendMap k p).toAlgHom.range := by
  let I := RingHom.ker f.toAlgHom.toRingHom
  have : I.IsHopfIdeal F := isHopfIdeal_ker_bialgHom f
  let p := quotLiftBialgHom I f fun _ h => h
  have hi : Function.Injective p := by
    apply (injective_iff_map_eq_zero p).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hj : Function.Injective (extendMap k p) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := k) p.toAlgHom.toLinearMap hi
  have : _root_.IsReduced (Geo (A ⧸ I)) := isReduced_of_injective (extendMap k p) hj
  refine ⟨A ⧸ I,inferInstance,inferInstance,inferInstance,this,p,?_,?_,?_⟩
  · intro x
    apply exists_kPointsPullHom_eq_of_killsIdeal_ker
    intro a ha
    have h0 : a = 0 := (map_eq_zero_iff _ hj).mp ha
    rw [h0,map_zero]
  · rintro _ ⟨x,rfl⟩
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨a,rfl⟩
  · rintro _ ⟨x,rfl⟩
    refine ⟨scalarQuotient F k I x,?_⟩
    change extendMap k p (scalarQuotient F k I x) = extendMap k f x
    induction x using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
    | tmul t a => rw [scalarQuotient_tmul,extendMap_tmul,extendMap_tmul]; rfl

end AlgebraicGeometry.GroupScheme.GroundQuotient
