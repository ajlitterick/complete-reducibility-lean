/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted to relative conjugation from the public complete-reducibility-lean library.
-/
import AlgGroups.Structure.GIT.TupleOrbits.Definitions
import AlgGroups.Structure.GIT.ZariskiPoints
import AlgGroups.Structure.GIT.Tuples

/-! # Product coordinates and the Zariski topology for subgroup orbits -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H P : Subgroup (Points (Spec[k] A) (baseSpec k))}
  {c : Cocharacter k K.carrier} {I : Type*}
  {v w : I → Points (Spec[k] A) (baseSpec k)}
  {n : Type} [Fintype n] [DecidableEq n]

open scoped TupleConj

namespace RelativeOrbit

open DisconnectedKempf

/-- The product-coordinate algebra evaluated on tuples. -/
noncomputable def productCoordinates (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A]
    (n : Type) [Fintype n] [DecidableEq n] : TupleRing k A n →ₐ[k] tupleFun k A n :=
  tupleLift fun i =>
    { toFun := fun a => ⟨_,coord_mem_tupleFun i a⟩
      map_one' := Subtype.ext (funext fun _ => map_one _)
      map_mul' := fun a b => Subtype.ext (funext fun _ => map_mul _ a b)
      map_zero' := Subtype.ext (funext fun _ => map_zero _)
      map_add' := fun a b => Subtype.ext (funext fun _ => map_add _ a b)
      commutes' := fun r => Subtype.ext (funext fun _ => AlgHom.commutes _ r) }

lemma productCoordinates_eval (y : TupleRing k A n →ₐ[k] k) (r : TupleRing k A n) :
    (productCoordinates k A n r).val (tuplePointsEquiv y) = y r := by
  let ev := (Pi.evalAlgHom k (fun _ => k) (tuplePointsEquiv y)).comp (tupleFun k A n).val
  have he : ev.comp (productCoordinates k A n) = y := by
    apply tupleHom_ext
    intro i
    apply AlgHom.ext
    intro a
    change (productCoordinates k A n (tupleSingle i a)).val (tuplePointsEquiv y) = y _
    rw [productCoordinates,tupleLift_single]
    rfl
  exact AlgHom.congr_fun he r

lemma productCoordinates_surjective : Function.Surjective (productCoordinates k A n) := by
  rintro ⟨f,hf⟩
  suffices ∃ r, (productCoordinates k A n r).val = f by
    obtain ⟨r,hr⟩ := this
    exact ⟨r,Subtype.ext hr⟩
  induction hf using Algebra.adjoin_induction with
  | mem f h =>
    obtain ⟨⟨i,a⟩,rfl⟩ := h
    exact ⟨tupleSingle i a,by rw [productCoordinates,tupleLift_single]; rfl⟩
  | algebraMap r => exact ⟨algebraMap k _ r,by rw [AlgHom.commutes]; rfl⟩
  | add f g _ _ h h' =>
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := h'
    exact ⟨a+b,by rw [map_add]; rfl⟩
  | mul f g _ _ h h' =>
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := h'
    exact ⟨a*b,by rw [map_mul]; rfl⟩

/-- Works for any field and arbitrary affine ambient group. -/
theorem mem_ptsClosure_iff (S : Subgroup (WithConv (A →ₐ[k] k)))
    (y z : TupleRing k A n →ₐ[k] k) :
    z ∈ ptsClosure (MulAction.orbit S y) ↔ InClosure S (tuplePointsEquiv y) (tuplePointsEquiv z) := by
  constructor
  · intro h f hf h0
    obtain ⟨r,hr⟩ := productCoordinates_surjective (k := k) (A := A) (n := n) ⟨f,hf⟩
    have he (w : TupleRing k A n →ₐ[k] k) : f (tuplePointsEquiv w) = w r := by
      rw [← productCoordinates_eval w,hr]
    rw [he]
    apply h r
    rintro _ ⟨g,rfl⟩
    change (g.val • y) r = 0
    rw [← he,TupleConj.tuplePointsEquiv_smul]
    exact h0 _ g.property
  · intro h r hr
    rw [← productCoordinates_eval]
    apply h _ (productCoordinates k A n r).property
    intro g hg
    rw [show conjTuples n g (tuplePointsEquiv y) = tuplePointsEquiv (g • y) from
      (TupleConj.tuplePointsEquiv_smul _ _).symm,productCoordinates_eval]
    exact hr _ ⟨⟨g,hg⟩,rfl⟩

theorem isClosedOrbit_iff (S : Subgroup (WithConv (A →ₐ[k] k)))
    (y : TupleRing k A n →ₐ[k] k) :
    IsClosedOrbit S y ↔ Closed S (tuplePointsEquiv y) := by
  rw [IsClosedOrbit,isZariskiClosedPts_iff_ptsClosure_eq]
  constructor
  · intro h x hx
    obtain ⟨z,rfl⟩ := (tuplePointsEquiv (k := k)).surjective x
    obtain ⟨g,hg⟩ := h.subset ((mem_ptsClosure_iff S y z).mpr hx)
    exact ⟨g,g.property,by rw [← hg]; exact TupleConj.tuplePointsEquiv_smul g.val y⟩
  · intro h
    refine Set.Subset.antisymm (fun z hz => ?_) (subset_ptsClosure _)
    obtain ⟨g,hg,he⟩ := h _ ((mem_ptsClosure_iff S y z).mp hz)
    exact ⟨⟨g,hg⟩,tuplePointsEquiv.injective ((TupleConj.tuplePointsEquiv_smul g y).trans he.symm)⟩

end RelativeOrbit

end AlgebraicGeometry.GroupScheme
