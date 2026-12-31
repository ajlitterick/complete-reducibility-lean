import AlgGroups.Structure.Levi.LeviTorus

/-! # Factoring a reduced closed embedding through another

Factorisation of a reduced closed subgroup through another closed
subgroup, tested on geometric points. Used for the inclusion M° → K°.
-/
open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A B D : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] [CommRing D] [HopfAlgebra k D]
  [Algebra.FiniteType k D] [_root_.IsReduced D]
local notation:max "pull" f:max => kPointsPullHom (k := k) f

/-- If the second closed subgroup is reduced and contained in the first on
points, its embedding factors through a closed embedding in the first. -/
theorem exists_surjective_comp_eq_of_range_le (a : A →ₐc[k] B) (b : A →ₐc[k] D)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (h : (pull b).range ≤ (pull a).range) :
    ∃ f : B →ₐc[k] D, Function.Surjective f ∧ f.comp a = b := by
  let I := RingHom.ker a.toAlgHom.toRingHom
  have : I.IsHopfIdeal k := isHopfIdeal_ker_bialgHom a
  let e : (A ⧸ I) ≃ₐc[k] B := quotBialgEquivOfSurjective I a ha fun _ => Iff.rfl
  have hI (x : A) (hx : x ∈ I) : b x = 0 := by
    apply eq_zero_of_forall_ofConv (k := k)
    intro y
    obtain ⟨z,hz⟩ := h (show pull b y ∈ (pull b).range from ⟨y,rfl⟩)
    change (pull b y).ofConv x = 0
    rw [← hz]
    change z.ofConv (a x) = 0
    rw [show a x = 0 from hx,map_zero]
  let q := quotLiftBialgHom I b hI
  let f := q.comp e.symm.toBialgHom
  have hf (x : A) : f (a x) = b x := by
    change q (e.symm (e (Ideal.Quotient.mk I x))) = _
    rw [e.symm_apply_apply]
    rfl
  refine ⟨f,?_,BialgHom.ext hf⟩
  intro z
  obtain ⟨x,rfl⟩ := hb z
  exact ⟨a x,hf x⟩

end AlgebraicGeometry.GroupScheme
