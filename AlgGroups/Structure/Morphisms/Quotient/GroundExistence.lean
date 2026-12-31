import AlgGroups.Structure.Morphisms.Quotient.Existence
import AlgGroups.Structure.Morphisms.Quotient.GroundGenerators
import AlgGroups.Structure.Morphisms.Quotient.GroundImage

/-! # Ground quotient by a geometrically reduced normal subgroup

First take the quotient over the algebraically closed field. Capture
its generators by coefficients of a ground representation trivial on
the subgroup and take the image over the ground field. Comparing the
kernel ideals shows that the new geometric scheme kernel is the
original reduced subgroup.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.GroundQuotient

variable {F k D E : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing D] [HopfAlgebra F D] [CommRing E] [HopfAlgebra F E]
local notation:max "Geo" R:max => (k ⊗[F] R)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

private theorem kernel_le_of_range_le {A B P : Type u} [CommRing A] [HopfAlgebra k A]
    [CommRing B] [HopfAlgebra k B] [CommRing P] [HopfAlgebra k P]
    (π : B →ₐc[k] A) (p : P →ₐc[k] A) (hr : π.toAlgHom.range ≤ p.toAlgHom.range) :
    kerIdeal π ≤ kerIdeal p := by
  refine Ideal.map_le_iff_le_comap.mpr fun b hb => ?_
  obtain ⟨c,hc⟩ := hr (show π b ∈ π.toAlgHom.range from ⟨b,rfl⟩)
  change p c = π b at hc
  have he : Coalgebra.counit (R := k) c = 0 := by
    have h1 : Coalgebra.counit (R := k) (p c) = Coalgebra.counit (R := k) c :=
      LinearMap.congr_fun p.counit_comp c
    rw [← h1,hc]
    exact (LinearMap.congr_fun π.counit_comp b).trans hb
  change π b ∈ kerIdeal p
  rw [← hc]
  exact Ideal.mem_map_of_mem _ he

variable [IsAlgClosed k] [Algebra.FiniteType F D] [Algebra.FiniteType F E]
  [_root_.IsReduced (k ⊗[F] D)] [_root_.IsReduced (k ⊗[F] E)]

/-- If the geometric image of q is normal, there is a quotient over F
whose geometric scheme kernel is that reduced image. -/
theorem exists_quotient (q : D →ₐc[F] E) (hn : (pull (extendMap k q)).range.Normal) :
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra F B) (_ : Algebra.FiniteType F B)
      (_ : _root_.IsReduced (Geo B)) (p : B →ₐc[F] D),
      Function.Surjective (pull (extendMap k p)) ∧
      (pull (extendMap k p)).ker = (pull (extendMap k q)).range ∧
      kerIdeal (extendMap k p) = vanishingIdeal k (Geo D) (pull (extendMap k q)).range := by
  let H := (pull (extendMap k q)).range
  have hH : IsZariskiClosedPoints H := by
    intro x hx
    apply exists_kPointsPullHom_eq_of_killsIdeal_ker
    intro a ha
    apply hx
    apply (mem_vanishingIdeal_iff _ _ _ _).mpr
    rintro _ ⟨y,rfl⟩
    change y.ofConv (extendMap k q a) = 0
    rw [show extendMap k q a = 0 from ha,map_zero]
  obtain ⟨P,_,_,_,_,π,_,hk,hker⟩ := SmoothQuotient.exists_quotient H hH
  obtain ⟨n,f,hf,hc⟩ := covering_map q π hk.symm
  obtain ⟨B,_,_,_,_,p,hs,hpf,hfp⟩ := ground_image (k := k) f
  have hle : H ≤ (pull (extendMap k p)).ker := by
    apply kills_subgroup
    intro b
    obtain ⟨a,ha⟩ := hpf (show p b ∈ p.toAlgHom.range from ⟨b,rfl⟩)
    change f a = p b at ha
    rw [← ha]
    exact AlgHom.congr_fun hc a
  have hl : vanishingIdeal k (Geo D) H ≤ kerIdeal (extendMap k p) := by
    rw [← hker]
    exact kernel_le_of_range_le π _ (hf.trans hfp)
  refine ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,p,hs,le_antisymm ?_ hle,
    le_antisymm ?_ hl⟩
  · exact fun x hx => hH x fun a ha =>
      kills_of_kernel _ x (MonoidHom.mem_ker.mp hx) a (hl ha)
  · exact fun a ha => (mem_vanishingIdeal_iff _ _ _ a).mpr fun x hx =>
      kills_of_kernel _ x (MonoidHom.mem_ker.mp (hle hx)) a ha

end AlgebraicGeometry.GroupScheme.GroundQuotient
