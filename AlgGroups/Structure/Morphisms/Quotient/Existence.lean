import AlgGroups.Structure.Morphisms.Quotient.LineStabiliser
import AlgGroups.Structure.Morphisms.QuotientFibres

/-! # Quotient by a reduced closed normal subgroup with the prescribed scheme kernel -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.SmoothQuotient

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [_root_.IsReduced A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

/-- Quotient by a closed normal subgroup of a reduced affine group.
The kernel ideal is the vanishing ideal itself. -/
theorem exists_quotient (H : Subgroup (Pt A)) [H.Normal] (hH : IsZariskiClosedPoints H) :
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra k B) (_ : Algebra.FiniteType k B)
      (_ : _root_.IsReduced B) (π : B →ₐc[k] A), Function.Surjective (pull π) ∧
      (pull π).ker = H ∧ kerIdeal π = vanishingIdeal k A H := by
  let J := vanishingIdeal k A H
  obtain ⟨n,ρ,ht,hk⟩ := chevalley_semi_invariant (k := k) J
  let v : Fin (n+1) → k := Pi.single (0 : Fin (n+1)) (1 : k)
  have hv : v ≠ 0 := by
    intro he
    have h := congrFun he 0
    simp [v] at h
  have hl (h : Pt A) (hh : h ∈ H) : ∃ t : k, ρ.rep h v = t • v :=
    (hk h).mp (fun a ha => (mem_vanishingIdeal_iff _ _ _ a).mp ha h hh)
  obtain ⟨B,_,_,_,_,π,hs,hh,hc⟩ := line_quotient ρ.rep ρ.isRational_rep v hv H hl
  -- Test Chevalley's equations on the generic point of the entire
  -- scheme kernel. Its coordinate ring may a priori have nilpotents.
  have hle : J ≤ kerIdeal π := by
    let d : WithConv (A →ₐ[k] (A ⧸ kerIdeal π)) :=
      toConv (Ideal.Quotient.mkₐ k (kerIdeal π))
    have hd : KillsIdeal k A J d := by
      apply (ht _ d).mpr
      intro i hi
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply hc (LinearMap.proj i)
      · change v i = 0
        simp [v,hi]
      · intro g
        rw [eval_matrixCoeff_eq_toMatrix,LinearMap.toMatrix_apply,Pi.basisFun_repr,
          Pi.basisFun_apply]
        rfl
    exact fun a ha => Ideal.Quotient.eq_zero_iff_mem.mp (hd a ha)
  refine ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,π,hs,
    le_antisymm (fun x hx => hH x fun a ha => kills_of_kernel π x (MonoidHom.mem_ker.mp hx) a (hle ha)) hh,
    le_antisymm ?_ hle⟩
  intro a ha
  exact (mem_vanishingIdeal_iff _ _ _ _).mpr fun x hx => kills_of_kernel π x (MonoidHom.mem_ker.mp (hh hx)) a ha

end AlgebraicGeometry.GroupScheme.SmoothQuotient
