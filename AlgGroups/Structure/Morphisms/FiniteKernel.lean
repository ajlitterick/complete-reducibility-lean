import AlgGroups.Structure.Isogeny.Root
import AlgGroups.Structure.Radical.UnipotentRadicalParabolic

/-! # Finite kernel on geometric points gives a finite scheme kernel -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct Pointwise
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k B M : Type u} [Field k] [IsAlgClosed k]
  [CommRing B] [HopfAlgebra k B]
  [CommRing M] [HopfAlgebra k M] [Algebra.FiniteType k M]
local notation:max "pull" f:max => kPointsPullHom (k := k) f

theorem finite_kernel (f : B →ₐc[k] M) (hf : Finite (pull f).ker) :
    Module.Finite k (M ⧸ kerIdeal f) := by
  let I := (kerIdeal f).radical
  have : Nontrivial (M ⧸ kerIdeal f) := Ideal.Quotient.nontrivial_iff.mpr (kerIdeal_ne_top f)
  have : Nontrivial (M ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr fun h =>
    kerIdeal_ne_top f (Ideal.radical_eq_top.mp h)
  have : _root_.IsReduced (M ⧸ I) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  rw [← algDim_eq_zero_iff_moduleFinite,← algDim_quotient_radical,
    algDim_eq_zero_iff_finite_algHom (k := k)]
  let j := Ideal.Quotient.mkₐ k I
  let i : ((M ⧸ I) →ₐ[k] k) → (pull f).ker := fun y => ⟨toConv (y.comp j),by
    apply MonoidHom.mem_ker.mpr
    apply eq_one_of_killsIdeal_ker_counit
    intro b hb
    change y (Ideal.Quotient.mk I (f b)) = 0
    have h : f b ∈ I := Ideal.le_radical (Ideal.mem_map_of_mem f.toAlgHom.toRingHom hb)
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h,map_zero]⟩
  refine Finite.of_injective i fun x y he => AlgHom.ext fun a => ?_
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact AlgHom.congr_fun (congrArg (fun z : (pull f).ker => z.val.ofConv) he) a

end AlgebraicGeometry.GroupScheme
