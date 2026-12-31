import AlgGroups.Structure.MatrixGroup.AdMatrix
import ReductiveReps.Weights.Linearise

/-! # Conjugation on the endomorphism representation V ⊗ V* -/

open AlgebraicGeometry WithConv TensorProduct
open scoped Matrix TensorProduct
universe u v
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {V : Type v} [AddCommGroup V] [Module k V] [Module.Finite k V]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "T" => V ⊗[k] Module.Dual k V
local notation:max "pull" f:max => kPointsPullHom (k := k) f

private theorem tensor_end {G : Type*} [Group G] (ρ : Representation k G V) :
    ∃ e : T ≃ₗ[k] Module.End k V, ∀ g x,
      e (ρ.tprod ρ.dual g x) = ρ g ∘ₗ e x ∘ₗ ρ g⁻¹ := by
  let t := TensorProduct.comm k V (Module.Dual k V)
  refine ⟨t.trans (dualTensorHomEquiv k V V),?_⟩
  intro g x
  have he : t (ρ.tprod ρ.dual g x) = TensorProduct.map (ρ.dual g) (ρ g) (t x) := by
    induction x using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  rw [LinearEquiv.trans_apply,he]
  exact LinearMap.congr_fun (Representation.dualTensorHom_comm ρ ρ g) (t x)

variable {m : ℕ} [IsAlgClosed k]
local notation:max "B" => GLHopf k (Fin m)
local notation:max "P" => ptMatrix (BialgHom.id k B)

theorem tensor_lie (ρ : Representation k (Pt A) V) (b : Module.Basis (Fin m) k V)
    (f : B →ₐc[k] A) (he : ∀ g v, b.equivFun (ρ g v) = stdRep f g (b.equivFun v)) :
    ∃ e : T ≃ₗ[k] PointDerivation k B,
      ∀ g x, e (ρ.tprod ρ.dual g x) = Ad (pull f g) (e x) := by
  obtain ⟨d,hd⟩ := tensor_end ρ
  have hm (g) : LinearMap.toMatrix b b (ρ g) = P (pull f g) := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    obtain ⟨x,rfl⟩ := b.equivFun.surjective v
    rw [b.equivFun_apply,LinearMap.toMatrix_mulVec_repr]
    have h := he g x
    rw [stdRep_eq_mulVec] at h
    exact h
  let l : PointDerivation k B ≃ₗ[k] Matrix (Fin m) (Fin m) k :=
    LinearEquiv.ofBijective PointDerivation.glToMatrix ⟨PointDerivation.glToMatrix_injective,
      fun X => ⟨_,PointDerivation.glToMatrix_glOfMatrix X⟩⟩
  let e := (d.trans (LinearMap.toMatrix b b)).trans l.symm
  have el (x) : PointDerivation.glToMatrix (e x) = LinearMap.toMatrix b b (d x) :=
    l.apply_symm_apply _
  refine ⟨e,fun g x => PointDerivation.glToMatrix_injective (R := k) (n := Fin m) ?_⟩
  rw [glToMatrix_Ad,el,el,hd,LinearMap.toMatrix_comp b b b,LinearMap.toMatrix_comp b b b,
    hm,hm,map_inv,ptMatrix_inv,Matrix.mul_assoc]

omit [Module.Finite k V] in
theorem tensor_kernel (ρ : Representation k (Pt A) V) (b : Module.Basis (Fin m) k V)
    (f : B →ₐc[k] A) (he : ∀ g v, b.equivFun (ρ g v) = stdRep f g (b.equivFun v)) :
    (pull f).ker = ρ.ker := by
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
  constructor
  · intro hg
    refine LinearMap.ext fun v => b.equivFun.injective ?_
    rw [he,← stdRep_id_pull,hg,map_one]
    rfl
  · intro hg
    apply eq_one_of_stdRep_id
    rw [stdRep_id_pull]
    refine LinearMap.ext fun v => ?_
    obtain ⟨x,rfl⟩ := b.equivFun.surjective v
    rw [← he,hg]
    rfl

end AlgebraicGeometry.GroupScheme
