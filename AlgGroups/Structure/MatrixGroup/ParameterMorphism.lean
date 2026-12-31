import AlgGroups.Structure.Classical.Linear
import AlgGroups.Structure.Isogeny.PointHom
import AlgGroups.Structure.MatrixGroup.ReductiveParameters

/-! # Regular matrix parametrisations and the associated affine morphism -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.MatrixGroups

variable {k Γ : Type u} [Field k] [IsAlgClosed k] [Group Γ]
  {n : Type} [Fintype n] [DecidableEq n]

namespace Parameter

/-- The entries of each matrix used below are regular functions of the
connected reductive parameters. -/
theorem morphism (P : Parameter k Γ) (ρ : Γ →* Matrix.GeneralLinearGroup n k)
    (hρ : ∀ i j, P.Regular fun x => (ρ x).val i j) :
    ∃ f : GLHopf k n →ₐc[k] P.A, ∀ g, kPointsPullHom f g = GLHopf.glPoint (ρ (P.pt g)) := by
  choose F hF using hρ
  let M := Matrix.of F
  let N := M.map (HopfAlgebra.antipode k)
  have hm (x : WithConv (P.A →ₐ[k] k)) :
      x.ofConv.toRingHom.mapMatrix M = (ρ (P.pt x)).val :=
    Matrix.ext fun i j => (hF i j x).symm
  have hn (x : WithConv (P.A →ₐ[k] k)) :
      x.ofConv.toRingHom.mapMatrix N = ((ρ (P.pt x))⁻¹).val := by
    rw [← map_inv,← map_inv,← hm]
    rfl
  have hmn : M * N = 1 := by
    ext i j
    apply sub_eq_zero.mp
    apply eq_zero_of_forall_ofConv (k := k)
    intro x
    rw [map_sub,sub_eq_zero]
    have hs : x.ofConv.toRingHom.mapMatrix (M*N) = x.ofConv.toRingHom.mapMatrix 1 := by
      rw [map_mul,map_one,hm,hn,← Units.val_mul,mul_inv_cancel]
      rfl
    exact congrArg (fun X : Matrix n n k => X i j) hs
  let X : Matrix.GeneralLinearGroup n P.A := ⟨M,N,hmn,mul_eq_one_comm.mp hmn⟩
  let φ := ((GLHopf.pointsEquiv k P.A n).symm X).ofConv
  have he (x : WithConv (P.A →ₐ[k] k)) :
      toConv (x.ofConv.comp φ) = GLHopf.glPoint (ρ (P.pt x)) := by
    apply (GLHopf.pointsEquiv k k n).injective
    rw [GLHopf.pointsEquiv_glPoint]
    apply Units.ext
    ext i j
    have hφ : φ (glX k n i j) = M i j := congrArg
      (fun Z : Matrix.GeneralLinearGroup n P.A => Z.val i j)
      ((GLHopf.pointsEquiv k P.A n).apply_symm_apply X)
    change x.ofConv (φ (glX k n i j)) = _
    rw [hφ]
    exact (hF i j x).symm
  obtain ⟨f,hf⟩ := exists_bialgHom_of_points φ fun x y => by
    rw [he,he,he,map_mul,map_mul,GLHopf.glPoint_mul]
  refine ⟨f,fun x => ?_⟩
  rw [← he]
  exact WithConv.ofConv_injective (AlgHom.ext fun a => congrArg x.ofConv (hf a))

end Parameter

end AlgebraicGeometry.GroupScheme.MatrixGroups
