import AlgGroups.Structure.Subgroups.LawsOnPoints
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.SupplementExample.Product

/-! # Coordinate maps of the extension in Remark 3.2 -/

open AlgebraicGeometry WithConv
open scoped TensorProduct
universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three
open ChartLaw (blend blend_read)

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] (a : k)
local notation:max "A" => Coords a
local notation:max "L" => (Algebra.TensorProduct.includeLeft : Coords a →ₐ[k] Coords a ⊗[k] Coords a)
local notation:max "R'" => (Algebra.TensorProduct.includeRight : Coords a →ₐ[k] Coords a ⊗[k] Coords a)

private theorem push_idem (f : A →ₐ[k] R) : f (tag a) * f (tag a) = f (tag a) := by
  rw [← map_mul,tag_idem]

variable [IsAlgClosed k]

noncomputable def generic (i : Bool) : Data A :=
  (i,matrix ((diag a).comp Algebra.TensorProduct.includeLeft),diag a (1 ⊗ₜ[k] Polynomial.X))

theorem send_generic [Algebra.FiniteType k R] [_root_.IsReduced R] (p : Data R) :
    send (point a p) (generic a p.1) = p := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change Matrix.SpecialLinearGroup.map (point a p).toRingHom (matrix _) = p.2.1
    rw [← matrix_map]
    have he : (point a p).comp ((diag a).comp Algebra.TensorProduct.includeLeft) =
        sPoint p.2.1 := by
      apply AlgHom.ext
      intro x
      change prodPoint (k := k) p.2.1 p.2.2 (chart a p.1 (diag a (x ⊗ₜ[k] (1 : Polynomial k)))) = _
      rw [chart_diag,prodPoint,Algebra.TensorProduct.productMap_apply_tmul,map_one,mul_one]
    rw [he,matrix_sPoint]
  · change prodPoint (k := k) p.2.1 p.2.2 (chart a p.1 (diag a (1 ⊗ₜ[k] Polynomial.X))) = _
    rw [chart_diag,prodPoint,Algebra.TensorProduct.productMap_apply_tmul,map_one,one_mul,
      Polynomial.aeval_X]

theorem point_injective : Function.Injective (point (R := k) a) := by
  intro p q h
  have hi : p.1 = q.1 := by
    have h' := congrArg (fun f => f (tag a)) h
    simp only [point_tag] at h'
    cases hp : p.1 <;> cases hq : q.1 <;> simp_all
  exact (send_generic a p).symm.trans (by rw [h,hi,send_generic])

local instance : Algebra.FiniteType k (A ⊗[k] A) := algebraFiniteType_tensorProduct
local instance : _root_.IsReduced (A ⊗[k] A) := isReduced_tensorProduct_of_isAlgClosed

noncomputable def comul : A →ₐ[k] A ⊗[k] A :=
  blend _ (push_idem a L) fun i =>
    blend _ (push_idem a R') fun j =>
      point a (op (algebraMap k _ a) (send L (generic a i)) (send R' (generic a j)))

noncomputable def counit : A →ₐ[k] k := point a (false,1,0)

noncomputable def antipode : A →ₐ[k] A :=
  blend _ (tag_idem a) fun i => point a (rev (algebraMap k _ a) (generic a i))

theorem mul_point (p q : Data k) :
    ChartLaw.mul (comul a) (point a p) (point a q) = point a (op a p q) := by
  let f := Algebra.TensorProduct.productMap (point a p) (point a q)
  have hl : f.comp L = point a p := by
    apply AlgHom.ext
    intro x
    change Algebra.TensorProduct.productMap (point a p) (point a q) (x ⊗ₜ[k] (1 : A)) = _
    rw [Algebra.TensorProduct.productMap_apply_tmul,map_one,mul_one]
  have hr : f.comp R' = point a q := by
    apply AlgHom.ext
    intro x
    change Algebra.TensorProduct.productMap (point a p) (point a q) ((1 : A) ⊗ₜ[k] x) = _
    rw [Algebra.TensorProduct.productMap_apply_tmul,map_one,one_mul]
  have hi : f (L (tag a)) = if p.1 then 1 else 0 :=
    (AlgHom.congr_fun hl _).trans (point_tag a p)
  have hj : f (R' (tag a)) = if q.1 then 1 else 0 :=
    (AlgHom.congr_fun hr _).trans (point_tag a q)
  change f.comp (comul a) = _
  rw [comul,blend_read f p.1 hi,blend_read f q.1 hj,send_point,send_op,send_comp,
    send_comp,hl,hr,send_generic,send_generic,f.commutes]
  rfl

theorem unit_point :
    ChartLaw.unit (k := k) (counit a) = point a (false,1,0) := rfl

theorem inv_point (p : Data k) :
    (point a p).comp (antipode a) = point a (rev a p) := by
  rw [antipode,blend_read _ _ (point_tag a p),send_point,send_rev,AlgHom.commutes,send_generic]
  rfl

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three
