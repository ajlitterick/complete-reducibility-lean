import AlgGroups.Foundations.Algebra.ComplementaryIdempotents
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Supplement.GroupLaw

/-! # Coordinate maps of the two-chart group -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Obstruction

variable {F R S T : Type u} [Field F] [CommRing R] [Algebra F R]
  [CommRing S] [Algebra F S] [CommRing T] [Algebra F T]

open ChartLaw (blend blend_read)

theorem send_comp (f : S →ₐ[F] T) (g : R →ₐ[F] S) (p : Data R) :
    send (S := T) f (send (S := S) g p) = send (S := T) (f.comp g) p := rfl

theorem send_point (f : R →ₐ[F] S) (a : Fˣ) (p : Data R) :
    f.comp (point a p) = point a (send f p) := point_natural a f p

variable (a : Fˣ)
local notation:max "A" => Coords a
local notation:max "L" => (Algebra.TensorProduct.includeLeft : Coords a →ₐ[F] Coords a ⊗[F] Coords a)
local notation:max "R'" => (Algebra.TensorProduct.includeRight : Coords a →ₐ[F] Coords a ⊗[F] Coords a)

private theorem push_idem (f : A →ₐ[F] S) : f (tag a) * f (tag a) = f (tag a) := by
  rw [← map_mul,tag_idem]

noncomputable def comul : A →ₐ[F] A ⊗[F] A :=
  blend _ (push_idem a L) fun i =>
    blend _ (push_idem a R') fun j =>
      point a (op (scalar a _) (send L (generic a i)) (send R' (generic a j)))

noncomputable def counit : A →ₐ[F] F := point a (false,1,1)

noncomputable def antipode : A →ₐ[F] A :=
  blend _ (tag_idem a) fun i => point a (rev (scalar a _) (generic a i))

variable {k : Type u} [Field k] [Algebra F k]

theorem mul_point (p q : Data k) :
    ChartLaw.mul (comul a) (point a p) (point a q) = point a (op (scalar a k) p q) := by
  let f := Algebra.TensorProduct.productMap (point a p) (point a q)
  have hl : f.comp L = point a p := by
    apply AlgHom.ext
    intro x
    change Algebra.TensorProduct.productMap (point a p) (point a q) (x ⊗ₜ[F] (1 : A)) = _
    rw [Algebra.TensorProduct.productMap_apply_tmul,map_one,mul_one]
  have hr : f.comp R' = point a q := by
    apply AlgHom.ext
    intro x
    change Algebra.TensorProduct.productMap (point a p) (point a q) ((1 : A) ⊗ₜ[F] x) = _
    rw [Algebra.TensorProduct.productMap_apply_tmul,map_one,one_mul]
  have hi : f (L (tag a)) = if p.1 then 1 else 0 :=
    (AlgHom.congr_fun hl _).trans (point_tag a p)
  have hj : f (R' (tag a)) = if q.1 then 1 else 0 :=
    (AlgHom.congr_fun hr _).trans (point_tag a q)
  change f.comp (comul a) = _
  rw [comul,blend_read f p.1 hi,blend_read f q.1 hj,send_point,send_op,send_comp,
    send_comp,hl,hr,send_generic,send_generic,scalar_map]

theorem unit_point :
    ChartLaw.unit (k := k) (counit a) = point a (false,1,1) := by
  rw [ChartLaw.unit,counit,send_point]
  simp [send]

theorem inv_point (p : Data S) :
    (point a p).comp (antipode a) = point a (rev (scalar a S) p) := by
  rw [antipode,blend_read _ _ (point_tag a p),send_point,send_rev,scalar_map,send_generic]

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Obstruction
