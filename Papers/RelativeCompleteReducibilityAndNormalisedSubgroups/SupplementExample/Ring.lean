import AlgGroups.Foundations.Algebra.ComplementaryIdempotents
import AlgGroups.Structure.Products.AffineProductPoints
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.SupplementExample.Points

/-! # The two SL₃ × 𝔾ₐ charts in Remark 3.2 -/

open AlgebraicGeometry WithConv
open scoped TensorProduct
universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three

noncomputable abbrev D (k : Type u) [Field k] := Coord k ⊗[k] Polynomial k

variable {k R S : Type u} [Field k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- The parameter is the square of the splitting obstruction's generator. -/
def Coords (_ : k) := D k × D k

variable (a : k)
noncomputable instance : CommRing (Coords a) := inferInstanceAs (CommRing (D k × D k))
noncomputable instance : Algebra k (Coords a) := inferInstanceAs (Algebra k (D k × D k))

instance : Algebra.FiniteType k (D k) := algebraFiniteType_tensorProduct
instance : Algebra.FiniteType k (Coords a) := inferInstanceAs (Algebra.FiniteType k (D k × D k))

instance [IsAlgClosed k] : IsDomain (D k) := isDomain_tensorProduct_of_isAlgClosed
instance [IsAlgClosed k] : _root_.IsReduced (Coords a) :=
  inferInstanceAs (_root_.IsReduced (D k × D k))

noncomputable def chart (i : Bool) : Coords a →ₐ[k] D k :=
  if i then AlgHom.snd k (D k) (D k) else AlgHom.fst k (D k) (D k)

noncomputable def diag : D k →ₐ[k] Coords a :=
  (AlgHom.id k (D k)).prod (AlgHom.id k (D k))

noncomputable def tag : Coords a := ((0,1) : D k × D k)

@[simp]
theorem chart_diag (i : Bool) (x : D k) : chart a i (diag a x) = x := by cases i <;> rfl

@[simp]
theorem chart_tag (i : Bool) : chart a i (tag a) = if i then 1 else 0 := by cases i <;> rfl

theorem tag_idem : tag a * tag a = tag a :=
  Prod.ext (zero_mul _) (one_mul _)

abbrev Data (R : Type u) [CommRing R] := Bool × SL R × R

noncomputable def send (f : R →ₐ[k] S) (p : Data R) : Data S :=
  (p.1,Matrix.SpecialLinearGroup.map f.toRingHom p.2.1,f p.2.2)

variable [IsAlgClosed k] [Algebra.FiniteType k R] [_root_.IsReduced R]
  [Algebra.FiniteType k S] [_root_.IsReduced S]

noncomputable def prodPoint (m : SL R) (x : R) : D k →ₐ[k] R :=
  Algebra.TensorProduct.productMap (sPoint m) (Polynomial.aeval x)

noncomputable def point (p : Data R) : Coords a →ₐ[k] R :=
  (prodPoint p.2.1 p.2.2).comp (chart a p.1)

theorem send_point (f : R →ₐ[k] S) (p : Data R) :
    f.comp (point a p) = point a (send f p) := by
  have he : f.comp (prodPoint p.2.1 p.2.2) =
      prodPoint (Matrix.SpecialLinearGroup.map f.toRingHom p.2.1) (f p.2.2) := by
    apply Algebra.TensorProduct.ext'
    intro x y
    have h : f.comp (Polynomial.aeval p.2.2) = Polynomial.aeval (f p.2.2) := by
      ext
      simp
    rw [prodPoint,prodPoint,AlgHom.comp_apply,Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.productMap_apply_tmul,map_mul,← AlgHom.comp_apply,sPoint_natural,
      ← AlgHom.comp_apply,h]
  rw [point,← AlgHom.comp_assoc,he]
  rfl

theorem point_tag (p : Data R) : point a p (tag a) = if p.1 then 1 else 0 := by
  rw [point,AlgHom.comp_apply,chart_tag]
  split <;> simp

theorem prodPoint_surj (f : D k →ₐ[k] k) : ∃ m x, prodPoint m x = f := by
  let v := f.comp (Algebra.TensorProduct.includeLeft : Coord k →ₐ[k] D k)
  let w := f.comp (Algebra.TensorProduct.includeRight : Polynomial k →ₐ[k] D k)
  refine ⟨matrix v,w Polynomial.X,?_⟩
  have hv : sPoint (matrix v) = v := matrix_inj (matrix_sPoint _)
  have hw : Polynomial.aeval (w Polynomial.X) = w := by ext; simp
  rw [prodPoint,hv,hw]
  apply Algebra.TensorProduct.ext'
  intro x y
  rw [Algebra.TensorProduct.productMap_apply_tmul]
  change f (x ⊗ₜ[k] (1 : Polynomial k)) * f ((1 : Coord k) ⊗ₜ[k] y) = _
  rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

theorem point_surjective (f : Coords a →ₐ[k] k) : ∃ p : Data k, point a p = f := by
  obtain ⟨m,x,he⟩ := prodPoint_surj (f.comp (diag a))
  rcases ChartLaw.point_of_prod (R := D k) f with h|h
  · exact ⟨(false,m,x),by rw [point,he]; exact h⟩
  · exact ⟨(true,m,x),by rw [point,he]; exact h⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three
