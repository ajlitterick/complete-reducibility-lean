import Mathlib.Algebra.Algebra.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Gluing two affine maps along complementary idempotents -/

universe u
namespace AlgebraicGeometry.GroupScheme.ChartLaw

variable {F R S T : Type u} [Field F] [CommRing R] [Algebra F R]
  [CommRing S] [Algebra F S] [CommRing T] [Algebra F T]

noncomputable def blend (e : S) (he : e * e = e) (f : Bool → R →ₐ[F] S) :
    R →ₐ[F] S where
  toFun x := f false x + e * (f true x - f false x)
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp only [map_add]; ring
  map_mul' x y := by
    simp only [map_mul]
    linear_combination -(f true x - f false x) * (f true y - f false y) * he
  commutes' r := by simp

theorem blend_read (x : S →ₐ[F] T) (i : Bool) {e : S}
    (hx : x e = if i then 1 else 0) (he : e * e = e) (f : Bool → R →ₐ[F] S) :
    x.comp (blend e he f) = x.comp (f i) := by
  apply AlgHom.ext
  intro a
  change x (f false a + e * (f true a - f false a)) = x (f i a)
  rw [map_add,map_mul,hx,map_sub]
  cases i <;> simp

end AlgebraicGeometry.GroupScheme.ChartLaw

namespace AlgebraicGeometry.GroupScheme.ChartLaw

variable {F R K : Type u} [Field F] [CommRing R] [Algebra F R] [Field K] [Algebra F K]

/-- A field-valued point on a disjoint union belongs to one chart. -/
theorem point_of_prod (f : R × R →ₐ[F] K) :
    (f.comp ((AlgHom.id F R).prod (AlgHom.id F R))).comp (AlgHom.fst F R R) = f ∨
    (f.comp ((AlgHom.id F R).prod (AlgHom.id F R))).comp (AlgHom.snd F R R) = f := by
  have h : f (1,0) * f (0,1) = 0 := by
    rw [← map_mul,show ((1,0) : R × R) * (0,1) = 0 from Prod.ext (one_mul _) (zero_mul _),map_zero]
  rcases mul_eq_zero.mp h with h | h
  · right
    apply AlgHom.ext
    rintro ⟨x,y⟩
    change f (y,y) = f (x,y)
    have he : ((y,y) : R × R) = (x,y) + (y-x,0) * (1,0) :=
      Prod.ext (by simp) (by simp)
    rw [he,map_add,map_mul,h,mul_zero,add_zero]
  · left
    apply AlgHom.ext
    rintro ⟨x,y⟩
    change f (x,x) = f (x,y)
    have he : ((x,x) : R × R) = (x,y) + (0,x-y) * (0,1) :=
      Prod.ext (by simp) (by simp)
    rw [he,map_add,map_mul,h,mul_zero,add_zero]

end AlgebraicGeometry.GroupScheme.ChartLaw
