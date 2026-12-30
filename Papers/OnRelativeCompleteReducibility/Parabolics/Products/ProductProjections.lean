import Papers.OnRelativeCompleteReducibility.Opposition.LeviMeets
import Papers.OnRelativeCompleteReducibility.Parabolics.Units.UnitLifting

/-! # Internal products of group schemes and their cocharacters -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

open SemiCartesianMonoidalCategory

section
variable {S : Scheme.{u}} {G D : Over S} [GrpObj G] [GrpObj D]

/-- A pointwise product into a noncommutative group scheme still defines
a homomorphism whenever the two images centralise one another. -/
theorem isMonHom_mul_of_commute (f g : D ⟶ G) [IsMonHom f] [IsMonHom g]
    (h : ∀ (T : Over S) (x y : Points D T), Commute (x ≫ f) (y ≫ g)) :
    IsMonHom (f * g) where
  one_hom := by
    rw [MonObj.comp_mul, IsMonHom.one_hom, IsMonHom.one_hom]
    exact one_mul (1 : Points G (𝟙_ (Over S)))
  mul_hom := by
    rw [MonObj.mul_eq_mul D, MonObj.comp_mul, MonObj.mul_comp, MonObj.mul_comp]
    have hR : ((f * g) ⊗ₘ (f * g)) ≫ μ[G] =
        (fst D D ≫ (f * g)) * (snd D D ≫ (f * g)) := by
      change _ = CartesianMonoidalCategory.lift (fst D D ≫ (f * g)) (snd D D ≫ (f * g)) ≫ μ[G]
      congr 1
    rw [hR, MonObj.comp_mul, MonObj.comp_mul, mul_assoc, ← mul_assoc (snd D D ≫ f),
      (h _ (snd D D) (fst D D)).eq, mul_assoc, mul_assoc]

/-- Complementary idempotent endomorphisms express a direct product
internally. Both the factors and the ambient group may be noncommutative. -/
structure ProductProjections (p q : G ⟶ G) [IsMonHom p] [IsMonHom q] : Prop where
  split : p * q = 𝟙 G
  left : p ≫ p = p
  right : q ≫ q = q

namespace ProductProjections

variable {p q : G ⟶ G} [IsMonHom p] [IsMonHom q] (h : ProductProjections p q)
  {T : Over S}

include h

lemma decompose (x : Points G T) : homPoints p T x * homPoints q T x = x := by
  rw [homPoints_apply, homPoints_apply, ← MonObj.comp_mul, h.split, Category.comp_id]

lemma commute (x y : Points G T) : Commute (homPoints p T x) (homPoints q T y) := by
  have hh : homPoints p T y * homPoints p T x * (homPoints q T y * homPoints q T x) =
      homPoints p T y * homPoints q T y * (homPoints p T x * homPoints q T x) := by
    rw [h.decompose y, h.decompose x, ← map_mul, ← map_mul, h.decompose]
  apply mul_left_cancel (a := homPoints p T y)
  apply mul_right_cancel (b := homPoints q T x)
  simpa only [mul_assoc] using hh

lemma symm : ProductProjections q p :=
  ⟨by simpa only [homPoints_apply, Category.id_comp] using
    (h.commute (𝟙 G) (𝟙 G)).symm.eq.trans (h.decompose (𝟙 G)),
    h.right, h.left⟩

lemma idem (x : Points G T) : homPoints p T (homPoints p T x) = homPoints p T x := by
  simp only [homPoints_apply, Category.assoc, h.left]

lemma kill (x : Points G T) : homPoints q T (homPoints p T x) = 1 := by
  have hh := h.decompose (homPoints p T x)
  rw [h.idem] at hh
  exact mul_left_cancel (hh.trans (mul_one _).symm)

end ProductProjections
end

end AlgebraicGeometry.GroupScheme
