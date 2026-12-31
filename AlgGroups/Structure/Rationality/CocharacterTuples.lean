import AlgGroups.Foundations.CartesianPowers
import AlgGroups.Structure.Rationality.CocharacterClosure
import AlgGroups.Structure.Rationality.TupleSets

/-! # Cocharacter closure for simultaneous conjugation on a power

Identify the geometric points of the product scheme with tuples.
The identifications also apply to the punctured line and the affine
line, so a limiting curve is equivalent to a family of coordinate curves.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.Action

variable {k : Type u} [Field k] {n : ℕ}

section Limits

variable {B : Type u} [CommRing B] [HopfAlgebra k B]
local notation "G" => Scheme.asOver (Spec (CommRingCat.of B)) (Spec (CommRingCat.of k))
local notation "e" => powerPointsEquiv G (baseSpec k) n

/-- A limit on Gⁿ for simultaneous conjugation is the tuple of the
coordinate limits for a common cocharacter. -/
theorem hasCocharacterLimit_conjPow_iff (c : Cocharacter k (Spec[k] B))
    (x y : baseSpec k ⟶ powerObj (Spec[k] B) n) :
    (conjPow (Spec[k] B) n).HasCocharacterLimit c x y ↔ HasTupleLimit c (e x) (e y) := by
  constructor
  · rintro ⟨f,hf,hy⟩
    refine ⟨fun i => f ≫ powerProj _ i,fun i => ⟨?_,?_⟩⟩
    · change gmToA1 k ≫ f ≫ powerProj _ i =
        c.hom * (gmProj k ≫ x ≫ powerProj _ i) * c.hom⁻¹
      rw [← Category.assoc,hf,conjPow_smul_proj,Category.assoc]
    · change a1Zero k ≫ f ≫ powerProj _ i = y ≫ powerProj _ i
      rw [← Category.assoc,hy]
  · rintro ⟨f,hf⟩
    let E := powerPointsEquiv (Spec[k] B) (A1Scheme k) n
    have hE (i : Fin n) : E.symm f ≫ powerProj _ i = f i :=
      congrFun (E.apply_symm_apply f) i
    refine ⟨E.symm f,?_,?_⟩
    · apply (powerPointsEquiv _ _ n).injective
      funext i
      change (gmToA1 k ≫ E.symm f) ≫ powerProj _ i =
        (conjPow (Spec[k] B) n).smulPoints c.hom (gmProj k ≫ x) ≫ powerProj _ i
      rw [Category.assoc,hE,conjPow_smul_proj,Category.assoc]
      exact (hf i).1
    · apply (e).injective
      funext i
      change (a1Zero k ≫ E.symm f) ≫ powerProj _ i = y ≫ powerProj _ i
      rw [Category.assoc,hE]
      exact (hf i).2

end Limits

variable {F A : Type u} [Field F] [Algebra F k] [CommRing A] [HopfAlgebra F A]
variable (F) (K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A)))
local notation "B" => (k ⊗[F] A)
local notation "G" => Scheme.asOver (Spec (CommRingCat.of B)) (Spec (CommRingCat.of k))
local notation "e" => powerPointsEquiv G (baseSpec k) n
local notation "U" => rationalPointsIn (A₀ := A) F K

/-- On a K(F)-orbit Definitions 5 and 6 agree. -/
theorem isCocharacterClosedSetOver_rationalOrbit_iff {X : Over (Spec ↧k)}
    (α : Action (Spec[k] B) X) (x : baseSpec k ⟶ X) :
    IsCocharacterClosedSetOver F α K (rationalOrbit F α K x) ↔
      HasCocharacterClosedOrbitOver F α K x := by
  refine ⟨fun h => h _ ⟨1, (U).one_mem, α.smulPoints_one x⟩,?_⟩
  rintro h _ ⟨g,hg,rfl⟩ c hc y hl
  have ht := hl.conj g⁻¹
  rw [← smulPoints_mul,inv_mul_cancel,smulPoints_one] at ht
  obtain ⟨u,hu,he⟩ := h _ (hc.conj (inv_mem hg.1) (inv_mem hg.2)) _ ht
  exact ⟨g * u, (U).mul_mem hg hu, by
    rw [smulPoints_mul,he,← smulPoints_mul,mul_inv_cancel,smulPoints_one]⟩

local notation "α" => conjPow G n

/-- Cocharacter closure for subsets of Gⁿ agrees with the tuple predicate. -/
theorem isCocharacterClosedSetOver_conjPow_iff
    (S : Set (Fin n → Points (Spec[k] B) (baseSpec k))) :
    IsCocharacterClosedSetOver F α K ((e) ⁻¹' S) ↔ IsCocharacterClosedOver F K S := by
  constructor
  · intro h x hx c hc y hl
    obtain ⟨x,rfl⟩ := (e).surjective x
    obtain ⟨y,rfl⟩ := (e).surjective y
    exact h x hx c hc y ((hasCocharacterLimit_conjPow_iff c x y).mpr hl)
  · intro h x hx c hc y hl
    exact h _ hx c hc _ ((hasCocharacterLimit_conjPow_iff c x y).mp hl)

/-- Definition 5 for simultaneous conjugation at a chosen representative
is the closedness criterion used in Theorems 7.6, 7.7 and 7.9. -/
theorem hasCocharacterClosedOrbitOver_conjPow_iff
    (v : Fin n → Points (Spec[k] B) (baseSpec k)) :
    HasCocharacterClosedOrbitOver F α K ((e).symm v) ↔
      IsCocharacterClosedOver F K (tupleOrbit U v) := by
  rw [← isCocharacterClosedSetOver_rationalOrbit_iff,
    ← isCocharacterClosedSetOver_conjPow_iff]
  have he (g : Points (Spec[k] B) (baseSpec k)) (i : Fin n) :
      (e) ((α).smulPoints g ((e).symm v)) i = g * v i * g⁻¹ := by
    have h := conjPow_smul_proj g ((e).symm v) i
    have hv : (e).symm v ≫ powerProj _ i = v i := congrFun ((e).apply_symm_apply v) i
    rw [hv] at h
    exact h
  have ho : rationalOrbit F α K ((e).symm v) = (e) ⁻¹' tupleOrbit U v := by
    ext x
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact ⟨g,hg,he g⟩
    · rintro ⟨g,hg,h⟩
      exact ⟨g,hg,(e).injective (funext fun i => (he g i).trans (h i).symm)⟩
  rw [ho]

end AlgebraicGeometry.GroupScheme.Action
