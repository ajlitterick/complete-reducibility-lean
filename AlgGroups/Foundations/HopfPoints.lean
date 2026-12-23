/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.SubgroupOrder

/-!
# Points of an affine group scheme as algebra maps

For a commutative Hopf algebra `A` over `k` and `G = Spec A`, the group `G(T)` is the group of algebra maps `A → T` under
convolution, `WithConv (A →ₐ[k] T)`.

* `GPoints k A`: the group `G(k)`.
* `KillsIdeal`: a point of `G` lies in the closed subgroup defined by the ideal `I`.
* `killSubgroup I`: the subgroup of `G(k)` of the points of the closed subgroup defined by a Hopf ideal `I`.
* `pointsPullHom f T`: the homomorphism `H(T) → G(T)` given by a bialgebra map `f : A → B`, for `H = Spec B`. The case
  `T = k` is `kPointsPullHom f`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

/-- The group `G(k)` of `k`-points of `G = Spec A`, as algebra maps `A → k` under convolution. -/
abbrev GPoints (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] : Type u :=
  WithConv (A →ₐ[k] k)

section KillsIdeal

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]

/-- `g : A →ₐ[R] T` kills the ideal `I`. -/
def KillsIdeal (I : Ideal A) {T : Type u} [CommRing T] [Algebra R T]
    (g : WithConv (A →ₐ[R] T)) : Prop :=
  ∀ x ∈ I, g.ofConv x = 0

end KillsIdeal

variable {k : Type u} [Field k] {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

/-- A `k`-point of `Spec A` lies in the closed subgroup `Spec (A ⧸ I)` iff it kills `I`. -/
lemma mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal (I : Ideal A) [I.IsHopfIdeal k]
    (g : WithConv (A →ₐ[k] k)) :
    affinePointsEquiv g ∈ (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) ↔
      KillsIdeal k A I g := by
  rw [ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
  constructor
  · intro h a ha
    have h1 := h a ha
    change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv g)).ofConv) a = 0 at h1
    rwa [MulEquiv.symm_apply_apply] at h1
  · intro h a ha
    change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv g)).ofConv) a = 0
    rw [MulEquiv.symm_apply_apply]
    exact h a ha

/-- The subgroup of `G(k)` of points killing a Hopf ideal `I`. -/
noncomputable def killSubgroup (I : Ideal A) [I.IsHopfIdeal k] :
    Subgroup (WithConv (A →ₐ[k] k)) :=
  ((ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k)).comap
    (affinePointsEquiv (R := k) (A := A) (T := k)).toMonoidHom

lemma mem_killSubgroup_iff (I : Ideal A) [I.IsHopfIdeal k] (g : WithConv (A →ₐ[k] k)) :
    g ∈ killSubgroup (k := k) I ↔ KillsIdeal k A I g :=
  mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I g

/-- Pullback of `T`-points along a homomorphism of Hopf algebras. -/
noncomputable def pointsPullHom (f : A →ₐc[k] B) (T : Type u) [CommRing T] [Algebra k T] :
    WithConv (B →ₐ[k] T) →* WithConv (A →ₐ[k] T) where
  toFun g := WithConv.toConv (g.ofConv.comp f.toAlgHom)
  map_one' := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
    exact congrArg (algebraMap k T) (LinearMap.congr_fun f.counit_comp b)
  map_mul' g₁ g₂ := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
    have h1 := LinearMap.congr_fun f.map_comp_comul b
    simp only [LinearMap.comp_apply] at h1
    change (TensorProduct.map f.toLinearMap f.toLinearMap) (Coalgebra.comul (R := k) b) =
      Coalgebra.comul (R := k) (f b) at h1
    change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map g₁.ofConv g₂.ofConv)
      (Coalgebra.comul (R := k) (f b))) =
      (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map (g₁.ofConv.comp f.toAlgHom)
        (g₂.ofConv.comp f.toAlgHom)) (Coalgebra.comul (R := k) b))
    rw [← h1]
    have h2 : (Algebra.TensorProduct.lmul' k (S := T)).toLinearMap ∘ₗ
        (TensorProduct.map g₁.ofConv.toLinearMap g₂.ofConv.toLinearMap ∘ₗ
          TensorProduct.map f.toLinearMap f.toLinearMap) =
        (Algebra.TensorProduct.lmul' k (S := T)).toLinearMap ∘ₗ
          TensorProduct.map (g₁.ofConv.comp f.toAlgHom).toLinearMap
            (g₂.ofConv.comp f.toAlgHom).toLinearMap := by
      apply TensorProduct.ext'; intro x y; rfl
    exact LinearMap.congr_fun h2 (Coalgebra.comul (R := k) b)

lemma pointsPullHom_ofConv_apply (f : A →ₐc[k] B) (T : Type u) [CommRing T] [Algebra k T]
    (g : WithConv (B →ₐ[k] T)) (a : A) : (pointsPullHom f T g).ofConv a = g.ofConv (f a) := rfl

/-- Pullback of `k`-points along a homomorphism of Hopf algebras: `pointsPullHom` for `T = k`. -/
noncomputable def kPointsPullHom {B A : Type u} [CommRing B] [HopfAlgebra k B] [CommRing A] [HopfAlgebra k A]
    (f : B →ₐc[k] A) : WithConv (A →ₐ[k] k) →* WithConv (B →ₐ[k] k) :=
  pointsPullHom f k

lemma kPointsPullHom_mk_injective (I : Ideal A) [I.IsHopfIdeal k] :
    Function.Injective (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)) := by
  intro x y hxy
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact AlgHom.congr_fun (congrArg WithConv.ofConv hxy) a

lemma killsIdeal_kPointsPullHom_mk (I : Ideal A) [I.IsHopfIdeal k]
    (x : WithConv ((A ⧸ I) →ₐ[k] k)) :
    KillsIdeal k A I (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I) x) := by
  intro a ha
  change x.ofConv (Ideal.Quotient.mk I a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

lemma exists_kPointsPullHom_mk_eq (I : Ideal A) [I.IsHopfIdeal k] {g : WithConv (A →ₐ[k] k)}
    (hg : KillsIdeal k A I g) :
    ∃ x, kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I) x = g :=
  ⟨WithConv.toConv (Ideal.Quotient.liftₐ I g.ofConv hg), by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl⟩

end GroupScheme
end AlgebraicGeometry
