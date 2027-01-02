import AlgGroups.Structure.Products.AffineProductPoints
import AlgGroups.Structure.Dynamic.Pushforward

/-! # Cocharacters, parabolics and Levi subgroups of an affine product

Extensions of orbit maps over zero are paired using the same product
as the cocharacters. This works on all algebra points, including over
nonreduced algebras.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

namespace AffineProduct

variable {k A B : Type u} [Field k]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

variable (c : Cocharacter k (Spec[k] A)) (d : Cocharacter k (Spec[k] B))

noncomputable def cocharacter : Cocharacter k (Spec[k] (A ⊗[k] B)) :=
  ⟨ofBialgHom (pair (cocharBialgHom c) (cocharBialgHom d))⟩

theorem cocharAlg_pair :
    cocharAlg k (cocharacter (A := A) (B := B) c d) =
      Algebra.TensorProduct.productMap (cocharAlg k c) (cocharAlg k d) := by
  rw [← cocharBialgHom_toAlgHom c, ← cocharBialgHom_toAlgHom d]
  apply WithConv.toConv_injective
  apply (Spec.mapMulEquiv (R := k) (S := A ⊗[k] B) (T := GmHopf k)).injective
  rw [mapMulEquiv_cocharAlg]
  ext1
  rfl

theorem fst_cocharAlg (a : A) :
    cocharAlg k c a = cocharAlg k (cocharacter (A := A) (B := B) c d) (fst k A B a) := by
  rw [cocharAlg_pair]
  exact (AlgHom.congr_fun (prod_fst (cocharAlg k c) (cocharAlg k d)) a).symm

theorem snd_cocharAlg (b : B) :
    cocharAlg k d b = cocharAlg k (cocharacter (A := A) (B := B) c d) (snd k A B b) := by
  rw [cocharAlg_pair]
  exact (AlgHom.congr_fun (prod_snd (cocharAlg k c) (cocharAlg k d)) b).symm

theorem eta (e : Cocharacter k (Spec[k] (A ⊗[k] B))) :
    cocharacter (A := A) (B := B) (cocharPush (fst k A B) e) (cocharPush (snd k A B) e) = e := by
  have he : cocharAlg k (cocharacter (A := A) (B := B) (cocharPush (fst k A B) e) (cocharPush (snd k A B) e)) =
      cocharAlg k e := by
    rw [cocharAlg_pair]
    apply algHom_ext
    · rw [prod_fst]
      exact AlgHom.ext (cocharAlg_cocharPush _ _)
    · rw [prod_snd]
      exact AlgHom.ext (cocharAlg_cocharPush _ _)
  apply Cocharacter.ext
  rw [← mapMulEquiv_cocharAlg, he, mapMulEquiv_cocharAlg]

variable {T : Type u} [CommRing T] [Algebra k T]
  (x : WithConv ((A ⊗[k] B) →ₐ[k] T))

theorem orbit :
    points (k := k) (GmHopf T) (orbitHom k T (cocharacter (A := A) (B := B) c d) x) =
      (orbitHom k T c ((points (k := k) T x).1), orbitHom k T d ((points (k := k) T x).2)) :=
  Prod.ext (orbitHom_pointsPullHom_of_bialgHom _ _ _ (fst_cocharAlg c d) T x).symm
    (orbitHom_pointsPullHom_of_bialgHom _ _ _ (snd_cocharAlg c d) T x).symm

theorem post {U : Type u} [CommRing U] [Algebra k U] (ψ : T →ₐ[k] U) :
    points (k := k) U (convPost k _ ψ x) =
      (convPost k A ψ ((points (k := k) T x).1), convPost k B ψ ((points (k := k) T x).2)) :=
  Prod.ext (convPost_pointsPullHom (fst k A B) ψ x).symm
    (convPost_pointsPullHom (snd k A B) ψ x).symm

theorem mem_parSubgroup_iff :
    x ∈ parSubgroup k T (cocharacter (A := A) (B := B) c d) ↔
      (points (k := k) T x).1 ∈ parSubgroup k T c ∧
      (points (k := k) T x).2 ∈ parSubgroup k T d := by
  constructor
  · rintro ⟨p, hp⟩
    have h := congrArg (points (k := k) (GmHopf T) (A := A) (B := B)) hp
    rw [post, orbit] at h
    exact ⟨⟨_, congrArg Prod.fst h⟩, ⟨_, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    refine ⟨(points (k := k) _).symm (p, q), ?_⟩
    apply (points (k := k) (GmHopf T) (A := A) (B := B)).injective
    rw [post, orbit, MulEquiv.apply_symm_apply]
    exact Prod.ext hp hq

theorem mem_leviSubgroup_iff :
    x ∈ leviSubgroup k T (cocharacter (A := A) (B := B) c d) ↔
      (points (k := k) T x).1 ∈ leviSubgroup k T c ∧
      (points (k := k) T x).2 ∈ leviSubgroup k T d := by
  change orbitHom k T (cocharacter (A := A) (B := B) c d) x = convPost k _ (laurentConst k T) x ↔ _
  rw [← (points (k := k) (GmHopf T) (A := A) (B := B)).injective.eq_iff, orbit, post,
    Prod.mk.injEq]
  rfl

end AffineProduct

end AlgebraicGeometry.GroupScheme
