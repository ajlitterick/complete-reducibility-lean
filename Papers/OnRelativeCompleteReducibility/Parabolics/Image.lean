import AlgGroups.Structure.Dynamic.DoubleCell
import CompleteReducibility.SurjectiveCR

/-!
# Parabolics and images

For a homomorphism from a connected reduced affine algebraic group,
the image of P(c) is the intersection of P(f ∘ c) with the image of
the group. The same holds for L and U. No reductivity or surjectivity
is required. All statements are on k-points.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B]

/-- Evaluation commutes with any pushforward, including noninjective
maps of the coordinate algebras. -/
theorem kPointsPullHom_cocharEval (f : B →ₐc[k] A)
    (c : Cocharacter k (Spec[k] A)) (t : kˣ) :
    kPointsPullHom (k := k) f (cocharEval (k := k) c t) =
      cocharEval (k := k) (cocharPush f c) t := by
  apply WithConv.ofConv_injective
  ext b
  change (cocharEval (k := k) c t).ofConv (f b) = _
  rw [cocharEval_apply, cocharEval_apply, cocharAlg_cocharPush]

variable [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A]

/-- A point mapping into P(f ∘ c) differs from a point of P(c) by
a kernel element. In a decomposition g = p u q the middle factor
maps into P(f ∘ c) and U(−f ∘ c), so it maps to one. -/
theorem exists_parSubgroup_kPointsPullHom_eq (f : B →ₐc[k] A)
    (c : Cocharacter k (Spec[k] A)) {g : WithConv (A →ₐ[k] k)}
    (hg : kPointsPullHom (k := k) f g ∈ parSubgroup k k (cocharPush f c)) :
    ∃ p ∈ parSubgroup k k c, kPointsPullHom (k := k) f p = kPointsPullHom (k := k) f g := by
  obtain ⟨x, hx, y, hy, z, hz, he⟩ := exists_parabolic_unipotent_parabolic c (Spec.mapMulEquiv g)
  obtain ⟨p, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  obtain ⟨u, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective y
  obtain ⟨q, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective z
  rw [← map_mul, ← map_mul] at he
  have eg := Spec.mapMulEquiv.injective he
  have hp := (mem_dynamicParabolic_mapMulEquiv_iff _ _ _ _).mp hx
  have hq := (mem_dynamicParabolic_mapMulEquiv_iff _ _ _ _).mp hz
  have hu := (mem_dynamicUnipotent_mapMulEquiv_iff _ _ _ _).mp hy
  let π := kPointsPullHom (k := k) f
  have hpu : π u ∈ parSubgroup k k (cocharPush f c) := by
    have h := mul_mem (inv_mem (kPointsPullHom_mem_parSubgroup_cocharPush f c hp))
      (mul_mem hg (inv_mem (kPointsPullHom_mem_parSubgroup_cocharPush f c hq)))
    rwa [eg, map_mul, map_mul, mul_inv_cancel_right, inv_mul_cancel_left] at h
  have hu' := kPointsPullHom_mem_uniSubgroup_cocharPush f c.neg hu
  rw [cocharPush_neg] at hu'
  have h1 := eq_one_of_mem_uniSubgroup_neg_inf_parSubgroup _ hu' hpu
  exact ⟨p * q, mul_mem hp hq, by simp only [eg, map_mul, h1, mul_one]⟩

theorem map_parSubgroup_cocharPush (f : B →ₐc[k] A) (c : Cocharacter k (Spec[k] A)) :
    (parSubgroup k k c).map (kPointsPullHom (k := k) f) =
      parSubgroup k k (cocharPush f c) ⊓ (kPointsPullHom (k := k) f).range := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨kPointsPullHom_mem_parSubgroup_cocharPush f c hx, x, rfl⟩
  · rintro _ ⟨h, x, rfl⟩
    exact exists_parSubgroup_kPointsPullHom_eq f c h

/-- A point in the image lying in P(f ∘ c) has its two Levi
decomposition factors separately in the images of L(c) and U(c). -/
theorem exists_levi_uni_of_mem_image (f : B →ₐc[k] A) (c : Cocharacter k (Spec[k] A))
    {x : WithConv (B →ₐ[k] k)} (hx : x ∈ parSubgroup k k (cocharPush f c))
    (hy : x ∈ (kPointsPullHom (k := k) f).range) :
    ∃ l ∈ leviSubgroup k k c, ∃ u ∈ uniSubgroup k k c,
      x = kPointsPullHom (k := k) f l * kPointsPullHom (k := k) f u := by
  obtain ⟨p, hp, rfl⟩ := (map_parSubgroup_cocharPush f c).ge ⟨hx, hy⟩
  obtain ⟨l, u, hl, hu, rfl⟩ := exists_levi_mul_unipotent c ((killsIdeal_parabolic_iff k p).mpr hp)
  exact ⟨l, (killsIdeal_levi_iff k _).mp hl, u, (killsIdeal_unipotent_iff k _).mp hu, map_mul _ _ _⟩

theorem map_leviSubgroup_cocharPush (f : B →ₐc[k] A) (c : Cocharacter k (Spec[k] A)) :
    (leviSubgroup k k c).map (kPointsPullHom (k := k) f) =
      leviSubgroup k k (cocharPush f c) ⊓ (kPointsPullHom (k := k) f).range := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨kPointsPullHom_mem_leviSubgroup_cocharPush f c hx, x, rfl⟩
  · rintro x ⟨hx, hy⟩
    obtain ⟨l, hl, u, hu, he⟩ := exists_levi_uni_of_mem_image f c
      (leviSubgroup_le_parSubgroup _ _ hx) hy
    have h := mul_mem (inv_mem (kPointsPullHom_mem_leviSubgroup_cocharPush f c hl)) hx
    rw [he, inv_mul_cancel_left] at h
    have hu' := eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup _ h
      (kPointsPullHom_mem_uniSubgroup_cocharPush f c hu)
    rw [hu', mul_one] at he
    exact ⟨l, hl, he.symm⟩

/-- Compare the public `exists_uniSubgroup_kPointsPullHom_eq`.
The target can be arbitrary if we intersect with the image. -/
theorem map_uniSubgroup_cocharPush (f : B →ₐc[k] A) (c : Cocharacter k (Spec[k] A)) :
    (uniSubgroup k k c).map (kPointsPullHom (k := k) f) =
      uniSubgroup k k (cocharPush f c) ⊓ (kPointsPullHom (k := k) f).range := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨kPointsPullHom_mem_uniSubgroup_cocharPush f c hx, x, rfl⟩
  · rintro x ⟨hx, hy⟩
    obtain ⟨l, hl, u, hu, he⟩ := exists_levi_uni_of_mem_image f c
      (uniSubgroup_le_parSubgroup _ _ hx) hy
    have h := (uniSubgroup k k (cocharPush f c)).mul_mem hx
      (inv_mem (kPointsPullHom_mem_uniSubgroup_cocharPush f c hu))
    rw [he, mul_inv_cancel_right] at h
    have hl' := eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup _
      (kPointsPullHom_mem_leviSubgroup_cocharPush f c hl) h
    rw [hl', one_mul] at he
    exact ⟨u, hu, he.symm⟩

end AlgebraicGeometry.GroupScheme
