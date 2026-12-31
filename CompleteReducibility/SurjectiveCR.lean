/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.Pushforward
import AlgGroups.Structure.Subgroups.FiniteIndex
import CompleteReducibility.BialgEquivTransportCR
import CompleteReducibility.LeviConjugate
import AlgGroups.Structure.Dynamic.OpenCell
import AlgGroups.Structure.SimpleFactors.Projection

/-!
# Complete reducibility and surjective homomorphisms

Let `π : G = Spec A → G' = Spec B` be a surjective homomorphism of connected groups over `k = k̄` (the comorphism
`f : B → A` is injective), let `λ` be a cocharacter of `G` and `λ' = π ∘ λ`.

* `exists_uniSubgroup_kPointsPullHom_eq`: `π(U_λ(k)) = U_{λ'}(k)`. (The open cell of `G'` for `λ'` is open and that of `G` is dense.)
* `exists_conj_le_leviSubgroup_of_map`: if `G'` is reductive, `ker π ∩ U_λ = 1`, `X ≤ P_λ(k)` and `π(X)` is `G'`-completely
  reducible, then `u⁻¹ X u ≤ L_λ(k)` for some `u ∈ U_λ(k)`.
* `isGCompletelyReducible_of_map_of_finite_ker`: if moreover the kernel is finite on `k`-points then `X` is `G`-completely reducible as soon
  as `π(X)` is `G'`-completely reducible.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

/-- **Lifting a Levi subgroup along a surjection.** Let `π : G → G'` be a surjective homomorphism of connected groups with `G'` reductive, and
let `λ` be a cocharacter of `G` with `ker π ∩ U_λ(k) = 1`. If `X ≤ P_λ(k)` and `π(X)` is `G'`-completely reducible, then
`u⁻¹ X u ≤ L_λ(k)` for some `u ∈ U_λ(k)`. -/
theorem exists_conj_le_leviSubgroup_of_map [Algebra.FiniteType k A] [IsDomain A] [Algebra.FiniteType k B] [IsDomain B]
    (hred : IsReductive k (Spec[k] B))
    (f : B →ₐc[k] A) (hf : Function.Injective f) (c : Cocharacter k (Spec[k] A))
    (hker : ∀ u ∈ uniSubgroup k k c, kPointsPullHom (k := k) f u = 1 → u = 1)
    {X : Subgroup (WithConv (A →ₐ[k] k))} (hX : X ≤ parSubgroup k k c)
    (hcr : IsGCompletelyReducible k B
      ((X.map (kPointsPullHom (k := k) f)).map (Spec.mapMulEquiv (R := k) (S := B) (T := k)).toMonoidHom)) :
    ∃ u ∈ uniSubgroup k k c, ∀ x ∈ X, u⁻¹ * x * u ∈ leviSubgroup k k c := by
  obtain ⟨v, hv, hvX⟩ := exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible hred (cocharPush f c)
    (Y := X.map (kPointsPullHom (k := k) f)) (by rintro _ ⟨x, hx, rfl⟩; exact kPointsPullHom_mem_parSubgroup_cocharPush f c (hX hx)) hcr
  obtain ⟨u, hu, rfl⟩ := exists_uniSubgroup_kPointsPullHom_eq f hf c hv
  have huP : u ∈ parSubgroup k k c := (mem_parSubgroup_iff k k c u).mpr ((mem_uniSubgroup_iff k k c u).mp hu).1
  refine ⟨u, hu, fun x hx => ?_⟩
  have hy : u⁻¹ * x * u ∈ parSubgroup k k c := mul_mem (mul_mem (inv_mem huP) (hX hx)) huP
  obtain ⟨l, w, hl, hw, hlw⟩ := exists_levi_mul_unipotent c ((killsIdeal_parabolic_iff k _).mpr hy)
  rw [killsIdeal_levi_iff] at hl
  rw [killsIdeal_unipotent_iff] at hw
  have h1 : kPointsPullHom (k := k) f (u⁻¹ * x * u) ∈ leviSubgroup k k (cocharPush f c) := by
    rw [map_mul, map_mul, map_inv]; exact hvX _ ⟨x, hx, rfl⟩
  rw [hlw, map_mul] at h1
  have h2 := (Subgroup.mul_mem_cancel_left _ (kPointsPullHom_mem_leviSubgroup_cocharPush f c hl)).mp h1
  have h3 := hker w hw (eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup _ h2 (kPointsPullHom_mem_uniSubgroup_cocharPush f c hw))
  rw [hlw, h3, mul_one]
  exact hl

omit [IsAlgClosed k] in
/-- If every parabolic subgroup containing `X` has a `U_λ`-conjugate of its Levi subgroup containing `X`, then `X` is completely reducible. -/
lemma isGCompletelyReducible_of_forall_conj {X : Subgroup (WithConv (A →ₐ[k] k))}
    (h : ∀ c : Cocharacter k (Spec[k] A), X ≤ parSubgroup k k c →
      ∃ u ∈ uniSubgroup k k c, ∀ x ∈ X, u⁻¹ * x * u ∈ leviSubgroup k k c) :
    IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  refine isGCompletelyReducible_of_unipotentConjCondition k A fun c _ hc => ?_
  set e := Spec.mapMulEquiv (R := k) (S := A) (T := k) with he
  obtain ⟨u, hu, h1⟩ := h c fun x hx => (mem_dynamicParabolic_mapMulEquiv_iff k A c x).mp (hc ⟨x, hx, rfl⟩)
  refine ⟨e u, ⟨(mem_dynamicUnipotent_mapMulEquiv_iff k A c u).mpr hu, trivial⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_dynamicLevi_conj_iff k A (e u) c (e x)).mpr ?_
  rw [← map_inv, ← map_mul, ← map_mul]
  exact (mem_dynamicLevi_mapMulEquiv_iff k A c _).mpr (h1 x hx)

/-- **Complete reducibility lifts along an isogeny.** Let `π : G → G'` be a surjective homomorphism of connected groups, with `G'` reductive and
`ker π` finite on `k`-points. If `π(X)` is `G'`-completely reducible then `X` is `G`-completely reducible. This is part of
Bate–Martin–Röhrle 2008, Lemma 2.7(ii)(b). -/
theorem isGCompletelyReducible_of_map_of_finite_ker [Algebra.FiniteType k A] [IsDomain A] [Algebra.FiniteType k B] [IsDomain B]
    (hred : IsReductive k (Spec[k] B))
    (f : B →ₐc[k] A) (hf : Function.Injective f)
    (hfin : ((kPointsPullHom (k := k) f).ker : Set (WithConv (A →ₐ[k] k))).Finite) {X : Subgroup (WithConv (A →ₐ[k] k))}
    (hcr : IsGCompletelyReducible k B
      ((X.map (kPointsPullHom (k := k) f)).map (Spec.mapMulEquiv (R := k) (S := B) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  refine isGCompletelyReducible_of_forall_conj fun c hc =>
    exists_conj_le_leviSubgroup_of_map hred f hf c (fun u hu h1 => ?_) hc hcr
  refine eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup c ?_ hu
  rw [← killsIdeal_levi_iff, killsIdeal_dynamicLeviIdeal_iff_commute]
  exact fun lam => (commute_of_mem_finite_normal (MonoidHom.normal_ker _) hfin (MonoidHom.mem_ker.mpr h1) _).eq.symm

end GroupScheme
end AlgebraicGeometry
