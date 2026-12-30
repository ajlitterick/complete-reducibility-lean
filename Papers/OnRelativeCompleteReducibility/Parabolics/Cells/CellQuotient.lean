import AlgGroups.Structure.Dynamic.UnipotentTranslations
import Papers.OnRelativeCompleteReducibility.Parabolics.Image

/-!
# The open cell under a quotient with connected unipotent kernel

A point in the kernel which factors as u p in the open cell has
both factors in the kernel, by uniqueness downstairs. Thus the product
of the intersections of U(−c) and P(c) with the kernel contains a
nonempty basic open there. Unipotence makes this product the full
kernel. Consequently membership in the open cell can be tested in
the target, in particular modulo the unipotent radical.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B]

/-- The point version of the open cell contains a basic open about 1. -/
theorem exists_basicOpen_in_cell [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]
    (c : Cocharacter k (Spec[k] A)) :
    ∃ a : A, (1 : WithConv (A →ₐ[k] k)).ofConv a ≠ 0 ∧
      ∀ g : WithConv (A →ₐ[k] k), g.ofConv a ≠ 0 →
        ∃ u ∈ uniSubgroup k k c.neg, ∃ p ∈ parSubgroup k k c, g = u * p := by
  have h := (mem_range_cellMul_iff c (Spec.mapMulEquiv (1 : WithConv (A →ₐ[k] k)))).mpr
    ⟨1, one_mem _, 1, one_mem _, by rw [map_one, one_mul]⟩
  obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, ha, hs⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open h
      (isOpenImmersion_cellMul c).base_open.isOpen_range
  refine ⟨a, (mapMulEquiv_mem_basicOpen_iff _ _).mp ha, fun g hg => ?_⟩
  obtain ⟨u, hu, p, hp, he⟩ := (mem_range_cellMul_iff c (Spec.mapMulEquiv g)).mp
    (hs ((mapMulEquiv_mem_basicOpen_iff g a).mpr hg))
  obtain ⟨v, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective u
  obtain ⟨q, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective p
  rw [← map_mul] at he
  exact ⟨v, (mem_dynamicUnipotent_mapMulEquiv_iff _ _ _ _).mp hu,
    q, (mem_dynamicParabolic_mapMulEquiv_iff _ _ _ _).mp hp, Spec.mapMulEquiv.injective he⟩

/-- If a product of two cell factors maps to one, both factors do. -/
theorem cell_factors_in_kernel (f : B →ₐc[k] A) (c : Cocharacter k (Spec[k] A))
    {u p : WithConv (A →ₐ[k] k)} (hu : u ∈ uniSubgroup k k c.neg) (hp : p ∈ parSubgroup k k c)
    (h : kPointsPullHom (k := k) f (u * p) = 1) :
    kPointsPullHom (k := k) f u = 1 ∧ kPointsPullHom (k := k) f p = 1 := by
  have hu' := kPointsPullHom_mem_uniSubgroup_cocharPush f c.neg hu
  rw [cocharPush_neg] at hu'
  rw [map_mul] at h
  have hx := eq_one_of_mem_uniSubgroup_neg_inf_parSubgroup _ hu'
    ((eq_inv_of_mul_eq_one_left h).symm ▸ inv_mem (kPointsPullHom_mem_parSubgroup_cocharPush f c hp))
  rw [hx, one_mul] at h
  exact ⟨hx, h⟩

variable [IsAlgClosed k] [Algebra.FiniteType k A]

/-- The whole connected unipotent kernel is in the open cell.
Only the kernel on points has to agree with the given closed subgroup. -/
theorem exists_cell_factors_of_unipotent_kernel [_root_.IsReduced A]
    (f : B →ₐc[k] A) (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)]
    (hU : IsUnipotent k (Spec[k] (A ⧸ J)))
    (hker : ∀ g : WithConv (A →ₐ[k] k), kPointsPullHom (k := k) f g = 1 ↔ KillsIdeal k A J g)
    (c : Cocharacter k (Spec[k] A)) {g : WithConv (A →ₐ[k] k)}
    (hg : kPointsPullHom (k := k) f g = 1) :
    ∃ u ∈ uniSubgroup k k c.neg, ∃ p ∈ parSubgroup k k c, g = u * p := by
  have : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  let i := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J)
  let X := (uniSubgroup k k c.neg).comap i
  let Y := (parSubgroup k k c).comap i
  have hu := isUnipotent_iff_forall_isUnipotentPoint.mp hU
  obtain ⟨a, ha, hh⟩ := exists_basicOpen_in_cell c
  have ev (x : WithConv ((A ⧸ J) →ₐ[k] k)) :
      (i x).ofConv a = x.ofConv (Ideal.Quotient.mk J a) := rfl
  have ha' : Ideal.Quotient.mk J a ≠ 0 := by
    intro he
    apply ha
    have h1 := ev 1
    rw [map_one, he, map_zero] at h1
    exact h1
  obtain ⟨z, rfl⟩ := exists_kPointsPullHom_mk_eq J ((hker g).mp hg)
  have hxy (x : WithConv ((A ⧸ J) →ₐ[k] k)) (hx : x.ofConv (Ideal.Quotient.mk J a) ≠ 0) :
      ∃ u ∈ X, ∃ p ∈ Y, x = u * p := by
    obtain ⟨u, hu', p, hp, he⟩ := hh (i x) (by rwa [ev])
    have hi : kPointsPullHom (k := k) f (i x) = 1 := (hker _).mpr (killsIdeal_kPointsPullHom_mk J x)
    rw [he] at hi
    obtain ⟨h1, h2⟩ := cell_factors_in_kernel f c hu' hp hi
    obtain ⟨v, hv⟩ := exists_kPointsPullHom_mk_eq J ((hker _).mp h1)
    obtain ⟨q, hq⟩ := exists_kPointsPullHom_mk_eq J ((hker _).mp h2)
    change i v = u at hv
    change i q = p at hq
    refine ⟨v, show i v ∈ _ from hv.symm ▸ hu', q, show i q ∈ _ from hq.symm ▸ hp, ?_⟩
    apply kPointsPullHom_mk_injective J
    change i x = i (v * q)
    rw [map_mul, hv, hq, he]
  obtain ⟨u, hu', p, hp, he⟩ := exists_mul_of_basicOpen_of_unipotent X Y
    (fun x _ => hu x) (fun y _ => hu y) ha' hxy z
  exact ⟨i u, hu', i p, hp, by rw [he, map_mul]⟩

/-- A surjection on points with connected unipotent kernel detects the
whole open cell. The target need not be reductive. -/
theorem mem_cell_iff_of_unipotent_kernel [IsDomain A]
    (f : B →ₐc[k] A) (hf : Function.Surjective (kPointsPullHom (k := k) f))
    (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)]
    (hU : IsUnipotent k (Spec[k] (A ⧸ J)))
    (hker : ∀ g : WithConv (A →ₐ[k] k), kPointsPullHom (k := k) f g = 1 ↔ KillsIdeal k A J g)
    (c : Cocharacter k (Spec[k] A)) (g : WithConv (A →ₐ[k] k)) :
    (∃ u ∈ uniSubgroup k k c.neg, ∃ p ∈ parSubgroup k k c, g = u * p) ↔
      ∃ v ∈ uniSubgroup k k (cocharPush f c).neg, ∃ q ∈ parSubgroup k k (cocharPush f c),
        kPointsPullHom (k := k) f g = v * q := by
  rw [← cocharPush_neg]
  constructor
  · rintro ⟨u, hu, p, hp, rfl⟩
    exact ⟨_, kPointsPullHom_mem_uniSubgroup_cocharPush f _ hu,
      _, kPointsPullHom_mem_parSubgroup_cocharPush f _ hp, map_mul _ _ _⟩
  rintro ⟨v, hv, q, hq, he⟩
  obtain ⟨u, hu, rfl⟩ := (map_uniSubgroup_cocharPush f c.neg).ge ⟨hv, hf v⟩
  obtain ⟨p, hp, rfl⟩ := (map_parSubgroup_cocharPush f c).ge ⟨hq, hf q⟩
  have h : kPointsPullHom (k := k) f (u⁻¹ * g * p⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, map_inv, he, inv_mul_cancel_left, mul_inv_cancel]
  obtain ⟨a, ha, b, hb, hab⟩ := exists_cell_factors_of_unipotent_kernel f J hU hker c h
  exact ⟨u * a, mul_mem hu ha, b * p, mul_mem hb hp, by
    rw [mul_assoc, ← mul_assoc a, ← hab]
    group⟩

/-- Useful special case without surjectivity. A lift of a parabolic
element is in the corresponding open cell. -/
theorem exists_cell_factors_of_mem_parabolic [IsDomain A]
    (f : B →ₐc[k] A) (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)]
    (hU : IsUnipotent k (Spec[k] (A ⧸ J)))
    (hker : ∀ g : WithConv (A →ₐ[k] k), kPointsPullHom (k := k) f g = 1 ↔ KillsIdeal k A J g)
    (c : Cocharacter k (Spec[k] A)) {g : WithConv (A →ₐ[k] k)}
    (hg : kPointsPullHom (k := k) f g ∈ parSubgroup k k (cocharPush f c)) :
    ∃ u ∈ uniSubgroup k k c.neg, ∃ p ∈ parSubgroup k k c, g = u * p := by
  obtain ⟨p, hp, he⟩ := exists_parSubgroup_kPointsPullHom_eq f c hg
  have h : kPointsPullHom (k := k) f (g * p⁻¹) = 1 := by rw [map_mul, map_inv, he, mul_inv_cancel]
  obtain ⟨a, ha, b, hb, hab⟩ := exists_cell_factors_of_unipotent_kernel f J hU hker c h
  exact ⟨a, ha, b * p, mul_mem hb hp, by rw [← mul_assoc, ← hab, inv_mul_cancel_right]⟩

end AlgebraicGeometry.GroupScheme
