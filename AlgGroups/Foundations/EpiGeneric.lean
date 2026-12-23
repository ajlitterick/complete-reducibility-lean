/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.Algebra.Category.Ring.Epi
import AlgGroups.Foundations.Dimension

/-!
# Ring epimorphisms: fields, generic isomorphism, and dimension

A ring epimorphism `A → B` is a morphism whose spectrum `Spec B → Spec A` is a monomorphism of
schemes. From this we deduce:

* an epimorphism from a field to a nonzero ring is an isomorphism (`fieldEpi`): it is flat,
  surjective on spectra and a monomorphism;
* an injective epimorphism of finite type between domains is an isomorphism after inverting a
  nonzero element of the source (`genIso`);
* over an algebraically closed field, an epimorphism between finitely generated domains of the same
  dimension is injective (`injective_of_epi_of_algDim_eq`).
-/

open CategoryTheory

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-- The spectrum of a ring epimorphism is a monomorphism of schemes. -/
theorem mono_Spec {K C : CommRingCat.{u}} (f : K ⟶ C) [Epi f] : Mono (Spec.map f) := by
  have : Mono f.op := inferInstance
  exact inferInstanceAs (Mono (Scheme.Spec.map f.op))

/-- A ring epimorphism from a field to a nonzero ring is bijective. -/
theorem fieldEpi {K C : Type u} [Field K] [CommRing C] [Nontrivial C] [Algebra K C]
    [Epi (CommRingCat.ofHom (algebraMap K C))] : Function.Bijective (algebraMap K C) := by
  have := mono_Spec (CommRingCat.ofHom (algebraMap K C))
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap K C))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap K C))) :=
    ⟨fun _ => ⟨Classical.arbitrary (PrimeSpectrum C), Subsingleton.elim (α := PrimeSpectrum K) _ _⟩⟩
  have := Flat.isIso_of_surjective_of_mono (Spec.map (CommRingCat.ofHom (algebraMap K C)))
  exact (isIso_SpecMap_iff (f := CommRingCat.ofHom (algebraMap K C))).mp this

/-- **Generic isomorphism for epimorphisms.** If `A → B` is an injective ring epimorphism of finite
type between domains, then there is `f ≠ 0` in `A` with `A_f = B_f`: every element of `B` becomes
an element of `A` after multiplication by a power of `f`. -/
theorem genIso {A B : Type u} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
    [Algebra.FiniteType A B] (hinj : Function.Injective (algebraMap A B))
    [Epi (CommRingCat.ofHom (algebraMap A B))] :
    ∃ f : A, f ≠ 0 ∧ ∀ b : B, ∃ (a : A) (n : ℕ), algebraMap A B (f ^ n) * b = algebraMap A B a := by
  let K := FractionRing A
  let M := Algebra.algebraMapSubmonoid B (nonZeroDivisors A)
  have hM : M ≤ nonZeroDivisors B := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h =>
      nonZeroDivisors.ne_zero ha (hinj (h.trans (map_zero _).symm))
  let C := Localization M
  let _ : Algebra K C := (IsLocalization.map (M := nonZeroDivisors A) (T := M) C (algebraMap A B)
    (Submonoid.le_comap_map _) : K →+* C).toAlgebra
  have hsq : (algebraMap K C).comp (algebraMap A K) = (algebraMap B C).comp (algebraMap A B) :=
    IsLocalization.map_comp _
  have hinjC : Function.Injective (algebraMap B C) := IsLocalization.injective C hM
  have : Nontrivial C := hinjC.nontrivial
  have : Epi (CommRingCat.ofHom (algebraMap K C)) := by
    refine ⟨fun {Z} g h hgh => ?_⟩
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext M
    have h0 : CommRingCat.ofHom (algebraMap A B) ≫
          CommRingCat.ofHom (g.hom.comp (algebraMap B C)) =
        CommRingCat.ofHom (algebraMap A B) ≫
          CommRingCat.ofHom (h.hom.comp (algebraMap B C)) := by
      apply CommRingCat.hom_ext
      change (g.hom.comp (algebraMap B C)).comp (algebraMap A B) =
        (h.hom.comp (algebraMap B C)).comp (algebraMap A B)
      rw [RingHom.comp_assoc, RingHom.comp_assoc, ← hsq, ← RingHom.comp_assoc,
        ← RingHom.comp_assoc]
      exact congrArg (fun r : K →+* Z => r.comp (algebraMap A K))
        (congrArg CommRingCat.Hom.hom hgh)
    exact congrArg CommRingCat.Hom.hom ((cancel_epi _).mp h0)
  have hsurj := (fieldEpi (K := K) (C := C)).2
  -- each `b` is a fraction with denominator in `A`
  have hfrac : ∀ b : B, ∃ s : A, s ≠ 0 ∧ ∃ a : A, algebraMap A B s * b = algebraMap A B a := by
    intro b
    obtain ⟨x, hx⟩ := hsurj (algebraMap B C b)
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors A) x
    refine ⟨s, nonZeroDivisors.ne_zero s.2, a, hinjC ?_⟩
    have h1 := fun y => RingHom.congr_fun hsq y
    simp only [RingHom.comp_apply] at h1
    rw [map_mul, ← h1, ← hx, ← map_mul, ← h1]
    congr 1
    rw [mul_comm]; exact IsLocalization.mk'_spec K a s
  choose s hs a ha using hfrac
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra A B).FG)
  refine ⟨∏ b ∈ t, s b, Finset.prod_ne_zero_iff.mpr fun b _ => hs b, fun b => ?_⟩
  set f := ∏ b ∈ t, s b
  have hb : b ∈ Algebra.adjoin A (t : Set B) := ht ▸ Algebra.mem_top
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem s hx
    exact ⟨r * a x, 1, by rw [pow_one, show f = s x * r from hr, map_mul, map_mul, ← ha]; ring⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, n, h1⟩ := hx
    obtain ⟨b, m, h2⟩ := hy
    exact ⟨f ^ m * a + f ^ n * b, n + m, by
      simp only [map_add, map_mul, ← h1, ← h2, pow_add]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, n, h1⟩ := hx
    obtain ⟨b, m, h2⟩ := hy
    exact ⟨a * b, n + m, by simp only [map_mul, ← h1, ← h2, pow_add]; ring⟩

/-- Over an algebraically closed field `k`, a ring epimorphism `A → C` between finitely generated
`k`-domains with `dim C = dim A` is injective. -/
theorem injective_of_epi_of_algDim_eq {k A C : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [CommRing C] [IsDomain C] [Algebra k C] [Algebra.FiniteType k C]
    (φ : A →ₐ[k] C) [Epi (CommRingCat.ofHom φ.toRingHom)]
    (hdim : algDim C = algDim A) : Function.Injective φ := by
  let K : Ideal A := RingHom.ker φ.toRingHom
  have : K.IsPrime := RingHom.ker_isPrime φ.toRingHom
  let ψ : A ⧸ K →+* C := Ideal.Quotient.lift K φ.toRingHom fun _ h => h
  have hψ : Function.Injective ψ := RingHom.lift_injective_of_ker_le_ideal K _ le_rfl
  let _ : Algebra (A ⧸ K) C := ψ.toAlgebra
  have : IsScalarTower k (A ⧸ K) C :=
    IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have : Algebra.FiniteType (A ⧸ K) C := Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  have : Epi (CommRingCat.ofHom (algebraMap (A ⧸ K) C)) := by
    have : Epi (CommRingCat.ofHom (Ideal.Quotient.mk K) ≫ CommRingCat.ofHom ψ) :=
      inferInstanceAs (Epi (CommRingCat.ofHom φ.toRingHom))
    exact epi_of_epi (CommRingCat.ofHom (Ideal.Quotient.mk K)) (CommRingCat.ofHom ψ)
  obtain ⟨f, hf, hfrac⟩ := genIso (A := A ⧸ K) (B := C) hψ
  have hψf : ψ f ≠ 0 := (map_ne_zero_iff ψ hψ).mpr hf
  -- `(A ⧸ K)_f ≅ C_f`
  let g : Localization.Away f →+* Localization.Away (ψ f) :=
    IsLocalization.Away.map _ _ ψ f
  have hg : ∀ x, g (algebraMap (A ⧸ K) _ x) = algebraMap C (Localization.Away (ψ f)) (ψ x) :=
    fun x => IsLocalization.map_eq _ _
  have hginj : Function.Injective g :=
    IsLocalization.map_injective_of_injective _ _ _ hψ
  have hgsurj : Function.Surjective g := by
    intro z
    obtain ⟨c, ⟨_, m, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (ψ f)) z
    obtain ⟨a, n, h⟩ := hfrac c
    change ψ (f ^ n) * c = ψ a at h
    refine ⟨IsLocalization.mk' (Localization.Away f) a
      (⟨f ^ (n + m), n + m, rfl⟩ : Submonoid.powers f), ?_⟩
    rw [IsLocalization.eq_mk'_iff_mul_eq]
    have h1 := IsLocalization.mk'_spec (Localization.Away f) a
      (⟨f ^ (n + m), n + m, rfl⟩ : Submonoid.powers f)
    have h2 := congrArg g h1
    rw [map_mul, hg, hg] at h2
    change g _ * algebraMap C (Localization.Away (ψ f)) (ψ f ^ m) = algebraMap C _ c
    apply (IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away (ψ f))
      (ψ f) n).mul_right_cancel
    simp only [mul_assoc, ← map_pow, ← map_mul, ← pow_add]
    rw [add_comm m n, h2, ← h, mul_comm]
  have hquot : algDim (A ⧸ K) = algDim A := by
    rw [← algDim_localisation_away (k := k) hf,
      algDim_eq_of_ringEquiv (RingEquiv.ofBijective g ⟨hginj, hgsurj⟩),
      algDim_localisation_away (k := k) hψf, hdim]
  have hK : K = ⊥ := eq_bot_of_algDim_quotient_eq (k := k) (Ideal.IsPrime.ne_top (I := K) inferInstance) hquot
  exact (RingHom.injective_iff_ker_eq_bot φ.toRingHom).mpr hK

end GroupScheme

end AlgebraicGeometry
