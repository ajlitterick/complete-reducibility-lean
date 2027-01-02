/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Radical.UnipotentRadicalParabolic

/-! # Unipotent radicals under conjugation and reductivity of normal subgroups

Over an algebraically closed field, the unipotent radical commutes with
conjugation. Apply this to a reduced closed normal subgroup of a reductive
group to deduce its reductivity, with or without connectedness.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### Conjugating ideals -/

section ConjIdeals

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

omit [IsAlgClosed k] in
/-- `x ∈ g H g⁻¹` iff `g⁻¹ x g ∈ H`, for the ideal `comap conj_g K` of `g H g⁻¹`. -/
lemma killsIdeal_comap_conjAlgEquiv_iff (g x : WithConv (A →ₐ[k] k)) (K : Ideal A) :
    KillsIdeal k A (Ideal.comap (conjAlgEquiv g).toRingHom K) x ↔
      KillsIdeal k A K (g⁻¹ * x * g) := by
  have hcomp := comp_conjAlgEquiv_symm x g
  constructor
  · intro hx a ha
    have h1 := AlgHom.congr_fun hcomp a
    change x.ofConv ((conjAlgEquiv g).symm a) = (g⁻¹ * x * g).ofConv a at h1
    rw [← h1]
    exact hx _ (by
      change conjAlgEquiv g ((conjAlgEquiv g).symm a) ∈ K
      rwa [AlgEquiv.apply_symm_apply])
  · intro hx a ha
    have h1 := AlgHom.congr_fun hcomp (conjAlgEquiv g a)
    change x.ofConv ((conjAlgEquiv g).symm (conjAlgEquiv g a)) =
      (g⁻¹ * x * g).ofConv (conjAlgEquiv g a) at h1
    rw [AlgEquiv.symm_apply_apply] at h1
    rw [h1]
    exact hx _ ha

omit [IsAlgClosed k] in
/-- `x ∈ g⁻¹ H g` iff `g x g⁻¹ ∈ H`, for the ideal `comap conj_g⁻¹ K` of `g⁻¹ H g`. -/
lemma killsIdeal_comap_conjAlgEquiv_symm_iff (g x : WithConv (A →ₐ[k] k)) (K : Ideal A) :
    KillsIdeal k A (Ideal.comap (conjAlgEquiv g).symm.toRingHom K) x ↔
      KillsIdeal k A K (g * x * g⁻¹) := by
  have hcomp := comp_conjAlgEquiv x g
  constructor
  · intro hx a ha
    have h1 := AlgHom.congr_fun hcomp a
    change x.ofConv (conjAlgEquiv g a) = (g * x * g⁻¹).ofConv a at h1
    rw [← h1]
    exact hx _ (by
      change (conjAlgEquiv g).symm (conjAlgEquiv g a) ∈ K
      rwa [AlgEquiv.symm_apply_apply])
  · intro hx a ha
    have h1 := AlgHom.congr_fun hcomp ((conjAlgEquiv g).symm a)
    change x.ofConv (conjAlgEquiv g ((conjAlgEquiv g).symm a)) =
      (g * x * g⁻¹).ofConv ((conjAlgEquiv g).symm a) at h1
    rw [AlgEquiv.apply_symm_apply] at h1
    rw [h1]
    exact hx _ ha

omit [IsAlgClosed k] in
/-- The preimage of a Hopf ideal `K` under a bialgebra automorphism `τ` is a Hopf ideal, and
`A ⧸ τ⁻¹(K) ≅ A ⧸ K` as bialgebras. -/
lemma exists_comap_bialgEquiv (τ : A ≃ₐc[k] A) (f : A →+* A) (hf : ∀ a, f a = τ a)
    (K : Ideal A) [K.IsHopfIdeal k] :
    ∃ _ : (Ideal.comap f K).IsHopfIdeal k, Nonempty ((A ⧸ Ideal.comap f K) ≃ₐc[k] (A ⧸ K)) := by
  let φ : A →ₐc[k] (A ⧸ K) := (Bialgebra.Quotient.mkBialgHom K).comp τ.toBialgHom
  have hφ : ∀ a, φ a = 0 ↔ a ∈ Ideal.comap f K := fun a => by
    rw [Ideal.mem_comap, hf]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hker : RingHom.ker φ.toAlgHom.toRingHom = Ideal.comap f K := by
    ext a; exact hφ a
  have hH : (Ideal.comap f K).IsHopfIdeal k := hker ▸ isHopfIdeal_ker_bialgHom φ
  exact ⟨hH, ⟨quotBialgEquivOfSurjective _ φ
    (Ideal.Quotient.mk_surjective.comp τ.surjective) hφ⟩⟩

omit [IsAlgClosed k] in
/-- Preimages under a ring automorphism commute with `⊔`. -/
lemma comap_conjAlgEquiv_sup (g : WithConv (A →ₐ[k] k)) (X Y : Ideal A) :
    Ideal.comap (conjAlgEquiv g).toRingHom (X ⊔ Y) =
      Ideal.comap (conjAlgEquiv g).toRingHom X ⊔ Ideal.comap (conjAlgEquiv g).toRingHom Y := by
  have h : ∀ Z : Ideal A, Ideal.comap (conjAlgEquiv g).toRingHom Z =
      Ideal.map ((conjAlgEquiv g).toRingEquiv.symm : A →+* A) Z :=
    fun Z => (Ideal.map_symm (conjAlgEquiv g).toRingEquiv).symm
  rw [h, h, h, Ideal.map_sup]

end ConjIdeals

/-! ### Unipotent radicals of conjugate subgroups -/

section UnipotentRadical

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]

lemma conjBialgEquiv_apply' (g : WithConv (A →ₐ[k] k)) (a : A) :
    conjBialgEquiv g a = conjAlgEquiv g a := rfl

lemma conjBialgEquiv_symm_apply' (g : WithConv (A →ₐ[k] k)) (a : A) :
    (conjBialgEquiv g).symm a = (conjAlgEquiv g).symm a := rfl

omit [_root_.IsReduced A] [Algebra.FiniteType k A] in
/-- `unipotentRadicalIdealOf` depends only on the ideal. -/
lemma unipotentRadicalIdealOf_congr {S₁ S₂ : Ideal A} [S₁.IsHopfIdeal k] [S₂.IsHopfIdeal k]
    (h : S₁ = S₂) :
    unipotentRadicalIdealOf (k := k) S₁ = unipotentRadicalIdealOf (k := k) S₂ := by
  subst h; rfl

/-- **`R_u(g H g⁻¹) = g R_u(H) g⁻¹`**: the unipotent radical of the conjugate
`Spec (A ⧸ comap conj_g S)` of `H = Spec (A ⧸ S)` is the conjugate of `R_u(H)`. -/
theorem unipotentRadicalIdealOf_comap_conjAlgEquiv (g : WithConv (A →ₐ[k] k)) (S : Ideal A)
    [S.IsHopfIdeal k] [_root_.IsReduced (A ⧸ S)]
    [(Ideal.comap (conjAlgEquiv g).toRingHom S).IsHopfIdeal k]
    [_root_.IsReduced (A ⧸ Ideal.comap (conjAlgEquiv g).toRingHom S)] :
    unipotentRadicalIdealOf (k := k) (Ideal.comap (conjAlgEquiv g).toRingHom S) =
      Ideal.comap (conjAlgEquiv g).toRingHom (unipotentRadicalIdealOf (k := k) S) := by
  set σ := conjAlgEquiv g with hσ
  set S' := Ideal.comap σ.toRingHom S with hS'
  set R := unipotentRadicalIdealOf (k := k) S with hR
  have _ : IsDomain (A ⧸ R) := isDomain_quotient_unipotentRadicalIdealOf S
  apply le_antisymm
  · obtain ⟨hH, ⟨e⟩⟩ := exists_comap_bialgEquiv (conjBialgEquiv g) σ.toRingHom
      (fun a => (conjBialgEquiv_apply' g a).symm) R
    have _ : IsDomain (A ⧸ Ideal.comap σ.toRingHom R) := isDomain_of_bialgEquiv e
    refine unipotentRadicalIdealOf_le (Ideal.comap_mono (le_unipotentRadicalIdealOf S))
      (isUnipotent_of_bialgEquiv e (isUnipotent_unipotentRadicalIdealOf S)) ?_
    intro h x hh hx
    rw [killsIdeal_comap_conjAlgEquiv_iff] at hh hx ⊢
    have := killsIdeal_unipotentRadicalIdealOf_conj S hh hx
    have e1 : g⁻¹ * (h * x * h⁻¹) * g = g⁻¹ * h * g * (g⁻¹ * x * g) * (g⁻¹ * h * g)⁻¹ := by group
    rwa [e1]
  · set R' := unipotentRadicalIdealOf (k := k) S'
    have _ : IsDomain (A ⧸ R') := isDomain_quotient_unipotentRadicalIdealOf S'
    obtain ⟨hH, ⟨e⟩⟩ := exists_comap_bialgEquiv (conjBialgEquiv g).symm σ.symm.toRingHom
      (fun a => (conjBialgEquiv_symm_apply' g a).symm) R'
    have _ : IsDomain (A ⧸ Ideal.comap σ.symm.toRingHom R') := isDomain_of_bialgEquiv e
    have hST : S ≤ Ideal.comap σ.symm.toRingHom R' := fun a ha =>
      le_unipotentRadicalIdealOf S' (by
        change σ (σ.symm a) ∈ S
        rwa [AlgEquiv.apply_symm_apply])
    have hU : IsUnipotent k (Spec[k] (A ⧸ Ideal.comap σ.symm.toRingHom R')) :=
      isUnipotent_of_bialgEquiv e (isUnipotent_unipotentRadicalIdealOf S')
    have hN : ∀ h x : WithConv (A →ₐ[k] k), KillsIdeal k A S h →
        KillsIdeal k A (Ideal.comap σ.symm.toRingHom R') x →
        KillsIdeal k A (Ideal.comap σ.symm.toRingHom R') (h * x * h⁻¹) := by
        intro h x hh hx
        rw [killsIdeal_comap_conjAlgEquiv_symm_iff] at hx ⊢
        have hh' : KillsIdeal k A S' (g * h * g⁻¹) := by
          rw [hS', killsIdeal_comap_conjAlgEquiv_iff]
          have e1 : g⁻¹ * (g * h * g⁻¹) * g = h := by group
          rwa [e1]
        have := killsIdeal_unipotentRadicalIdealOf_conj S' hh' hx
        have e1 : g * (h * x * h⁻¹) * g⁻¹ = g * h * g⁻¹ * (g * x * g⁻¹) * (g * h * g⁻¹)⁻¹ := by
          group
        rwa [e1]
    have hle := unipotentRadicalIdealOf_le hST hU hN
    intro a ha
    have h1 := hle ha
    change σ.symm (σ a) ∈ R' at h1
    rwa [AlgEquiv.symm_apply_apply] at h1

end UnipotentRadical

/-! ### Normal subgroups -/

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- **A reduced closed subgroup `K` normalised by a reductive closed subgroup `J ≥ K` is reductive.** Neither group need be connected
(for connected ones see `isReductive_of_normalised`). -/
theorem isReductive_of_forall_conj_mem [_root_.IsReduced A] (J K : Ideal A) [J.IsHopfIdeal k] [K.IsHopfIdeal k]
    [_root_.IsReduced (A ⧸ J)] [_root_.IsReduced (A ⧸ K)] (hJK : J ≤ K) (hJ : IsReductive k (Spec[k] (A ⧸ J)))
    (hnorm : ∀ h ∈ killSubgroup (k := k) J, ∀ x ∈ killSubgroup (k := k) K, h * x * h⁻¹ ∈ killSubgroup (k := k) K) :
    IsReductive k (Spec[k] (A ⧸ K)) := by
  set R := unipotentRadicalIdealOf (k := k) K with hR
  have hRdom : IsDomain (A ⧸ R) := isDomain_quotient_unipotentRadicalIdealOf K
  have hN : ∀ h x : WithConv (A →ₐ[k] k), KillsIdeal k A J h → KillsIdeal k A R x → KillsIdeal k A R (h * x * h⁻¹) := by
    intro h x hh hx
    have hval : ∀ (y : WithConv (A →ₐ[k] k)) (a : A), y.ofConv (conjAlgEquiv h a) = (h * y * h⁻¹).ofConv a := fun y a =>
      AlgHom.congr_fun (comp_conjAlgEquiv y h) a
    have hle : K ≤ Ideal.comap (conjAlgEquiv h).toRingHom K := by
      intro a ha
      have h1 : conjAlgEquiv h a ∈ vanishingIdeal k A (killSubgroup (k := k) K) :=
        (mem_vanishingIdeal_iff k A _ _).mpr fun y hy => by
          rw [hval]
          exact (mem_killSubgroup_iff K _).mp (hnorm h ((mem_killSubgroup_iff J h).mpr hh) y hy) a ha
      rw [vanishingIdeal_killSubgroup] at h1
      exact h1
    have hge : Ideal.comap (conjAlgEquiv h).toRingHom K ≤ K := by
      intro a ha
      have h1 : a ∈ vanishingIdeal k A (killSubgroup (k := k) K) :=
        (mem_vanishingIdeal_iff k A _ _).mpr fun y hy => by
          have h2 := hnorm h⁻¹ (inv_mem ((mem_killSubgroup_iff J h).mpr hh)) y hy
          have h3 := (mem_killSubgroup_iff K _).mp h2 _ (show conjAlgEquiv h a ∈ K from ha)
          rw [hval] at h3
          have e : h * (h⁻¹ * y * h⁻¹⁻¹) * h⁻¹ = y := by group
          rwa [e] at h3
      rwa [vanishingIdeal_killSubgroup] at h1
    have heq : Ideal.comap (conjAlgEquiv h).toRingHom K = K := le_antisymm hge hle
    have hi : (Ideal.comap (conjAlgEquiv h).toRingHom K).IsHopfIdeal k := by rw [heq]; infer_instance
    have hrd : _root_.IsReduced (A ⧸ Ideal.comap (conjAlgEquiv h).toRingHom K) := by rw [heq]; infer_instance
    have hc := unipotentRadicalIdealOf_comap_conjAlgEquiv (k := k) h K
    rw [unipotentRadicalIdealOf_congr (k := k) heq] at hc
    intro a ha
    rw [← hval]
    exact hx _ (hc.le ha)
  have hle := unipotentRadicalIdealOf_le (hJK.trans (le_unipotentRadicalIdealOf K))
    (isUnipotent_unipotentRadicalIdealOf (k := k) K) hN
  rw [(isReductive_iff_unipotentRadicalIdealOf_eq (k := k) J).mp hJ] at hle
  exact (isReductive_iff_unipotentRadicalIdealOf_eq (k := k) K).mpr
    (le_antisymm (fun a ha => killsIdeal_one (k := k) R a ha) hle)

variable [IsDomain A]

/-- **A connected normal subgroup of a connected reductive group is reductive**, for closed
subgroups `K = Spec (A ⧸ K) ≤ J = Spec (A ⧸ J)` of `G = Spec A`. -/
theorem isReductive_of_normalised (J K : Ideal A) [J.IsHopfIdeal k] [K.IsHopfIdeal k]
    [IsDomain (A ⧸ J)] [IsDomain (A ⧸ K)] (hJK : J ≤ K)
    (hJ : IsReductive k (Spec[k] (A ⧸ J)))
    (hnorm : ∀ h ∈ killSubgroup (k := k) J, ∀ x ∈ killSubgroup (k := k) K,
      h * x * h⁻¹ ∈ killSubgroup (k := k) K) :
    IsReductive k (Spec[k] (A ⧸ K)) :=
  isReductive_of_forall_conj_mem J K hJK hJ hnorm

end AlgebraicGeometry.GroupScheme
