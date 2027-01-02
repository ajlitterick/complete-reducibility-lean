/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Isotypic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RepresentationTheory.Basic

/-!
# Invariant forms on tensor products

* `invariant_form_unique`: Schur's lemma for invariant bilinear forms.
* `exists_form_eq_mul`: an invariant form on `U ⊗ W`, with `W` simple, is a product of forms on `U` and `W`.
* `preserves_forms_of_no_characters`: a group without nontrivial characters which preserves a product of two forms
  preserves both.
-/

open scoped TensorProduct

namespace ReductiveReps

variable {k U W : Type*} [Field k] [IsAlgClosed k] [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]

omit [IsAlgClosed k] in
/-- If `S` generates `End V`, then a nonzero `S`-stable subspace is all of `V`. -/
theorem eq_top_of_stable {V : Type*} [AddCommGroup V] [Module k V] (S : Set (Module.End k V))
    (hS : Algebra.adjoin k S = ⊤) (N : Submodule k V) (h : ∀ f ∈ S, ∀ v ∈ N, f v ∈ N)
    {v : V} (hv : v ∈ N) (hv0 : v ≠ 0) : N = ⊤ := by
  rw [eq_top_iff]; intro w _
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one k hv0
  have := stable_adjoin S N h (g.smulRight w) (hS ▸ Algebra.mem_top) v hv
  simpa [hg] using this

/-- **Schur's lemma for invariant forms**: if `S` generates `End W`, then a nonzero `S`-invariant form on `W` is
nondegenerate, and it is unique up to scalars. -/
theorem invariant_form_unique [FiniteDimensional k W] [Nontrivial W] (S : Set (Module.End k W))
    (hS : Algebra.adjoin k S = ⊤)
    (hSi : ∀ a ∈ S, Function.Surjective a) (β : LinearMap.BilinForm k W) (hβ : ∀ a ∈ S, ∀ w w', β (a w)
        (a w') = β w w') (h0 : β ≠ 0) :
    β.Nondegenerate ∧ ∀ β' : LinearMap.BilinForm k W, (∀ a ∈ S, ∀ w w', β' (a w) (a w') = β' w w') → ∃ c : k,
        β' = c • β := by
  have hl : ∀ w, (∀ w', β w w' = 0) → w = 0 := by
    intro w hw
    by_contra hne
    apply h0
    have : LinearMap.ker β = ⊤ := eq_top_of_stable S hS _ (by
      intro a ha v hv
      rw [LinearMap.mem_ker] at *
      ext w'
      obtain ⟨z, rfl⟩ := hSi a ha w'
      rw [hβ a ha, hv]; rfl) (v := w) (by rw [LinearMap.mem_ker]; ext w'; exact hw w') hne
    exact LinearMap.ker_eq_top.1 this
  have hker : LinearMap.ker β = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro w hw; exact hl w fun w' => by rw [LinearMap.mem_ker.1 hw]; rfl
  have hnd : β.Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot]; exact hker
  refine ⟨hnd, fun β' hβ' => ?_⟩
  have hbij : Function.Bijective β := ⟨LinearMap.ker_eq_bot.1 hker,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq (K := k) (V :=
      W)).symm).1 (LinearMap.ker_eq_bot.1 hker)⟩
  let D : W ≃ₗ[k] Module.Dual k W := LinearEquiv.ofBijective β hbij
  let φ : Module.End k W := D.symm.toLinearMap ∘ₗ β'
  have hφ : ∀ w w', β (φ w) w' = β' w w' := by
    intro w w'
    have : D (φ w) = β' w := D.apply_symm_apply _
    exact LinearMap.congr_fun this w'
  clear_value φ
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue φ
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have htop : Module.End.eigenspace φ c = ⊤ := eq_top_of_stable S hS _ (by
    intro a ha v hv
    rw [Module.End.mem_eigenspace_iff] at *
    have : φ (a v) - c • a v = 0 := by
      apply hl
      intro w'
      obtain ⟨z, rfl⟩ := hSi a ha w'
      have e1 : β (a (φ v)) (a z) = β' v z := by rw [hβ a ha, hφ]
      rw [hv, map_smul] at e1
      rw [map_sub, LinearMap.sub_apply, hφ, hβ' a ha, ← e1, sub_self]
    exact sub_eq_zero.1 this) hv.1 hv.2
  refine ⟨c, ?_⟩
  ext w w'
  have : φ w = c • w := Module.End.mem_eigenspace_iff.1 (htop ▸ Submodule.mem_top : w ∈ Module.End.eigenspace φ c)
  rw [← hφ, this, map_smul]; rfl

-- Preserve the original named hypotheses h2 and hε for callers. The proof uses
-- the symmetry identity directly, without splitting into the two signs.
set_option linter.unusedVariables false in
/-- Let `S` generate `End W`. A nondegenerate symmetric (`ε = 1`) or skew-symmetric (`ε = -1`) form on `U ⊗ W` which
is invariant under `1 ⊗ S` is a product of nondegenerate forms on `U` and `W`, each of them symmetric or
skew-symmetric. -/
theorem exists_form_eq_mul [FiniteDimensional k U] [FiniteDimensional k W] [Nontrivial U] [Nontrivial W] (h2 :
    (2 : k) ≠ 0)
    (S : Set (Module.End k W)) (hS : Algebra.adjoin k S = ⊤) (hSi : ∀ a ∈ S, Function.Surjective a)
    (b : LinearMap.BilinForm k (U ⊗[k] W)) (hnd : ∀ t, (∀ t', b t t' = 0) → t = 0)
    (hb : ∀ a ∈ S, ∀ t t', b (LinearMap.lTensor U a t) (LinearMap.lTensor U a t') = b t t') (ε : k)
        (hε : ε = 1 ∨ ε = -1)
    (hsym : ∀ t t', b t' t = ε * b t t') :
    ∃ (gE : LinearMap.BilinForm k U) (β : LinearMap.BilinForm k W) (ζ : k), (ζ = 1 ∨ ζ = -1) ∧ gE.Nondegenerate ∧
        β.Nondegenerate ∧
      (∀ w w', β w' w = ζ * β w w') ∧ (∀ u u', gE u' u = ε * ζ * gE u u') ∧ ∀ u u' w w', b (u ⊗ₜ w)
          (u' ⊗ₜ w') = gE u u' * β w w' := by
  let B : U → U → LinearMap.BilinForm k W := fun u u' => LinearMap.mk₂ k (fun w w' => b (u ⊗ₜ w) (u' ⊗ₜ w'))
    (by intros; simp [TensorProduct.tmul_add]) (by intros; simp) (by intros; simp [TensorProduct.tmul_add])
        (by intros; simp)
  have hB : ∀ u u' w w', B u u' w w' = b (u ⊗ₜ w) (u' ⊗ₜ w') := fun _ _ _ _ => rfl
  have hBi : ∀ u u', ∀ a ∈ S, ∀ w w', B u u' (a w) (a w') = B u u' w w' := by
    intro u u' a ha w w'
    have := hb a ha (u ⊗ₜ w) (u' ⊗ₜ w')
    simpa [hB] using this
  obtain ⟨w0, hw0⟩ := exists_ne (0 : W)
  have hex : ∀ u : U, u ≠ 0 → ∃ u', B u u' ≠ 0 := by
    intro u hu
    by_contra hcon
    push Not at hcon
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hu
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one k hw0
    have h0 : u ⊗ₜ[k] w0 = 0 := by
      apply hnd
      intro t'
      induction t' using TensorProduct.inductionOn with
      | tmul x y => rw [← hB, hcon]; rfl
      | add x y hx hy => rw [map_add, hx, hy, add_zero]
    have := congrArg (LinearMap.mul' k k ∘ₗ TensorProduct.map f g) h0
    simp [hf, hg] at this
  obtain ⟨u0, hu0⟩ := exists_ne (0 : U)
  obtain ⟨u1, hu1⟩ := hex u0 hu0
  obtain ⟨hβ, hsch⟩ := invariant_form_unique S hS hSi (B u0 u1) (hBi _ _) hu1
  obtain ⟨w1, w2, hw⟩ : ∃ w1 w2, B u0 u1 w1 w2 ≠ 0 := by
    by_contra hcon; push Not at hcon; apply hu1; ext w w'; exact hcon w w'
  let gE : LinearMap.BilinForm k U := LinearMap.mk₂ k (fun u u' => b (u ⊗ₜ w1) (u' ⊗ₜ w2) * (B u0 u1 w1 w2)⁻¹)
    (by intros; simp [TensorProduct.add_tmul, add_mul]) (by intros; simp only [← TensorProduct.smul_tmul', map_smul,
        LinearMap.smul_apply, smul_eq_mul, mul_assoc])
    (by intros; simp [TensorProduct.add_tmul, add_mul]) (by intros; simp only [← TensorProduct.smul_tmul', map_smul,
        smul_eq_mul, mul_assoc])
  have hγ : ∀ u u' w w', b (u ⊗ₜ w) (u' ⊗ₜ w') = gE u u' * B u0 u1 w w' := by
    intro u u' w w'
    obtain ⟨c, hc⟩ := hsch (B u u') (hBi u u')
    have hc' : ∀ w w', B u u' w w' = c * B u0 u1 w w' := fun w w' => LinearMap.congr_fun₂ hc w w'
    have e1 : gE u u' = c := by
      change B u u' w1 w2 * (B u0 u1 w1 w2)⁻¹ = c
      rw [hc', mul_assoc, mul_inv_cancel₀ hw, mul_one]
    rw [e1, ← hB, hc']
  obtain ⟨ζ, hζ⟩ := hsch (B u0 u1).flip (fun a ha w w' => hBi _ _ a ha w' w)
  have hζ' : ∀ w w', B u0 u1 w' w = ζ * B u0 u1 w w' := fun w w' => LinearMap.congr_fun₂ hζ w w'
  have hζζ : ζ * ζ = 1 := by
    have h3 := hζ' w1 w2
    have : (ζ * ζ - 1) * B u0 u1 w1 w2 = 0 := by
      have h4 := hζ' w2 w1
      linear_combination -h4 - ζ * h3
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hw)
  refine ⟨gE, B u0 u1, ζ, mul_self_eq_one_iff.1 hζζ, ?_, hβ, hζ', ?_, hγ⟩
  · rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    by_contra hne
    obtain ⟨u', hu'⟩ := hex u hne
    apply hu'
    ext w w'
    rw [hB, hγ, LinearMap.mem_ker.1 hu]; simp
  · intro u u'
    have h := hsym (u ⊗ₜ w1) (u' ⊗ₜ w2)
    have h' : gE u' u * (ζ * B u0 u1 w1 w2) = ε * (gE u u' * B u0 u1 w1 w2) := by
      rw [← hζ' w1 w2, ← hγ, ← hγ]; exact h
    have : (gE u' u - ε * ζ * gE u u') * B u0 u1 w1 w2 = 0 := by linear_combination ζ * h' -
        (gE u' u * B u0 u1 w1 w2) * hζζ
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hw)

-- Keep h2 for callers. The character argument itself is independent of the characteristic.
set_option linter.unusedVariables false in
omit [IsAlgClosed k] in
/-- If a group `G` without nontrivial characters preserves a product of two nondegenerate forms, it preserves both
forms. -/
theorem preserves_forms_of_no_characters {G : Type*} [Group G] {m d : ℕ} [Nonempty (Fin m)] [Nonempty (Fin d)]
    (φ : Representation k G (Fin m → k)) (ψ : Representation k G (Fin d → k)) (h2 : (2 : k) ≠ 0)
    (hχ : ∀ χ : G →* kˣ, χ = 1)
    (gE : LinearMap.BilinForm k (Fin m → k)) (β : LinearMap.BilinForm k (Fin d → k)) (hg : gE.Nondegenerate)
        (hβ : β.Nondegenerate)
    (hinv : ∀ g u u' w w', gE (φ g u) (φ g u') * β (ψ g w) (ψ g w') = gE u u' * β w w') :
    (∀ g v w, gE (φ g v) (φ g w) = gE v w) ∧ (∀ g v w, β (ψ g v) (ψ g w) = β v w) := by
  have nz : ∀ {l : ℕ} [Nonempty (Fin l)] (B : LinearMap.BilinForm k (Fin l → k)), B.Nondegenerate → ∃ a b,
      B a b ≠ 0 := by
    intro l _ B hB
    by_contra hcon; push Not at hcon
    obtain ⟨v, hv⟩ := exists_ne (0 : Fin l → k)
    exact hv (hB.1 v (hcon v))
  obtain ⟨u1, u2, hu⟩ := nz gE hg
  obtain ⟨w1, w2, hw⟩ := nz β hβ
  let r : G → k := fun g => gE (φ g u1) (φ g u2) * (gE u1 u2)⁻¹
  have hr : ∀ g w w', r g * β (ψ g w) (ψ g w') = β w w' := by
    intro g w w'
    have := hinv g u1 u2 w w'
    simp only [r]; field_simp; linear_combination this
  have hr0 : ∀ g, r g ≠ 0 := by
    intro g h; have := hr g w1 w2; rw [h, zero_mul] at this; exact hw this.symm
  have h1 : r 1 = 1 := by simp [r, hu]
  have hmul : ∀ g h, r (g * h) = r g * r h := by
    intro g h
    have e1 := hr (g * h) w1 w2
    rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp] at e1
    have e2 := hr g (ψ h w1) (ψ h w2)
    have e3 := hr h w1 w2
    have hne : β (ψ g (ψ h w1)) (ψ g (ψ h w2)) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at e1; exact hw e1.symm
    have : (r (g * h) - r g * r h) * β (ψ g (ψ h w1)) (ψ g (ψ h w2)) = 0 := by linear_combination e1 - e3 - r h * e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hne)
  let χ : G →* kˣ :=
    { toFun := fun g => Units.mk0 (r g) (hr0 g)
      map_one' := by ext; exact h1
      map_mul' := fun a b => by ext; exact hmul a b }
  have hr1 : ∀ g, r g = 1 := fun g => congrArg Units.val (DFunLike.congr_fun (hχ χ) g)
  have hB : ∀ g v w, β (ψ g v) (ψ g w) = β v w := fun g v w => by simpa [hr1] using hr g v w
  refine ⟨fun g v w => ?_, hB⟩
  have := hinv g v w w1 w2
  rw [hB] at this
  exact mul_right_cancel₀ hw this

end ReductiveReps
