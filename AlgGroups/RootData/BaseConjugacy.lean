/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.HerpelLemma

/-!
# Any two bases of a root datum are conjugate under the Weyl group

Bourbaki, Lie VI §1.5, Theorem 2 / Humphreys, *Introduction to Lie algebras*, 10.3.  `P` is a finite
reduced root datum and `b`, `b₀` are bases of `P`.

* `RootPairing.Base.exists_weyl_mem_support`: some `w ∈ W` maps the simple roots of `b` into those
  of `b₀`.
* `RootPairing.Base.exists_weyl_perm`: for indexings `e : κ ≃ b.support`, `e₀ : κ ≃ b₀.support` there
  are `w ∈ W` and a permutation `σ` of `κ` with `w α_{e s} = α_{e₀ (σ s)}`; hence the two Cartan
  matrices agree up to `σ`.
-/

open AlgebraicGeometry.GroupScheme

namespace RootPairing.Base

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
variable {P : RootDatum ι X Y} [P.IsReduced]

omit [P.IsReduced] in
/-- The height with respect to `b`, as a functional on the root lattice. -/
lemma exists_dualQ_eq_height (b : P.Base) :
    ∃ f : RootDualQ P, ∀ α, f (P.rootSpanMem ℤ α) = (b.height α : ℚ) := by
  classical
  refine ⟨b.toWeightBasisInt.constr ℤ fun _ => (1 : ℚ), fun α => ?_⟩
  have hx : P.rootSpanMem ℤ α =
      ∑ j : b.support, rootCoeff b α j • b.toWeightBasisInt j := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [SetLike.val_smul, RootPairing.Base.coe_toWeightBasisInt_apply]
    exact root_eq_sum_rootCoeff b α
  rw [hx, map_sum, height_eq_sum_rootCoeff]
  simp

/-- **Bases are Weyl conjugate**: some `w ∈ W` maps the simple roots of `b` into those of `b₀`. -/
theorem exists_weyl_mem_support (b b₀ : P.Base) :
    ∃ w : P.weylGroup, ∀ i ∈ b.support, w.1.indexEquiv i ∈ b₀.support := by
  classical
  obtain ⟨f, hf⟩ := exists_dualQ_eq_height b
  obtain ⟨w, hw⟩ := exists_weyl_dominant_dualQ b₀ f
  refine ⟨w, fun i hi => ?_⟩
  have hinv : ∀ α, w⁻¹.1.indexEquiv (w.1.indexEquiv α) = α := fun α =>
    congrArg (fun g : P.weylGroup => g.1.indexEquiv α) (inv_mul_cancel w)
  set β := w.1.indexEquiv i with hβ
  let h : b₀.support → ℤ := fun j => b.height (w⁻¹.1.indexEquiv j.1)
  have hg : ∀ j : b₀.support, weylActDualQ w f (P.rootSpanMem ℤ j.1) = (h j : ℚ) := fun j => by
    rw [weylActDualQ_apply_root, hf]
  have hh : ∀ j, 1 ≤ h j := fun j => by
    have h1 : 0 ≤ h j := by have := hw j; rw [hg] at this; exact_mod_cast this
    have h2 : h j ≠ 0 := b.height_ne_zero _
    omega
  have hsum : ∑ j : b₀.support, rootCoeff b₀ β j * h j = 1 := by
    have hx : P.rootSpanMem ℤ β = ∑ j : b₀.support, rootCoeff b₀ β j • P.rootSpanMem ℤ j.1 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact root_eq_sum_rootCoeff b₀ β
    have h1 : weylActDualQ w f (P.rootSpanMem ℤ β) = 1 := by
      rw [weylActDualQ_apply_root, hf, hβ, hinv, b.height_one_of_mem_support hi, Int.cast_one]
    rw [hx, map_sum] at h1
    have h2 : ∑ j : b₀.support, ((rootCoeff b₀ β j * h j : ℤ) : ℚ) = 1 := by
      rw [← h1]
      exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, hg, zsmul_eq_mul, Int.cast_mul]
    exact_mod_cast h2
  have hc : ∀ j, 0 ≤ rootCoeff b₀ β j := by
    let _ := P.indexNeg
    rcases RootPairing.Base.IsPos.or_neg b₀ β with hp | hn
    · exact rootCoeff_nonneg_of_isPos b₀ hp
    · exfalso
      have h1 : ∀ j, rootCoeff b₀ β j ≤ 0 := fun j => by
        have := rootCoeff_nonneg_of_isPos b₀ hn j
        rw [show -β = P.reflectionPerm β β from rfl, rootCoeff_neg] at this
        omega
      have h2 : ∑ j : b₀.support, rootCoeff b₀ β j * h j ≤ 0 :=
        Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (h1 j) (by have := hh j; omega)
      omega
  obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, rootCoeff b₀ β j * h j ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
  have hj1 : 1 ≤ rootCoeff b₀ β j := by
    have := hc j
    have : rootCoeff b₀ β j ≠ 0 := fun h0 => hj (by rw [h0, zero_mul])
    omega
  have hterm : ∀ l, 0 ≤ rootCoeff b₀ β l * h l := fun l =>
    mul_nonneg (hc l) (by have := hh l; omega)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum
  have hrest : 0 ≤ ∑ l ∈ Finset.univ.erase j, rootCoeff b₀ β l * h l :=
    Finset.sum_nonneg fun l _ => hterm l
  have hjj : 1 ≤ rootCoeff b₀ β j * h j := by nlinarith [hh j]
  have hrest0 : ∑ l ∈ Finset.univ.erase j, rootCoeff b₀ β l * h l = 0 := by omega
  have hj2 : rootCoeff b₀ β j = 1 := by nlinarith [hh j]
  have hl : ∀ l, l ≠ j → rootCoeff b₀ β l = 0 := fun l hlj => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hterm l).1 hrest0 l
      (Finset.mem_erase.2 ⟨hlj, Finset.mem_univ _⟩)
    exact (mul_eq_zero.1 this).resolve_right (by have := hh l; omega)
  have hroot : P.root β = P.root j.1 := by
    rw [root_eq_sum_rootCoeff b₀ β, Finset.sum_eq_single j (fun l _ h => by rw [hl l h, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), hj2, one_smul]
  rw [P.root.injective hroot]
  exact j.2

/-- **Indexed bases are Weyl conjugate up to a permutation of the nodes**, and the permutation
relates the Cartan matrices. -/
theorem exists_weyl_perm (b b₀ : P.Base) {κ : Type*} [Finite κ] (e : κ ≃ b.support)
    (e₀ : κ ≃ b₀.support) :
    ∃ (w : P.weylGroup) (σ : Equiv.Perm κ), (∀ s, w.1.indexEquiv (e s) = e₀ (σ s)) ∧
      ∀ s t, P.pairing (e s) (e t) = P.pairing (e₀ (σ s)) (e₀ (σ t)) := by
  obtain ⟨w, hw⟩ := exists_weyl_mem_support b b₀
  let τ : κ → κ := fun s => e₀.symm ⟨_, hw _ (e s).2⟩
  have hτ : ∀ s, w.1.indexEquiv (e s) = e₀ (τ s) := fun s => by simp [τ]
  have hinj : Function.Injective τ := fun s t h =>
    e.injective (Subtype.ext (w.1.indexEquiv.injective (by rw [hτ, hτ, h])))
  refine ⟨w, Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj), hτ, fun s t => ?_⟩
  rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, ← hτ, ← hτ]
  exact (RootPairing.Hom.pairing w.1.toHom).symm

end RootPairing.Base
