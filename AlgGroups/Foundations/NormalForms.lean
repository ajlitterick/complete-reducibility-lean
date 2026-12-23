/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.ClassicalForms
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Normal forms of alternating and quadratic forms, and generation by symplectic transvections

Let `V` be a finite-dimensional vector space over a field `k`.

* `exists_linearEquiv_ωStd`: a nondegenerate alternating form on `V` is isometric to the standard form
  `ωStd` on `k^{m ⊕ m}`; in particular `dim V = 2m`.
* `exists_linearEquiv_qD_or_qB`: if `k` is algebraically closed, a nonsingular quadratic form on `V` is
  isometric to `qD` on `k^{m ⊕ m}` (if `dim V = 2m`) or to `qB` on `k^{1 + m ⊕ m}` (if
  `dim V = 2m + 1`). This holds in every characteristic.
* `mem_closure_transvections_of_isometry`: every isometry of a nondegenerate alternating form is a
  product of symplectic transvections `x ↦ x + c ω(u, x) u`.

All three are proved by splitting off a hyperbolic plane.
-/

open Module QuadraticMap

namespace ClassicalForms

variable {k : Type*} [Field k]

section Split

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The orthogonal complement of `{v, w}` for a bilinear form `B`. -/
def perpPair (B : LinearMap.BilinForm k V) (v w : V) : Submodule k V :=
  LinearMap.ker ((B v).prod (B w))

lemma mem_perpPair {B : LinearMap.BilinForm k V} {v w x : V} :
    x ∈ perpPair B v w ↔ B v x = 0 ∧ B w x = 0 := by
  simp [perpPair, LinearMap.mem_ker]

/-- Splitting off a hyperbolic plane drops the dimension by `2`. -/
lemma finrank_perpPair [FiniteDimensional k V] {B : LinearMap.BilinForm k V} {v w : V}
    (hvv : B v v = 0) (hww : B w w = 0) (hvw : B v w ≠ 0) (hwv : B w v ≠ 0) :
    finrank k (perpPair B v w) + 2 = finrank k V := by
  have hsurj : Function.Surjective ((B v).prod (B w)) := by
    rintro ⟨a, b⟩
    refine ⟨(a * (B v w)⁻¹) • w + (b * (B w v)⁻¹) • v, ?_⟩
    simp [hvv, hww, hvw, hwv]
  have h := LinearMap.finrank_range_add_finrank_ker ((B v).prod (B w))
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_prod, finrank_self] at h
  rw [perpPair]; omega

/-- The decomposition of a vector along a hyperbolic pair. -/
lemma exists_eq_add_perpPair {B : LinearMap.BilinForm k V} {v w : V}
    (hvv : B v v = 0) (hww : B w w = 0) (hvw : B v w ≠ 0) (hwv : B w v ≠ 0) (x : V) :
    ∃ (a b : k), ∃ y ∈ perpPair B v w, x = a • v + b • w + y := by
  refine ⟨B w x * (B w v)⁻¹, B v x * (B v w)⁻¹,
    x - ((B w x * (B w v)⁻¹) • v + (B v x * (B v w)⁻¹) • w), ?_, by abel⟩
  rw [mem_perpPair]
  simp [hvv, hww, hvw, hwv]

end Split

section Alternating

variable {V : Type*} [AddCommGroup V] [Module k V]

private lemma alt_swap {ω : LinearMap.BilinForm k V} (hω : ω.IsAlt) (x y : V) :
    ω x y = -ω y x := (LinearMap.IsAlt.neg hω y x).symm

lemma ωStd_apply_sum (m : ℕ) (x y : (Fin m ⊕ Fin m) → k) :
    ωStd (Fin m) k x y = ∑ i, (x (Sum.inr i) * y (Sum.inl i) - x (Sum.inl i) * y (Sum.inr i)) := by
  rw [ωStd_apply, Matrix.J, ← Sum.elim_comp_inl_inr y, Matrix.fromBlocks_mulVec]
  simp [dotProduct, Matrix.neg_mulVec, Finset.sum_sub_distrib]
  ring

lemma ωStd_separating (m : ℕ) {x : (Fin m ⊕ Fin m) → k} (h : ∀ y, ωStd (Fin m) k x y = 0) :
    x = 0 := by
  classical
  funext a
  rcases a with i | i
  · have := h (Pi.single (Sum.inr i) 1)
    simpa [ωStd_apply_sum, Pi.single_apply] using this
  · have := h (Pi.single (Sum.inl i) 1)
    simpa [ωStd_apply_sum, Pi.single_apply] using this

/-- The complement of a hyperbolic pair is again nondegenerate. -/
lemma separating_perpPair {B : LinearMap.BilinForm k V} (hsym : ∀ x y, B x y = 0 → B y x = 0)
    (hB : ∀ x, (∀ y, B x y = 0) → x = 0) {v w : V}
    (hvv : B v v = 0) (hww : B w w = 0) (hvw : B v w ≠ 0) (hwv : B w v ≠ 0) {x : V}
    (hx : x ∈ perpPair B v w) (h : ∀ y ∈ perpPair B v w, B x y = 0) : x = 0 := by
  refine hB x fun y => ?_
  obtain ⟨a, b, z, hz, rfl⟩ := exists_eq_add_perpPair hvv hww hvw hwv y
  obtain ⟨h1, h2⟩ := mem_perpPair.1 hx
  simp [hsym _ _ h1, hsym _ _ h2, h z hz]

private lemma exists_linearMap_ωStd (N : ℕ) : ∀ {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ω : LinearMap.BilinForm k V), finrank k V = N → ω.IsAlt →
    (∀ x, (∀ y, ω x y = 0) → x = 0) →
    ∃ m, finrank k V = 2 * m ∧ ∃ f : ((Fin m ⊕ Fin m) → k) →ₗ[k] V,
      ∀ x y, ω (f x) (f y) = ωStd (Fin m) k x y := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro V _ _ _ ω hN hω hnd
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · exact ⟨0, by omega, 0, fun x y => by simp [ωStd_apply_sum]⟩
  have : Nontrivial V := Module.finrank_pos_iff.1 (hN ▸ hpos)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨w', hw'⟩ : ∃ w, ω v w ≠ 0 := by
    by_contra h; push Not at h; exact hv (hnd v h)
  set w := (-(ω v w')⁻¹) • w' with hwdef
  have hvw : ω v w = -1 := by simp [hwdef, hw']
  have hwv : ω w v = 1 := by rw [alt_swap hω, hvw, neg_neg]
  have hvv : ω v v = 0 := hω v
  have hww : ω w w = 0 := hω w
  have hvw0 : ω v w ≠ 0 := by rw [hvw]; simp
  have hwv0 : ω w v ≠ 0 := by rw [hwv]; simp
  have hdim := finrank_perpPair hvv hww hvw0 hwv0
  set W := perpPair ω v w
  let ωW : LinearMap.BilinForm k W := ω.compl₁₂ W.subtype W.subtype
  have hωW : ∀ x y : W, ωW x y = ω x y := fun _ _ => rfl
  obtain ⟨m, hm, f, hf⟩ := ih (finrank k W) (by omega) ωW rfl (fun x => hω x) (fun x hx =>
    Subtype.ext (separating_perpPair (fun a b h => by rw [alt_swap hω, h, neg_zero]) hnd hvv hww hvw0
      hwv0 x.2 fun y hy => hx ⟨y, hy⟩))
  let r : ((Fin (m + 1) ⊕ Fin (m + 1)) → k) →ₗ[k] ((Fin m ⊕ Fin m) → k) :=
    LinearMap.funLeft k k (Sum.map Fin.succ Fin.succ)
  refine ⟨m + 1, by omega, (LinearMap.proj (Sum.inl 0)).smulRight v +
    (LinearMap.proj (Sum.inr 0)).smulRight w + W.subtype ∘ₗ f ∘ₗ r, fun x y => ?_⟩
  have h1 : ∀ z : W, ω v z = 0 := fun z => (mem_perpPair.1 z.2).1
  have h2 : ∀ z : W, ω w z = 0 := fun z => (mem_perpPair.1 z.2).2
  have h3 : ∀ z : W, ω z v = 0 := fun z => by rw [alt_swap hω, h1, neg_zero]
  have h4 : ∀ z : W, ω z w = 0 := fun z => by rw [alt_swap hω, h2, neg_zero]
  have h5 : ω (f (r x)) (f (r y)) = ωStd (Fin m) k (r x) (r y) := hf _ _
  rw [ωStd_apply_sum] at h5 ⊢
  rw [Fin.sum_univ_succ]
  simp only [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    LinearMap.comp_apply, Submodule.subtype_apply, map_add, map_smul, LinearMap.smul_apply,
    smul_eq_mul, hvv, hww, hvw, hwv, h1, h2, h3, h4, h5]
  simp only [r, LinearMap.funLeft_apply, Sum.map_inl, Sum.map_inr]
  ring

/-- **Normal form of alternating forms.** A nondegenerate alternating form on a finite-dimensional
space is isometric to the standard form `ωStd` on `k^{m ⊕ m}`. -/
theorem exists_linearEquiv_ωStd [FiniteDimensional k V] {ω : LinearMap.BilinForm k V}
    (hω : ω.IsAlt) (hnd : ∀ x, (∀ y, ω x y = 0) → x = 0) :
    ∃ m, finrank k V = 2 * m ∧ ∃ e : ((Fin m ⊕ Fin m) → k) ≃ₗ[k] V,
      ∀ x y, ω (e x) (e y) = ωStd (Fin m) k x y := by
  obtain ⟨m, hm, f, hf⟩ := exists_linearMap_ωStd _ ω rfl hω hnd
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact ωStd_separating m fun y => by rw [← hf, hx]; simp
  have hd : finrank k ((Fin m ⊕ Fin m) → k) = finrank k V := by
    rw [hm, finrank_fintype_fun_eq_card]; simp; omega
  exact ⟨m, hm, LinearEquiv.ofInjectiveOfFinrankEq f hinj hd, fun x y => hf x y⟩

end Alternating

section Quadratic

variable [IsAlgClosed k] {V : Type*} [AddCommGroup V] [Module k V]

/-- Over an algebraically closed field, a quadratic form in at least two variables has a nontrivial
zero. -/
lemma exists_singular_vector (Q : QuadraticForm k V) (h : 2 ≤ finrank k V) :
    ∃ v ≠ 0, Q v = 0 := by
  obtain ⟨x, y, hxy⟩ : ∃ x y : V, LinearIndependent k ![x, y] := by
    obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank h
    exact ⟨f 0, f 1, by convert hf using 1; ext i; fin_cases i <;> rfl⟩
  have hy : y ≠ 0 := hxy.ne_zero 1
  by_cases hQy : Q y = 0
  · exact ⟨y, hy, hQy⟩
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root
    (Polynomial.C (Q y) * Polynomial.X ^ 2 + Polynomial.C (polar Q x y) * Polynomial.X +
      Polynomial.C (Q x)) (by rw [Polynomial.degree_quadratic hQy]; decide)
  refine ⟨x + t • y, fun h0 => ?_, ?_⟩
  · have := LinearIndependent.pair_iff.1 hxy 1 t (by simpa using h0)
    exact one_ne_zero this.1
  · rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.polar_smul_right]
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at ht
    simp only [smul_eq_mul]
    linear_combination ht

private lemma exists_linearMap_qD_or_qB (N : ℕ) : ∀ {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (Q : QuadraticForm k V), finrank k V = N → Q.IsNonsingular →
    ∃ m, (finrank k V = 2 * m ∧ ∃ f : ((Fin m ⊕ Fin m) → k) →ₗ[k] V,
        ∀ x, Q (f x) = qD (Fin m) k x) ∨
      (finrank k V = 2 * m + 1 ∧ ∃ f : (Option (Fin m ⊕ Fin m) → k) →ₗ[k] V,
        ∀ x, Q (f x) = qB (Fin m) k x) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro V _ _ _ Q hN hQ
  rcases Nat.lt_or_ge N 2 with hlt | hge
  · interval_cases N
    · exact ⟨0, Or.inl ⟨by omega, 0, fun x => by simp [qD_apply]⟩⟩
    · refine ⟨0, Or.inr ⟨by omega, ?_⟩⟩
      obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1 hN
      have hQv : Q v ≠ 0 := fun h0 => hv (hQ v h0 (by
        ext y
        obtain ⟨c, rfl⟩ := hspan y
        rw [polarBilin_apply_apply, polar_smul_right, polar_self, h0]; simp))
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (Q v)⁻¹ (n := 2) (by norm_num)
      refine ⟨(LinearMap.proj none).smulRight (s • v), fun x => ?_⟩
      rw [LinearMap.smulRight_apply, QuadraticMap.map_smul, QuadraticMap.map_smul, qB_apply]
      simp only [LinearMap.proj_apply, smul_eq_mul, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      have : s * s * Q v = 1 := by rw [← pow_two, hs, inv_mul_cancel₀ hQv]
      linear_combination (x none) ^ 2 * this
  · obtain ⟨v, hv, hQv⟩ := exists_singular_vector Q (hN ▸ hge)
    obtain ⟨w₁, hw₁⟩ : ∃ w, polar Q v w ≠ 0 := by
      by_contra h; push Not at h
      exact hv (hQ v hQv (by ext y; simpa using h y))
    obtain ⟨w₂, h12⟩ : ∃ w₂, polar Q v w₂ = 1 :=
      ⟨(polar Q v w₁)⁻¹ • w₁, by rw [polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hw₁]⟩
    obtain ⟨w, hw⟩ : ∃ w, w = w₂ + (-Q w₂) • v := ⟨_, rfl⟩
    have hQw : Q w = 0 := by
      rw [hw, QuadraticMap.map_add Q, QuadraticMap.map_smul, polar_smul_right, polar_comm, h12, hQv]
      simp
    have hpvv : polar Q v v = 0 := by rw [polar_self, hQv]; simp
    have hpww : polar Q w w = 0 := by rw [polar_self, hQw]; simp
    have hpvw : polar Q v w = 1 := by rw [hw, polar_add_right, polar_smul_right, h12, hpvv]; simp
    have hpwv : polar Q w v = 1 := by rw [polar_comm, hpvw]
    set B := Q.polarBilin with hB
    have hBp : ∀ x y, B x y = polar Q x y := fun _ _ => rfl
    have e1 : B v v = 0 := hpvv
    have e2 : B w w = 0 := hpww
    have e3 : B v w ≠ 0 := by rw [hBp, hpvw]; exact one_ne_zero
    have e4 : B w v ≠ 0 := by rw [hBp, hpwv]; exact one_ne_zero
    have hdim := finrank_perpPair e1 e2 e3 e4
    set W := perpPair B v w
    have h1 : ∀ z : W, polar Q v z = 0 := fun z => (mem_perpPair.1 z.2).1
    have h2 : ∀ z : W, polar Q w z = 0 := fun z => (mem_perpPair.1 z.2).2
    let QW : QuadraticForm k W := Q.comp W.subtype
    have hQW : QW.IsNonsingular := by
      intro x hx hpx
      have hx' : B x = 0 := by
        ext y
        obtain ⟨a, b, z, hz, rfl⟩ := exists_eq_add_perpPair e1 e2 e3 e4 y
        have h3 : B x z = 0 := LinearMap.congr_fun hpx ⟨z, hz⟩
        have h4 : B x v = 0 := by rw [hBp, polar_comm]; exact h1 x
        have h5 : B x w = 0 := by rw [hBp, polar_comm]; exact h2 x
        simp [h3, h4, h5]
      exact Subtype.ext (hQ x hx hx')
    have key : ∀ (a b : k) (z : W), Q (a • v + b • w + z) = a * b + Q z := by
      intro a b z
      rw [QuadraticMap.map_add Q, QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul,
        polar_add_left, polar_smul_left, polar_smul_left, polar_smul_left, polar_smul_right,
        h1, h2, hQv, hQw, hpvw]
      simp only [smul_eq_mul]; ring
    obtain ⟨m, ⟨hm, f, hf⟩ | ⟨hm, f, hf⟩⟩ := ih (finrank k W) (by omega) QW rfl hQW
    · let r : ((Fin (m + 1) ⊕ Fin (m + 1)) → k) →ₗ[k] ((Fin m ⊕ Fin m) → k) :=
        LinearMap.funLeft k k (Sum.map Fin.succ Fin.succ)
      refine ⟨m + 1, Or.inl ⟨by omega, (LinearMap.proj (Sum.inl 0)).smulRight v +
        (LinearMap.proj (Sum.inr 0)).smulRight w + W.subtype ∘ₗ f ∘ₗ r, fun x => ?_⟩⟩
      refine (key _ _ (f (r x))).trans ?_
      have h5 : Q (f (r x)) = qD (Fin m) k (r x) := hf _
      rw [h5, qD_apply, qD_apply, Fin.sum_univ_succ]
      rfl
    · let r : (Option (Fin (m + 1) ⊕ Fin (m + 1)) → k) →ₗ[k] (Option (Fin m ⊕ Fin m) → k) :=
        LinearMap.funLeft k k (Option.map (Sum.map Fin.succ Fin.succ))
      refine ⟨m + 1, Or.inr ⟨by omega, (LinearMap.proj (some (Sum.inl 0))).smulRight v +
        (LinearMap.proj (some (Sum.inr 0))).smulRight w + W.subtype ∘ₗ f ∘ₗ r, fun x => ?_⟩⟩
      refine (key _ _ (f (r x))).trans ?_
      have h5 : Q (f (r x)) = qB (Fin m) k (r x) := hf _
      rw [h5, qB_apply, qB_apply, Fin.sum_univ_succ]
      change _ * _ + (x none ^ 2 + _) = x none ^ 2 + (_ + _)
      rw [add_left_comm]; rfl

omit [IsAlgClosed k] in
/-- A linear map carrying a nonsingular form to `Q` is injective. -/
lemma injective_of_isNonsingular {U : Type*} [AddCommGroup U] [Module k U] {Q : QuadraticForm k V}
    {q : QuadraticForm k U} (hq : q.IsNonsingular) (f : U →ₗ[k] V) (hf : ∀ x, Q (f x) = q x) :
    Function.Injective f := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine hq x (by rw [← hf, hx, QuadraticMap.map_zero]) ?_
  ext y
  rw [polarBilin_apply_apply, polar, ← hf, ← hf, ← hf, map_add, hx]
  simp

/-- **Normal form of quadratic forms** over an algebraically closed field, in every characteristic: a
nonsingular quadratic form is isometric to `qD` (even dimension) or `qB` (odd dimension). -/
theorem exists_linearEquiv_qD_or_qB [FiniteDimensional k V] {Q : QuadraticForm k V}
    (hQ : Q.IsNonsingular) :
    ∃ m, (finrank k V = 2 * m ∧ ∃ e : ((Fin m ⊕ Fin m) → k) ≃ₗ[k] V,
        ∀ x, Q (e x) = qD (Fin m) k x) ∨
      (finrank k V = 2 * m + 1 ∧ ∃ e : (Option (Fin m ⊕ Fin m) → k) ≃ₗ[k] V,
        ∀ x, Q (e x) = qB (Fin m) k x) := by
  obtain ⟨m, ⟨hm, f, hf⟩ | ⟨hm, f, hf⟩⟩ := exists_linearMap_qD_or_qB _ Q rfl hQ
  · have hd : finrank k ((Fin m ⊕ Fin m) → k) = finrank k V := by
      rw [hm, finrank_fintype_fun_eq_card]; simp; omega
    exact ⟨m, Or.inl ⟨hm, LinearEquiv.ofInjectiveOfFinrankEq f
      (injective_of_isNonsingular (qD_nonsingular _ k) f hf) hd, hf⟩⟩
  · have hd : finrank k (Option (Fin m ⊕ Fin m) → k) = finrank k V := by
      rw [hm, finrank_fintype_fun_eq_card]; simp; omega
    exact ⟨m, Or.inr ⟨hm, LinearEquiv.ofInjectiveOfFinrankEq f
      (injective_of_isNonsingular (qB_nonsingular _ k) f hf) hd, hf⟩⟩

end Quadratic

section Transvections

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The symplectic transvection `x ↦ x + c ω(u, x) u`. -/
noncomputable def spTransvection {ω : LinearMap.BilinForm k V} (hω : ω.IsAlt) (u : V) (c : k) :
    V ≃ₗ[k] V :=
  LinearEquiv.transvection (f := c • ω u) (v := u) (by simp [hω u])

lemma spTransvection_apply {ω : LinearMap.BilinForm k V} (hω : ω.IsAlt) (u : V) (c : k) (x : V) :
    spTransvection hω u c x = x + (c * ω u x) • u := by
  rw [spTransvection, LinearEquiv.transvection.apply]; rfl

/-- The group generated by the symplectic transvections. -/
noncomputable def spTransvections {ω : LinearMap.BilinForm k V} (hω : ω.IsAlt) :
    Subgroup (V ≃ₗ[k] V) :=
  Subgroup.closure (Set.range fun p : V × k => spTransvection hω p.1 p.2)

lemma spTransvection_mem {ω : LinearMap.BilinForm k V} (hω : ω.IsAlt) (u : V) (c : k) :
    spTransvection hω u c ∈ spTransvections hω := Subgroup.subset_closure ⟨(u, c), rfl⟩

lemma isometry_of_mem_spTransvections {ω : LinearMap.BilinForm k V} (hω : ω.IsAlt)
    {g : V ≃ₗ[k] V} (hg : g ∈ spTransvections hω) (x y : V) : ω (g x) (g y) = ω x y := by
  induction hg using Subgroup.closure_induction generalizing x y with
  | mem g hg =>
    obtain ⟨⟨u, c⟩, rfl⟩ := hg
    simp only [spTransvection_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hω u]
    rw [alt_swap hω x u]; ring
  | one => rfl
  | mul g h _ _ hg hh => exact (hg _ _).trans (hh _ _)
  | inv g _ hg =>
    have := hg (g.symm x) (g.symm y)
    rw [g.apply_symm_apply, g.apply_symm_apply] at this
    exact this.symm

/-- If `ω(x, y) ≠ 0`, some transvection along `y - x` carries `x` to `y`. -/
lemma exists_spTransvection_eq {ω : LinearMap.BilinForm k V} (hω : ω.IsAlt) {x y : V}
    (h : ω x y ≠ 0) :
    ∃ c, spTransvection hω (y - x) c x = y := by
  have h1 : ω (y - x) x ≠ 0 := by
    rw [map_sub, LinearMap.sub_apply, hω x, sub_zero, alt_swap hω]; simpa using h
  exact ⟨(ω (y - x) x)⁻¹, by rw [spTransvection_apply, inv_mul_cancel₀ h1, one_smul]; abel⟩

/-- Transvections act transitively on nonzero vectors. -/
lemma exists_mem_spTransvections_eq {ω : LinearMap.BilinForm k V} (hω : ω.IsAlt)
    (hnd : ∀ x, (∀ y, ω x y = 0) → x = 0) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g ∈ spTransvections hω, g x = y := by
  obtain ⟨z, hz1, hz2⟩ : ∃ z, ω x z ≠ 0 ∧ ω z y ≠ 0 := by
    obtain ⟨a, ha⟩ : ∃ a, ω x a ≠ 0 := by
      by_contra h; push Not at h; exact hx (hnd x h)
    obtain ⟨b, hb⟩ : ∃ b, ω y b ≠ 0 := by
      by_contra h; push Not at h; exact hy (hnd y h)
    have hb' : ω b y ≠ 0 := by rw [alt_swap hω]; simpa using hb
    by_cases h1 : ω a y = 0
    · by_cases h2 : ω x b = 0
      · exact ⟨a + b, by simpa [h2] using ha, by simpa [h1] using hb'⟩
      · exact ⟨b, h2, hb'⟩
    · exact ⟨a, ha, h1⟩
  obtain ⟨c, hc⟩ := exists_spTransvection_eq hω hz1
  obtain ⟨d, hd⟩ := exists_spTransvection_eq hω hz2
  refine ⟨_, mul_mem (spTransvection_mem hω (y - z) d) (spTransvection_mem hω (z - x) c), ?_⟩
  change spTransvection hω (y - z) d (spTransvection hω (z - x) c x) = y
  rw [hc, hd]

/-- Transvections fixing `x` act transitively on the `y` with `ω(x, y) = 1`. -/
lemma exists_mem_spTransvections_pair {ω : LinearMap.BilinForm k V} (hω : ω.IsAlt) {x y y' : V}
    (h : ω x y = 1) (h' : ω x y' = 1) :
    ∃ g ∈ spTransvections hω, g x = x ∧ g y = y' := by
  have step : ∀ {a b : V}, ω x a = 1 → ω x b = 1 → ω a b ≠ 0 →
      ∃ g ∈ spTransvections hω, g x = x ∧ g a = b := by
    intro a b ha hb hab
    obtain ⟨c, hc⟩ := exists_spTransvection_eq hω hab
    refine ⟨_, spTransvection_mem hω (b - a) c, ?_, hc⟩
    have : ω (b - a) x = 0 := by rw [alt_swap hω, map_sub, ha, hb]; simp
    rw [spTransvection_apply, this]; simp
  by_cases h0 : ω y y' = 0
  · have hyx : ω y x = -1 := by rw [alt_swap hω, h]
    obtain ⟨g₁, hg₁, h1, h2⟩ := step (a := y) (b := y + x) h (by rw [map_add, h, hω x, add_zero])
      (by rw [map_add, hω y, hyx]; simp)
    obtain ⟨g₂, hg₂, h3, h4⟩ := step (a := y + x) (b := y') (by rw [map_add, h, hω x, add_zero]) h'
      (by rw [map_add, LinearMap.add_apply, h0, h']; simp)
    refine ⟨g₂ * g₁, mul_mem hg₂ hg₁, ?_, ?_⟩
    · change g₂ (g₁ x) = x; rw [h1, h3]
    · change g₂ (g₁ y) = y'; rw [h2, h4]
  · exact step h h' h0

private lemma mem_spTransvections_aux (N : ℕ) : ∀ {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {ω : LinearMap.BilinForm k V} (hω : ω.IsAlt), finrank k V = N →
    (∀ x, (∀ y, ω x y = 0) → x = 0) → ∀ g : V ≃ₗ[k] V, (∀ x y, ω (g x) (g y) = ω x y) →
    g ∈ spTransvections hω := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro V _ _ _ ω hω hN hnd g hg
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · have : Subsingleton V := Module.finrank_zero_iff.1 (hN.trans h0)
    have : g = 1 := by ext x; exact Subsingleton.elim _ _
    rw [this]; exact one_mem _
  have : Nontrivial V := Module.finrank_pos_iff.1 (hN ▸ hpos)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨w', hw'⟩ : ∃ w, ω v w ≠ 0 := by
    by_contra h; push Not at h; exact hv (hnd v h)
  obtain ⟨w, hvw⟩ : ∃ w, ω v w = 1 := ⟨(ω v w')⁻¹ • w', by simp [hw']⟩
  have hwv : ω w v = -1 := by rw [alt_swap hω, hvw]
  -- move `g v`, `g w` back to `v`, `w`
  obtain ⟨a, ha, hav⟩ := exists_mem_spTransvections_eq hω hnd (x := g v) (y := v)
    (fun h => hv (by simpa using h)) hv
  have hpair : ω v (a (g w)) = 1 := by
    rw [← hvw, ← hg v w, ← isometry_of_mem_spTransvections hω ha (g v) (g w), hav]
  obtain ⟨b, hb, hbv, hbw⟩ := exists_mem_spTransvections_pair hω hpair hvw
  set h := b * a * g with hh
  have hhv : h v = v := by change b (a (g v)) = v; rw [hav, hbv]
  have hhw : h w = w := hbw
  have hhω : ∀ x y, ω (h x) (h y) = ω x y := fun x y =>
    (isometry_of_mem_spTransvections hω (mul_mem hb ha) _ _).trans (hg x y)
  suffices hmem : h ∈ spTransvections hω by
    have : g = (b * a)⁻¹ * h := by rw [hh, inv_mul_cancel_left]
    rw [this]; exact mul_mem (inv_mem (mul_mem hb ha)) hmem
  -- restrict to the complement `W` of `⟨v, w⟩`
  have hvv : ω v v = 0 := hω v
  have hww : ω w w = 0 := hω w
  have hvw0 : ω v w ≠ 0 := by rw [hvw]; exact one_ne_zero
  have hwv0 : ω w v ≠ 0 := by rw [hwv]; simp
  have hdim := finrank_perpPair hvv hww hvw0 hwv0
  set W := perpPair ω v w
  let ωW : LinearMap.BilinForm k W := ω.compl₁₂ W.subtype W.subtype
  have hωW : ωW.IsAlt := fun x => hω x
  have hndW : ∀ x : W, (∀ y, ωW x y = 0) → x = 0 := fun x hx =>
    Subtype.ext (separating_perpPair (fun a b h => by rw [alt_swap hω, h, neg_zero]) hnd hvv hww hvw0
      hwv0 x.2 fun y hy => hx ⟨y, hy⟩)
  have hstab : ∀ x ∈ W, h x ∈ W := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_perpPair.1 hx
    refine mem_perpPair.2 ⟨?_, ?_⟩
    · rw [← h1, ← hhω v x, hhv]
    · rw [← h2, ← hhω w x, hhw]
  let hWl : W →ₗ[k] W := h.toLinearMap.restrict hstab
  have hWinj : Function.Injective hWl := fun x y hxy =>
    Subtype.ext (h.injective (congrArg Subtype.val hxy))
  let hW : W ≃ₗ[k] W := LinearEquiv.ofInjectiveEndo hWl hWinj
  have hWval : ∀ x : W, ((hW x : W) : V) = h x := fun x => rfl
  have hmemW := ih (finrank k W) (by omega) hωW rfl hndW hW fun x y => hhω x y
  -- extend elements of the transvection group of `W` by the identity on `⟨v, w⟩`
  have hext : ∀ f ∈ spTransvections hωW, ∃ f' ∈ spTransvections hω, f' v = v ∧ f' w = w ∧
      ∀ x : W, f' x = (f x : W) := by
    intro f hf
    induction hf using Subgroup.closure_induction with
    | mem f hf =>
      obtain ⟨⟨u, c⟩, rfl⟩ := hf
      obtain ⟨h1, h2⟩ := mem_perpPair.1 u.2
      refine ⟨_, spTransvection_mem hω (u : V) c, ?_, ?_, fun x => ?_⟩
      · rw [spTransvection_apply, alt_swap hω, h1]; simp
      · rw [spTransvection_apply, alt_swap hω, h2]; simp
      · rw [spTransvection_apply]
        simp only [spTransvection_apply]
        rfl
    | one => exact ⟨1, one_mem _, rfl, rfl, fun _ => rfl⟩
    | mul f₁ f₂ _ _ h₁ h₂ =>
      obtain ⟨f₁', m₁, a₁, b₁, c₁⟩ := h₁
      obtain ⟨f₂', m₂, a₂, b₂, c₂⟩ := h₂
      refine ⟨f₁' * f₂', mul_mem m₁ m₂, ?_, ?_, fun x => ?_⟩
      · change f₁' (f₂' v) = v; rw [a₂, a₁]
      · change f₁' (f₂' w) = w; rw [b₂, b₁]
      · change f₁' (f₂' x) = ((f₁ (f₂ x) : W) : V); rw [c₂, c₁]
    | inv f _ h =>
      obtain ⟨f', m, a, b, c⟩ := h
      refine ⟨f'⁻¹, inv_mem m, ?_, ?_, fun x => ?_⟩
      · exact f'.symm_apply_eq.2 a.symm
      · exact f'.symm_apply_eq.2 b.symm
      · refine f'.symm_apply_eq.2 ?_
        rw [c]; exact congrArg Subtype.val (f.apply_symm_apply x).symm
  obtain ⟨h', hm', hv', hw'', hx'⟩ := hext hW hmemW
  have : h = h' := by
    ext x
    obtain ⟨a, b, y, hy, rfl⟩ := exists_eq_add_perpPair hvv hww hvw0 hwv0 x
    rw [map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hhv, hhw, hv',
      hw'', hx' ⟨y, hy⟩, hWval]
  rw [this]; exact hm'

/-- **Symplectic transvections generate the symplectic group** of a nondegenerate alternating form on
a finite-dimensional space over any field. -/
theorem mem_closure_transvections_of_isometry [FiniteDimensional k V] {ω : LinearMap.BilinForm k V}
    (hω : ω.IsAlt) (hnd : ∀ x, (∀ y, ω x y = 0) → x = 0) (g : V ≃ₗ[k] V)
    (hg : ∀ x y, ω (g x) (g y) = ω x y) : g ∈ spTransvections hω :=
  mem_spTransvections_aux _ hω rfl hnd g hg

end Transvections

end ClassicalForms
