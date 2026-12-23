/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.RootSubgroups.CommutatorUnit
import AlgGroups.Structure.RootSubgroups.SL2Triple
import AlgGroups.Structure.Radical.CommutingProduct

/-!
# Root elements acting on root vectors

`k = k̄`, `G = Spec A` connected reductive, `T = Spec (A ⧸ I)` a maximal torus, `δ`, `ρ` roots.
Differentiating the commutator formulas for `x_δ(s)`, `x_ρ(b)` first in `b`, then in `s`, gives
the adjoint action of `U_δ` on `𝔤_ρ` and the bracket `⁅𝔤_δ, 𝔤_ρ⁆`, in every characteristic.

## Main results

* `Ad_rootPt_eq_self_of_add_notMem`, `lie_eq_zero_of_add_notMem`: if `ρ ≠ -δ` and `ρ + δ` is not a
  root, then `U_δ` fixes `𝔤_ρ` pointwise and `⁅𝔤_δ, 𝔤_ρ⁆ = 0`.
* `exists_Ad_rootPt_eq_add`: in the `A₂` configuration (`ρ + δ` a root, `⟨ρ, δ^∨⟩ = -1`, `ρ + 2δ`
  and `2ρ + δ` not roots), for nonzero `e_ρ ∈ 𝔤_ρ`, `e_{ρ+δ} ∈ 𝔤_{ρ+δ}` there is `κ ≠ 0` with
  `Ad(x_δ(s)) e_ρ = e_ρ + s κ e_{ρ+δ}` for all `s`.
* `lie_ne_zero_of_add_mem`: there `⁅e_δ, e_ρ⁆` is a nonzero element of `𝔤_{ρ+δ}`.
* `exists_lie_neg_eq_smul_cocharDer`: `⁅e_δ, e_{-δ}⁆` is a nonzero multiple of `dδ^∨(1)`, which acts
  on `𝔤_ρ` by `⟨ρ, δ^∨⟩` (`lie_cocharDer_of_mem_pdWeightSpace_coroot`).

The action of `N_G(T)` on root spaces, `Ad(n) 𝔤_ρ = 𝔤_{wρ}`, is `map_Ad_pdWeightSpace_smul`.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry

namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-! ### Differentiating along root subgroups -/

omit [Algebra.FiniteType k A] [IsDomain A] in
/-- Two `k[X]`-points of `G` that agree at every `b ∈ k` are equal. -/
private lemma polyPt_ext {P Q : WithConv (A →ₐ[k] Polynomial k)}
    (h : ∀ b : k, convPost k A (Polynomial.aeval b) P = convPost k A (Polynomial.aeval b) Q) :
    P = Q := by
  have _ : Infinite k := IsAlgClosed.instInfinite
  apply WithConv.ofConv_injective
  refine AlgHom.ext fun a => Polynomial.funext fun b => ?_
  have h2 := congrArg (fun v : WithConv (A →ₐ[k] k) => v.ofConv a) (h b)
  simpa only [convPost_ofConv_apply, Polynomial.coe_aeval_eq_eval] using h2

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
private lemma aeval_convPost_ofId (b : k) (g : WithConv (A →ₐ[k] k)) :
    convPost k A (Polynomial.aeval b) (convPost k A (Algebra.ofId k (Polynomial k)) g) = g := by
  apply WithConv.ofConv_injective
  ext a
  simp [convPost_ofConv_apply]

omit [IsDomain (A ⧸ I)] in
private lemma aeval_rootPtGen {ρ : CharLattice k I} (hρ : ρ ∈ rootSet I hT.isTorus) (b c : k) :
    convPost k A (Polynomial.aeval b) (rootPtGen I hred hT hρ (c • Polynomial.X : Polynomial k)) =
      rootPt I hred hT hρ (c * b) := by
  rw [convPost_rootPtGen, rootPtGen_eq_rootPt]
  simp

omit [IsDomain (A ⧸ I)] in
private lemma aeval_rootPtGen_X {ρ : CharLattice k I} (hρ : ρ ∈ rootSet I hT.isTorus) (b : k) :
    convPost k A (Polynomial.aeval b) (rootPtGen I hred hT hρ (Polynomial.X : Polynomial k)) =
      rootPt I hred hT hρ b := by
  rw [convPost_rootPtGen, rootPtGen_eq_rootPt, Polynomial.aeval_X]

omit [IsDomain (A ⧸ I)] in
/-- If `g x_ρ(b) = x_σ(c b) x_ρ(b) g` for all `b`, then `Ad(g) D_ρ = D_ρ + c D_σ`. -/
private lemma Ad_rootDer_of_conj {ρ σ : CharLattice k I} (hρ : ρ ∈ rootSet I hT.isTorus)
    (hσ : σ ∈ rootSet I hT.isTorus) (g : WithConv (A →ₐ[k] k)) (c : k)
    (h : ∀ b : k, g * rootPt I hred hT hρ b =
      rootPt I hred hT hσ (c * b) * rootPt I hred hT hρ b * g) :
    Ad g (rootDer I hred hT hρ) = rootDer I hred hT hρ + c • rootDer I hred hT hσ := by
  have key : convPost k A (Algebra.ofId k (Polynomial k)) g *
        rootPtGen I hred hT hρ (Polynomial.X : Polynomial k) =
      rootPtGen I hred hT hσ (c • Polynomial.X : Polynomial k) *
        rootPtGen I hred hT hρ (Polynomial.X : Polynomial k) *
          convPost k A (Algebra.ofId k (Polynomial k)) g := by
    refine polyPt_ext fun b => ?_
    simp only [map_mul, aeval_convPost_ofId, aeval_rootPtGen, aeval_rootPtGen_X]
    exact h b
  have hd := isDerAt_lcoeff_one (k := k)
  have hx : ∀ c : k, Polynomial.aeval (0 : k) (c • Polynomial.X : Polynomial k) = 0 := by simp
  have hl : ∀ c : k, Polynomial.lcoeff k 1 (c • Polynomial.X : Polynomial k) = c := by simp
  have hx1 : Polynomial.aeval (0 : k) (Polynomial.X : Polynomial k) = 0 := by simp
  have hl1 : Polynomial.lcoeff k 1 (Polynomial.X : Polynomial k) = 1 := by simp
  have K := congrArg (fun P => derPt (Polynomial.lcoeff k 1) P) key
  simp only [derPt_mul hd, derPt_mul_algHom, derPt_algHom_convPost_ofId, derPt_convPost_ofId hd,
    derPt_algHom_rootPtGen I hred hT _ _ _ (hx _), derPt_rootPtGen I hred hT _ hd _ (hx _), hl,
    derPt_algHom_rootPtGen I hred hT _ _ _ hx1, derPt_rootPtGen I hred hT _ hd _ hx1, hl1,
    one_smul, zero_add, add_zero, one_mul, mul_one] at K
  apply PointDerivation.toConvDual_injective
  rw [PointDerivation.toConvDual_Ad]
  change linPt g * _ * linPt g⁻¹ = _
  rw [K, mul_assoc, linPt_mul_linPt_inv, mul_one, map_add, map_smul]

omit [IsDomain (A ⧸ I)] in
/-- If `Ad(x_δ(s)) y = y + s z` for all `s`, then `⁅D_δ, y⁆ = z`. -/
private lemma lie_rootDer_of_Ad {δ : CharLattice k I} (hδ : δ ∈ rootSet I hT.isTorus)
    (y z : PointDerivation k A) (h : ∀ s : k, Ad (rootPt I hred hT hδ s) y = y + s • z) :
    ⁅rootDer I hred hT hδ, y⁆ = z := by
  have _ : Infinite k := IsAlgClosed.instInfinite
  have hco : ∀ (D : PointDerivation k A) (a : A), D.toLinearMap a = D a := fun _ _ => rfl
  let ι : k →ₗ[k] Polynomial k := Algebra.linearMap k (Polynomial k)
  let X : WithConv (A →ₗ[k] Polynomial k) :=
    toConv (rootPtGen I hred hT hδ (Polynomial.X : Polynomial k)).ofConv.toLinearMap
  let Y : WithConv (A →ₗ[k] Polynomial k) := toConv (ι ∘ₗ y.toLinearMap)
  let M : WithConv (A →ₗ[k] Polynomial k) := toConv (ι ∘ₗ y.toLinearMap +
    LinearMap.mulLeft k (Polynomial.X : Polynomial k) ∘ₗ ι ∘ₗ z.toLinearMap)
  have key : X * Y = M * X := by
    apply WithConv.ofConv_injective
    refine LinearMap.ext fun a => Polynomial.funext fun s => ?_
    have hev : ∀ F G : WithConv (A →ₗ[k] Polynomial k),
        ((F * G).ofConv a).eval s =
          (toConv ((Polynomial.aeval s).toLinearMap ∘ₗ F.ofConv) *
            toConv ((Polynomial.aeval s).toLinearMap ∘ₗ G.ofConv)).ofConv a := by
      intro F G
      rw [← LinearMap.algHom_comp_convMul_distrib]
      simp
    have hX : toConv ((Polynomial.aeval s).toLinearMap ∘ₗ X.ofConv) =
        linPt (rootPt I hred hT hδ s) := by
      rw [← aeval_rootPtGen_X I hred hT hδ s]
      apply WithConv.ofConv_injective; ext a
      simp only [X, LinearMap.comp_apply, AlgHom.toLinearMap_apply, convPost_ofConv_apply]
    have hY : toConv ((Polynomial.aeval s).toLinearMap ∘ₗ Y.ofConv) =
        PointDerivation.toConvDual y := by
      apply WithConv.ofConv_injective; ext a; simp [Y, ι, hco]
    have hM : toConv ((Polynomial.aeval s).toLinearMap ∘ₗ M.ofConv) =
        PointDerivation.toConvDual (y + s • z) := by
      apply WithConv.ofConv_injective; ext a; simp [M, ι, hco]; ring
    have h2 := congrArg PointDerivation.toConvDual (h s)
    rw [PointDerivation.toConvDual_Ad] at h2
    change linPt (rootPt I hred hT hδ s) * _ * linPt (rootPt I hred hT hδ s)⁻¹ = _ at h2
    rw [hev, hev, hX, hY, hM, ← h2, mul_assoc _ (linPt _⁻¹), ← linPt_mul, inv_mul_cancel, linPt_one,
      mul_one]
  have hd := isDerAt_lcoeff_one (k := k)
  have K := congrArg (fun F : WithConv (A →ₗ[k] Polynomial k) =>
    toConv (Polynomial.lcoeff k 1 ∘ₗ F.ofConv)) key
  simp only [hd.comp_convMul] at K
  have hx : Polynomial.aeval (0 : k) (Polynomial.X : Polynomial k) = 0 := by simp
  have e1 : toConv ((Polynomial.aeval (0 : k)).toLinearMap ∘ₗ X.ofConv) = 1 :=
    derPt_algHom_rootPtGen I hred hT hδ _ _ hx
  have d1 : toConv (Polynomial.lcoeff k 1 ∘ₗ X.ofConv) =
      PointDerivation.toConvDual (rootDer I hred hT hδ) := by
    have := derPt_rootPtGen I hred hT hδ hd _ hx
    rwa [show Polynomial.lcoeff k 1 (Polynomial.X : Polynomial k) = 1 by simp,
      one_smul] at this
  have e2 : toConv ((Polynomial.aeval (0 : k)).toLinearMap ∘ₗ Y.ofConv) =
      PointDerivation.toConvDual y := by
    apply WithConv.ofConv_injective; ext a; simp [Y, ι, hco]
  have d2 : toConv (Polynomial.lcoeff k 1 ∘ₗ Y.ofConv) = 0 := by
    apply WithConv.ofConv_injective; ext a; simp [Y, ι]
  have e3 : toConv ((Polynomial.aeval (0 : k)).toLinearMap ∘ₗ M.ofConv) =
      PointDerivation.toConvDual y := by
    apply WithConv.ofConv_injective; ext a; simp [M, ι, hco]
  have d3 : toConv (Polynomial.lcoeff k 1 ∘ₗ M.ofConv) = PointDerivation.toConvDual z := by
    apply WithConv.ofConv_injective; ext a
    simp [M, ι, hco, Polynomial.coeff_C]
  rw [e1, d1, e2, d2, e3, d3, mul_zero, zero_add, mul_one] at K
  apply PointDerivation.toConvDual_injective
  rw [PointDerivation.toConvDual_lie, K]
  abel

/-! ### Root combinatorics -/

section Roots

variable {I} {δ ρ : CharLattice k I}

private lemma coroot_neg_symm (hδ : δ ∈ rootSet I hT.isTorus) (hρ : ρ ∈ rootSet I hT.isTorus)
    (h : (weylRootDatum I hred hT).coroot δ ρ < 0) : (weylRootDatum I hred hT).coroot ρ δ < 0 := by
  have : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  let D := weylRootDatum I hred hT
  have : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  have : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
  have : Finite D.Φ := D.finite
  let P := D.toRootDatum
  have hp : ∀ i j : D.Φ, P.pairingIn ℤ i j = D.coroot j.1 i.1 := fun i j => by
    have h := P.algebraMap_pairingIn ℤ i j
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_id] at h
    rw [h]; rfl
  have h1 := (P.pairingIn_lt_zero_iff ℤ (i := ⟨ρ, hρ⟩) (j := ⟨δ, hδ⟩)).1 (by rw [hp]; exact h)
  rwa [hp] at h1

/-- If `⟨ρ, δ^∨⟩ < 0` and `ρ ≠ -δ` then `ρ + δ` is a root. -/
private lemma add_mem_of_coroot_neg (hδ : δ ∈ rootSet I hT.isTorus)
    (hρ : ρ ∈ rootSet I hT.isTorus) (hne : ρ ≠ -δ)
    (h : (weylRootDatum I hred hT).coroot δ ρ < 0) : ρ + δ ∈ rootSet I hT.isTorus := by
  have h1 := sub_mem_rootSet_of_coroot_pos I hred hT (neg_mem_rootSet I hred hT hρ) hδ
    (fun e => hne (by rw [← e, neg_neg])) (by rw [map_neg]; omega)
  have h2 := neg_mem_rootSet I hred hT h1
  rwa [neg_sub, sub_neg_eq_add, add_comm] at h2

/-- Descent: from `iδ + jρ` to `(i-1)δ + jρ`. -/
private lemma descend (hδ : δ ∈ rootSet I hT.isTorus) {i j : ℤ}
    (h : i • δ + j • ρ ∈ rootSet I hT.isTorus)
    (hpos : 0 < 2 * i + j * (weylRootDatum I hred hT).coroot δ ρ)
    (hne : (i - 1) • δ + j • ρ ≠ 0) : (i - 1) • δ + j • ρ ∈ rootSet I hT.isTorus := by
  have e : i • δ + j • ρ - δ = (i - 1) • δ + j • ρ := by rw [sub_smul, one_smul]; abel
  rw [← e] at hne ⊢
  refine sub_mem_rootSet_of_coroot_pos I hred hT h hδ (sub_ne_zero.1 hne) ?_
  rw [map_add, map_zsmul, map_zsmul, (weylRootDatum I hred hT).coroot_self hδ, smul_eq_mul,
    smul_eq_mul]
  linarith

private lemma pair_eq_zero (hδ : δ ∈ rootSet I hT.isTorus) {i j : ℤ} (h : i • δ + j • ρ = 0) :
    2 * i + j * (weylRootDatum I hred hT).coroot δ ρ = 0 := by
  have h1 := congrArg ((weylRootDatum I hred hT).coroot δ) h
  rw [map_add, map_zsmul, map_zsmul, (weylRootDatum I hred hT).coroot_self hδ, smul_eq_mul,
    smul_eq_mul, map_zero] at h1
  linarith

include hred in
/-- If `ρ ≠ -δ` and `ρ + δ` is not a root, no `iδ + jρ` with `i, j > 0` is a root. -/
private lemma notMem_of_add_notMem (hδ : δ ∈ rootSet I hT.isTorus)
    (hρ : ρ ∈ rootSet I hT.isTorus) (hne : ρ ≠ -δ) (hsum : ρ + δ ∉ rootSet I hT.isTorus) :
    ∀ n i j : ℕ, i + j = n → 0 < i → 0 < j →
      (i : ℤ) • δ + (j : ℤ) • ρ ∉ rootSet I hT.isTorus := by
  have hp : 0 ≤ (weylRootDatum I hred hT).coroot δ ρ := by
    by_contra h
    exact hsum (add_mem_of_coroot_neg hred hT hδ hρ hne (not_le.1 h))
  have hq : 0 ≤ (weylRootDatum I hred hT).coroot ρ δ := by
    by_contra h
    exact absurd (coroot_neg_symm hred hT hρ hδ (not_le.1 h)) (not_lt.2 hp)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i j hn hi hj h
    by_cases hi2 : 2 ≤ i
    · have h0 : 0 ≤ (j : ℤ) * (weylRootDatum I hred hT).coroot δ ρ := by positivity
      have h1 := descend hred hT hδ h (by omega) (fun e => by
        have := pair_eq_zero hred hT hδ e
        omega)
      refine ih (i - 1 + j) (by omega) (i - 1) j rfl (by omega) hj ?_
      rwa [Nat.cast_sub (by omega), Nat.cast_one]
    · by_cases hj2 : 2 ≤ j
      · have h0 : 0 ≤ (i : ℤ) * (weylRootDatum I hred hT).coroot ρ δ := by positivity
        rw [add_comm] at h
        have h1 := descend hred hT hρ h (by omega) (fun e => by
          have := pair_eq_zero hred hT hρ e
          omega)
        refine ih (i + (j - 1)) (by omega) i (j - 1) rfl hi (by omega) ?_
        rwa [Nat.cast_sub (by omega), Nat.cast_one, add_comm]
      · obtain rfl : i = 1 := by omega
        obtain rfl : j = 1 := by omega
        apply hsum
        rwa [Nat.cast_one, one_smul, one_smul, add_comm] at h

/-- In the `A₂` configuration `δ + ρ` is the only root `iδ + jρ` with `i, j > 0`. -/
private lemma notMem_of_A2 (hδ : δ ∈ rootSet I hT.isTorus)
    (hρ : ρ ∈ rootSet I hT.isTorus) (hpair : (weylRootDatum I hred hT).coroot δ ρ = -1)
    (h21 : ρ + (2 : ℤ) • δ ∉ rootSet I hT.isTorus)
    (h12 : (2 : ℤ) • ρ + δ ∉ rootSet I hT.isTorus) :
    ∀ n i j : ℕ, i + j = n → 0 < i → 0 < j → (i, j) ≠ (1, 1) →
      (i : ℤ) • δ + (j : ℤ) • ρ ∉ rootSet I hT.isTorus := by
  have hq0 := coroot_neg_symm hred hT hδ hρ (by rw [hpair]; norm_num)
  -- `⟨δ, ρ^∨⟩ = -1`
  have hq : (weylRootDatum I hred hT).coroot ρ δ = -1 := by
    by_contra hq1
    have hred' : δ + (2 : ℤ) • ρ ≠ 0 := by
      intro e
      have e1 : (1 : ℤ) • δ = (-2 : ℤ) • ρ := by
        rw [one_smul, neg_smul]; exact eq_neg_of_add_eq_zero_left e
      have h2 := (weylRootDatum I hred hT).coroot_self hδ
      rcases eq_or_eq_neg_of_mem_rootSet_of_zsmul_eq' I hred hT hρ hδ one_ne_zero e1 with h | h
      · rw [← h, h2] at hpair; omega
      · rw [show ρ = -δ by rw [h, neg_neg], map_neg, h2] at hpair; omega
    apply h12
    by_cases hq2 : (weylRootDatum I hred hT).coroot ρ δ = -2
    · have h := smul_mem_rootSet I hT.isTorus ((weylRootDatum I hred hT).s ρ) hδ
      rwa [(weylRootDatum I hred hT).s_smul hρ, hq2, neg_smul, sub_neg_eq_add, add_comm] at h
    · have hs : δ + ρ ∈ rootSet I hT.isTorus := by
        refine add_mem_of_coroot_neg hred hT hρ hδ (fun e => ?_) hq0
        rw [e, map_neg, (weylRootDatum I hred hT).coroot_self hρ] at hq2
        exact hq2 rfl
      have h := add_mem_of_coroot_neg hred hT hρ hs (fun e => hred' (by
          rw [two_zsmul, ← add_assoc, e, neg_add_cancel]))
        (by rw [map_add, (weylRootDatum I hred hT).coroot_self hρ]; omega)
      rwa [add_assoc, ← two_zsmul, add_comm] at h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i j hn hi hj hij h
    have hij' : ¬ (i = 1 ∧ j = 1) := fun e => hij (by rw [e.1, e.2])
    by_cases hc : j ≤ i
    · have h1 := descend hred hT hδ h (by rw [hpair]; omega) (fun e => by
        have a1 := pair_eq_zero hred hT hδ e
        rw [add_comm] at e
        have a2 := pair_eq_zero hred hT hρ e
        rw [hpair] at a1; rw [hq] at a2
        omega)
      by_cases h2 : i = 2 ∧ j = 1
      · obtain ⟨rfl, rfl⟩ := h2
        apply h21
        rwa [Nat.cast_one, one_smul, add_comm, Nat.cast_ofNat] at h
      · refine ih (i - 1 + j) (by omega) (i - 1) j rfl (by omega) hj
          (by simp only [ne_eq, Prod.mk.injEq]; omega) ?_
        rwa [Nat.cast_sub (by omega), Nat.cast_one]
    · rw [add_comm] at h
      have h1 := descend hred hT hρ h (by rw [hq]; omega) (fun e => by
        have a1 := pair_eq_zero hred hT hρ e
        rw [add_comm] at e
        have a2 := pair_eq_zero hred hT hδ e
        rw [hq] at a1; rw [hpair] at a2
        omega)
      by_cases h2 : i = 1 ∧ j = 2
      · obtain ⟨rfl, rfl⟩ := h2
        apply h12
        rwa [Nat.cast_one, one_smul, Nat.cast_ofNat] at h
      · refine ih (i + (j - 1)) (by omega) i (j - 1) rfl hi (by omega)
          (by simp only [ne_eq, Prod.mk.injEq]; omega) ?_
        rwa [Nat.cast_sub (by omega), Nat.cast_one, add_comm]

end Roots

/-! ### The adjoint action and the bracket -/

section Main

variable {δ ρ : CharLattice k I}

omit [IsDomain (A ⧸ I)] in
private lemma exists_eq_smul_rootDer (hρ : ρ ∈ rootSet I hT.isTorus) {x : PointDerivation k A}
    (hx : x ∈ pdWeightSpace I hT.isTorus ρ) : ∃ c : k, x = c • rootDer I hred hT hρ := by
  rw [pdWeightSpace_eq_span_rootDer I hred hT hρ] at hx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hx
  exact ⟨c, hc.symm⟩

/-- **`U_δ` fixes `𝔤_ρ` when `ρ + δ` is not a root** (`ρ ≠ -δ`; `ρ = δ` is allowed). -/
theorem Ad_rootPt_eq_self_of_add_notMem (hδ : δ ∈ rootSet I hT.isTorus)
    (hρ : ρ ∈ rootSet I hT.isTorus) (hne : ρ ≠ -δ) (hsum : ρ + δ ∉ rootSet I hT.isTorus) (s : k)
    {x : PointDerivation k A} (hx : x ∈ pdWeightSpace I hT.isTorus ρ) :
    Ad (rootPt I hred hT hδ s) x = x := by
  have hcomm : ∀ b : k, rootPt I hred hT hδ s * rootPt I hred hT hρ b =
      rootPt I hred hT hρ b * rootPt I hred hT hδ s := by
    intro b
    by_cases h : ρ = δ
    · subst h
      rw [← rootPt_add, ← rootPt_add, add_comm]
    · exact (commutatorElement_eq_one_iff_commute (g₁ := rootPt I hred hT hδ s)
        (g₂ := rootPt I hred hT hρ b)).1 (commutator_rootPt_eq_one I hred hT hδ hρ h hne
          (fun i j hi hj => notMem_of_add_notMem hred hT hδ hρ hne hsum _ i j rfl hi hj) s b)
  obtain ⟨c, rfl⟩ := exists_eq_smul_rootDer I hred hT hρ hx
  rw [map_smul, Ad_rootDer_of_conj I hred hT hρ hρ _ 0 (fun b => by
    rw [zero_mul, rootPt_zero, one_mul, hcomm b]), zero_smul, add_zero]

include hred in
/-- **`⁅𝔤_δ, 𝔤_ρ⁆ = 0` when `ρ + δ` is neither a root nor `0`.** -/
theorem lie_eq_zero_of_add_notMem (hδ : δ ∈ rootSet I hT.isTorus)
    (hρ : ρ ∈ rootSet I hT.isTorus) (hne : ρ ≠ -δ) (hsum : ρ + δ ∉ rootSet I hT.isTorus)
    {d x : PointDerivation k A} (hd : d ∈ pdWeightSpace I hT.isTorus δ)
    (hx : x ∈ pdWeightSpace I hT.isTorus ρ) : ⁅d, x⁆ = 0 := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_rootDer I hred hT hδ hd
  rw [smul_lie, lie_rootDer_of_Ad I hred hT hδ x 0 (fun s => by
    rw [Ad_rootPt_eq_self_of_add_notMem I hred hT hδ hρ hne hsum s hx, smul_zero, add_zero]),
    smul_zero]

/-- **`U_δ` on `𝔤_ρ` in the `A₂` configuration.** Let `δ, ρ, ρ + δ` be roots with
`⟨ρ, δ^∨⟩ = -1` and `ρ + 2δ`, `2ρ + δ` not roots. For nonzero `e ∈ 𝔤_ρ`, `e' ∈ 𝔤_{ρ+δ}` there is
`κ ≠ 0` with `Ad(x_δ(s)) e = e + s κ e'` for all `s ∈ k`; moreover `⁅dx_δ(0), e⁆ = κ e'`. -/
theorem exists_Ad_rootPt_eq_add (hδ : δ ∈ rootSet I hT.isTorus)
    (hρ : ρ ∈ rootSet I hT.isTorus) (hsum : ρ + δ ∈ rootSet I hT.isTorus)
    (hpair : (weylRootDatum I hred hT).coroot δ ρ = -1)
    (h21 : ρ + (2 : ℤ) • δ ∉ rootSet I hT.isTorus)
    (h12 : (2 : ℤ) • ρ + δ ∉ rootSet I hT.isTorus)
    {e e' : PointDerivation k A} (he : e ∈ pdWeightSpace I hT.isTorus ρ) (he0 : e ≠ 0)
    (he' : e' ∈ pdWeightSpace I hT.isTorus (ρ + δ)) (he0' : e' ≠ 0) :
    ∃ κ : k, κ ≠ 0 ∧ (∀ s : k, Ad (rootPt I hred hT hδ s) e = e + (s * κ) • e') ∧
      ⁅rootDer I hred hT hδ, e⁆ = κ • e' := by
  have hsum' : δ + ρ ∈ rootSet I hT.isTorus := by rwa [add_comm]
  obtain ⟨ε, hε, h⟩ := exists_commutator_rootPt_add I hred hT hδ hρ hsum' hpair
    (fun i j hi hj hij => notMem_of_A2 hred hT hδ hρ hpair h21 h12 _ i j rfl hi hj hij)
  obtain ⟨c, rfl⟩ := exists_eq_smul_rootDer I hred hT hρ he
  obtain ⟨c', rfl⟩ := exists_eq_smul_rootDer I hred hT hsum he'
  have hc : c ≠ 0 := by rintro rfl; exact he0 (zero_smul _ _)
  have hc' : c' ≠ 0 := by rintro rfl; exact he0' (zero_smul _ _)
  have hA : ∀ s : k, Ad (rootPt I hred hT hδ s) (c • rootDer I hred hT hρ) =
      c • rootDer I hred hT hρ + (s * (c * ε * c'⁻¹)) • c' • rootDer I hred hT hsum := by
    intro s
    rw [map_smul, Ad_rootDer_of_conj I hred hT hρ hsum _ (ε * s) (fun b => by
      rw [rootPt_congr_root I hred hT (add_comm ρ δ) hsum hsum', ← h s b]
      group), smul_add, smul_smul, smul_smul]
    congr 2
    field_simp
  refine ⟨c * ε * c'⁻¹, mul_ne_zero (mul_ne_zero hc hε) (inv_ne_zero hc'), hA, ?_⟩
  exact lie_rootDer_of_Ad I hred hT hδ _ _ (fun s => by rw [hA s, mul_smul])

/-- **Nonvanishing root bracket.** In the `A₂` configuration `⁅e_δ, e_ρ⁆` is a nonzero element of
`𝔤_{ρ+δ}` for nonzero root vectors `e_δ`, `e_ρ`, in every characteristic. -/
theorem lie_ne_zero_of_add_mem (hδ : δ ∈ rootSet I hT.isTorus)
    (hρ : ρ ∈ rootSet I hT.isTorus) (hsum : ρ + δ ∈ rootSet I hT.isTorus)
    (hpair : (weylRootDatum I hred hT).coroot δ ρ = -1)
    (h21 : ρ + (2 : ℤ) • δ ∉ rootSet I hT.isTorus)
    (h12 : (2 : ℤ) • ρ + δ ∉ rootSet I hT.isTorus)
    {d e : PointDerivation k A} (hd : d ∈ pdWeightSpace I hT.isTorus δ) (hd0 : d ≠ 0)
    (he : e ∈ pdWeightSpace I hT.isTorus ρ) (he0 : e ≠ 0) :
    ⁅d, e⁆ ∈ pdWeightSpace I hT.isTorus (ρ + δ) ∧ ⁅d, e⁆ ≠ 0 := by
  have h0 := rootDer_ne_zero I hred hT hsum
  have hm := rootDer_mem_pdWeightSpace I hred hT hsum
  obtain ⟨κ, hκ, -, h⟩ := exists_Ad_rootPt_eq_add I hred hT hδ hρ hsum hpair h21 h12 he he0 hm h0
  obtain ⟨c, rfl⟩ := exists_eq_smul_rootDer I hred hT hδ hd
  have hc : c ≠ 0 := by rintro rfl; exact hd0 (zero_smul _ _)
  rw [smul_lie, h]
  exact ⟨Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hm), smul_ne_zero hc (smul_ne_zero hκ h0)⟩

/-- **Opposite root vectors.** For a cocharacter `γ` through `T` realising `δ^∨` and nonzero
`d ∈ 𝔤_δ`, `d' ∈ 𝔤_{-δ}`, the bracket `⁅d, d'⁆` is a nonzero multiple of `dγ(1)`. -/
theorem exists_lie_neg_eq_smul_cocharDer (hδ : δ ∈ rootSet I hT.isTorus)
    {γ : Cocharacter k (Spec[k] A)} (hγ : CocharFactorsThrough I γ)
    (hγδ : cocharLatticeOf I γ hγ = (weylRootDatum I hred hT).coroot δ)
    {d d' : PointDerivation k A} (hd : d ∈ pdWeightSpace I hT.isTorus δ) (hd0 : d ≠ 0)
    (hd' : d' ∈ pdWeightSpace I hT.isTorus (-δ)) (hd0' : d' ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ ⁅d, d'⁆ = c • cocharDer k γ := by
  obtain ⟨e, he, f, hf, he0, hf0, hef, -, -⟩ := exists_sl2Triple I hred hT hδ hγ hγδ
  have hδ' := neg_mem_rootSet I hred hT hδ
  obtain ⟨a, rfl⟩ := exists_eq_smul_rootDer I hred hT hδ hd
  obtain ⟨a', rfl⟩ := exists_eq_smul_rootDer I hred hT hδ' hd'
  obtain ⟨b, rfl⟩ := exists_eq_smul_rootDer I hred hT hδ he
  obtain ⟨b', rfl⟩ := exists_eq_smul_rootDer I hred hT hδ' hf
  have ha : a ≠ 0 := by rintro rfl; exact hd0 (zero_smul _ _)
  have ha' : a' ≠ 0 := by rintro rfl; exact hd0' (zero_smul _ _)
  have hb : b ≠ 0 := by rintro rfl; exact he0 (zero_smul _ _)
  have hb' : b' ≠ 0 := by rintro rfl; exact hf0 (zero_smul _ _)
  refine ⟨a * a' * (b * b')⁻¹, mul_ne_zero (mul_ne_zero ha ha')
    (inv_ne_zero (mul_ne_zero hb hb')), ?_⟩
  rw [← hef]
  simp only [smul_lie, lie_smul, smul_smul]
  congr 1
  field_simp

/-- **`dδ^∨(1)` acts on `𝔤_ρ` by `⟨ρ, δ^∨⟩`.** -/
theorem lie_cocharDer_of_mem_pdWeightSpace_coroot
    {γ : Cocharacter k (Spec[k] A)} (hγ : CocharFactorsThrough I γ)
    (hγδ : cocharLatticeOf I γ hγ = (weylRootDatum I hred hT).coroot δ)
    {x : PointDerivation k A} (hx : x ∈ pdWeightSpace I hT.isTorus ρ) :
    ⁅cocharDer k γ, x⁆ =
      (((weylRootDatum I hred hT).coroot δ ρ : ℤ) : k) • x := by
  rw [lie_cocharDer_of_mem_pdWeightSpace I hT.isTorus hγ hx, hγδ]

end Main

end GroupScheme

end AlgebraicGeometry
