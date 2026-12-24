/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Bracket.Seventeen
import CompleteReducibility.SerreRankBound.Bracket.String
import CompleteReducibility.SerreRankBound.Bracket.Two

/-!
# The bracket argument for type `E₈` in characteristic `11`

Let `φ : SL₂ → P_c` have the limit `ψ : SL₂ → L_c`, where `L_c` is the Levi subgroup of type `D₇`, and let the values of the simple roots at the cocharacter of `ψ` be
`(-26, 2, 2, 2, 2, 2, 2, 12) q`, `q = 11ⁱ`.

* `false_of_values_eleven`: **then the image of `φ` is completely reducible.** The weights `2 q` and `20 q` of the first level are not simple, and we use `false_of_top_two`. The roots of the first level with
  coefficient `1` at `α₈` form a half-spin module for a subsystem `D₆`, and the vector `w` is the image of its lowest weight vector under `E (3 q)`. It is not zero (`exists_string_component`), and
  `E (9 q) w = 0`, since `11` divides the binomial coefficient of `12` and `3`.

This is one case of the theorem for `E₈` and `p = 11`; the reduction to this case is not in this file.
-/

open CategoryTheory AlgebraicGeometry WithConv SL2Poly SL2Restricted SL2Restricted.IsRestricted SL2Ext Module.End
open scoped TensorProduct Classical

universe u

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

open IntVector Dat IsLabelled LeviProjection SerreBound LinearlyReductiveExtension LevelCohomology LevelModule DiagonalCocharacter ParabolicLie
open _root_.AlgebraicGeometry.GroupScheme.SerreRankBound.Graded
open SL2Hom (ptHom)
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The values in the case of a Levi subgroup of type `D₇`, as multiples of `q`. -/
def X11 : Fin 8 → ℤ := ![-26, 2, 2, 2, 2, 2, 2, 12]

/-- The sum of two vectors. -/
def add8 (l l' : List ℤ) (m : ℤ) : List ℤ := List.ofFn fun s : Fin 8 => l.getD s 0 + m * l'.getD s 0

set_option maxRecDepth 100000 in
/-- The values of the roots. -/
theorem last11 : ∀ l ∈ signed posE8, l.getD 0 0 ≤ 2 ∧ -2 ≤ l.getD 0 0 ∧
    (1 ≤ l.getD 0 0 → val X11 l ≤ 26 ∧ Even (val X11 l) ∧ (val X11 l = 20 → l = [1, 2, 3, 4, 3, 3, 2, 1] ∨ l = [1, 2, 2, 4, 4, 3, 2, 1])) ∧
    (l.getD 0 0 = 1 → val X11 l = 2 → l = [1, 1, 1, 2, 2, 1, 1, 1] ∨ l = [1, 1, 2, 2, 1, 1, 1, 1] ∨ l = [1, 2, 2, 4, 3, 2, 1, 0]) ∧
    (l.getD 0 0 = 1 → l.getD 7 0 = 1 → val X11 l ≠ -6) := by
  decide +kernel

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

variable (hred) in
include hred in
/-- An element of `P` acts on a level in the same way as its limit, modulo the next levels. -/
theorem Ad_limit_sub_mem {ω : Cocharacter k (Spec[k] A)} (hω : CocharFactorsThrough I ω) {g : WithConv (A →ₐ[k] k)} (hg : g ∈ parSubgroup k k ω) {n : ℤ} {x : PointDerivation k A}
    (hx : x ∈ Wge hT hω n) : Ad g x - Ad (limitMapPoints ω ⟨g, hg⟩) x ∈ Wge hT hω (n + 1) := by
  obtain ⟨q, hq, l, hl, rfl⟩ := inLQ_one I hred hT ω hω (levQ hω) 1 one_pos (levQ_int hω) (fun β _ => ⟨_, rfl⟩) ((killsIdeal_parabolic_iff k _).2 hg)
  have hq' := mem_uni_of_mem_Q hred hT hω hq
  have hl' : l ∈ leviSubgroup k k ω := (killsIdeal_levi_iff k _).1 hl
  have hlP : l ∈ parSubgroup k k ω := leviSubgroup_le_parSubgroup ω k hl'
  have h1 : limitMapPoints ω ⟨q * l, hg⟩ = l := by
    have h2 : (⟨q * l, hg⟩ : parSubgroup k k ω) = ⟨q, mem_parSubgroup_of_mem_uniSubgroup hq'⟩ * ⟨l, hlP⟩ := rfl
    rw [h2, map_mul, limitMapPoints_uni ω hq', one_mul]
    exact limitMapPoints_eq_self ω hl' hlP
  have h3 : Ad (limitMapPoints ω ⟨q * l, hg⟩) x = Ad l x := by rw [h1]
  rw [h3, Ad_mul_apply]
  exact Ad_Q_sub_mem hred hT hω le_rfl hq n _ (Ad_mem_Wge hT hω hlP hx)

variable {b : (reductiveRootDatum I hred hT).Base} {a : Fin 8 → rootSet I hT.isTorus}

section Eleven
variable [CharP k 11]

set_option maxHeartbeats 2000000 in
/-- **The case of `D₇`**, by the bracket argument. -/
theorem false_of_values_eleven (h : IsLabelled b a datE8) (hss : IsSemisimpleGroup I hred hT) {c γ : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) (hγI : CocharFactorsThrough I γ)
    {φ ψ : A →ₐc[k] SLHopf k (Fin 2)} (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s)
    (hpar : ∀ (j : Fin 8) (θ : Cocharacter k (Spec[k] A)) (hθ : CocharFactorsThrough I θ), cocharLatticeOf I θ hθ = cw hred hT a datE8 j → ptHom ψ (upper 1) ∈ parSubgroup k k θ)
    (hφ : ∀ x, kPointsPullHom (k := k) φ x ∈ parSubgroup k k c)
    (hψ : ∀ x, kPointsPullHom (k := k) ψ x = limitMapPoints c ⟨kPointsPullHom (k := k) φ x, hφ x⟩) (hcr : GCR (kPointsPullHom (k := k) ψ).range) {i : ℕ}
    (hc0 : 0 < cocharLatticeOf I c hc (a 0).1) (hc' : ∀ s, s ≠ 0 → cocharLatticeOf I c hc (a s).1 = 0)
    (hx : ∀ s, cocharLatticeOf I γ hγI (a s).1 = X11 s * ((11 ^ i : ℕ) : ℤ)) (hn : ¬ GCR (kPointsPullHom (k := k) φ).range) : False := by
  classical
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hD := validE8
  obtain ⟨ω, hω, hωe⟩ := exists_cocharLatticeOf_eq I hT.isTorus (cw hred hT a datE8 0)
  have H := fun x => limit_of_fundamental h hD hc hω hc0 hc' hωe (hφ x) (hψ x)
  set Γ := cocharLatticeOf I γ hγI with hΓdef
  have hq' : (0 : ℤ) < ((11 ^ i : ℕ) : ℤ) := by exact_mod_cast pow_pos (by norm_num) i
  -- the vectors of coefficients
  let w : rootSet I hT.isTorus → List ℤ := fun β => List.ofFn (mc hred hT a datE8 β)
  have hwg : ∀ β (s : Fin 8), (w β).getD s 0 = cw hred hT a datE8 s β.1 := fun β s => by rw [← mc_E8]; exact getD_ofFn _ s 0
  have hmem : ∀ β, w β ∈ signed posE8 := fun β => by
    have := full_E8.mem _ (mem_rootList h rootList_E8' β)
    rwa [coe_eq_ofFn] at this
  have hsur : ∀ z ∈ signed posE8, ∃ β, w β = z := fun z hz => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (full_E8.sur z hz)
    obtain ⟨β, rfl⟩ := exists_root_of_genFrom h rootsE8 [] (by simp) rootGen_E8.gen l hl
    exact ⟨β, (coe_eq_ofFn β).symm⟩
  have hinj : ∀ β β', w β = w β' → β = β' := fun β β' e => by
    refine Subtype.ext (h.lab_injective hss (funext fun s => ?_))
    have h1 := val_mc h hD ((Pi.evalAddMonoidHom (fun _ => ℤ) s).comp (lab hred hT a : CharLattice k I →+ Fin 8 → ℤ)) β
    have h2 := val_mc h hD ((Pi.evalAddMonoidHom (fun _ => ℤ) s).comp (lab hred hT a : CharLattice k I →+ Fin 8 → ℤ)) β'
    rw [show List.ofFn (mc hred hT a datE8 β) = List.ofFn (mc hred hT a datE8 β') from e] at h1
    exact h1.symm.trans h2
  have hΓ : ∀ β, Γ β.1 = val X11 (w β) * ((11 ^ i : ℕ) : ℤ) := fun β => by
    rw [← val_scaled, ← val_mc h hD Γ β]
    exact congrArg (fun x => val x (w β)) (funext hx)
  have hW : ∀ β : rootSet I hT.isTorus, cocharLatticeOf I ω hω β.1 = (w β).getD 0 0 := fun β => by rw [hωe]; exact (hwg β 0).symm
  have hlev : ∀ α ∈ rootSet I hT.isTorus, cocharLatticeOf I ω hω α ≤ 2 := fun α hα => by rw [hW ⟨α, hα⟩]; exact (last11 _ (hmem _)).1
  have hadd : ∀ (β β' μ : rootSet I hT.isTorus) (m : ℤ), μ.1 = β.1 + m • β'.1 → w μ = add8 (w β) (w β') m := fun β β' μ m hμ => by
    refine congrArg List.ofFn (funext fun s => ?_)
    rw [mc_E8, hμ, map_add, map_zsmul, ← hwg, ← hwg, smul_eq_mul]
  obtain ⟨φ', hφ', hψ', htor, i', f, q, hfq, hne⟩ := exists_normal_form (p := 11) hred hT hω (by decide) hlev φ ψ (fun x => (H x).choose) (fun x => (H x).choose_spec) hcr hn
  have hφγ : ∀ s, ptHom φ' (tor s) = cocharEval (k := k) γ s := fun s => (htor s).trans (hγ s)
  have hrat : IsRational (adAct φ') := fun f v => by
    obtain ⟨F, hF⟩ := isRational_AdRep (k := k) (A := A) f v
    exact ⟨φ' F, fun g => hF _⟩
  obtain ⟨N, hN, -⟩ := exists_polyLE_mat hrat
  obtain ⟨E, hE⟩ := exists_isOps hN
  have hne' : E (11 ^ i' * (11 - 1)) (cocharDer k ω) ≠ 0 := fun h0 => hne (by
    rw [hE.coeff_eq (f := f) (v := cocharDer k ω) hfq, mul_comm, h0, map_zero])
  -- the roots
  obtain ⟨a₁, ha₁⟩ := hsur [1, 2, 3, 4, 3, 3, 2, 1] (by decide +kernel)
  obtain ⟨a₂, ha₂⟩ := hsur [1, 2, 2, 4, 4, 3, 2, 1] (by decide +kernel)
  obtain ⟨b₁, hb₁⟩ := hsur [1, 1, 1, 2, 2, 1, 1, 1] (by decide +kernel)
  obtain ⟨b₂, hb₂⟩ := hsur [1, 1, 2, 2, 1, 1, 1, 1] (by decide +kernel)
  obtain ⟨θ, hθ⟩ := hsur [2, 3, 4, 6, 5, 4, 3, 2] (by decide +kernel)
  obtain ⟨β₀, hβ₀⟩ := hsur [1, 0, 1, 1, 1, 1, 1, 1] (by decide +kernel)
  have hcw : ∀ (μ β β' : rootSet I hT.isTorus), (∀ s : Fin 8, (w μ).getD s 0 = (w β).getD s 0 + (w β').getD s 0) → β.1 + β'.1 = μ.1 := fun μ β β' h1 => by
    refine h.lab_injective hss (funext fun s => ?_)
    have h2 := fun β => apply_eq_mc h hD ((Pi.evalAddMonoidHom (fun _ => ℤ) s).comp (lab hred hT a : CharLattice k I →+ Fin 8 → ℤ)) β
    rw [map_add, Pi.add_apply]
    refine ((congrArg₂ (· + ·) (h2 β) (h2 β')).trans ?_).trans (h2 μ).symm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_mul, mc_E8, mc_E8, mc_E8, ← hwg, ← hwg, ← hwg, h1]
  have hθ₁ : b₁.1 + a₁.1 = θ.1 := hcw θ b₁ a₁ (by rw [hθ, hb₁, ha₁]; decide)
  have hθ₂ : b₂.1 + a₂.1 = θ.1 := hcw θ b₂ a₂ (by rw [hθ, hb₂, ha₂]; decide)
  -- brackets which are zero
  have hzero : ∀ β β' : rootSet I hT.isTorus, (w β).getD 0 0 = 1 → (w β').getD 0 0 = 1 → add8 (w β) (w β') 1 ∉ signed posE8 →
      ∀ d ∈ pdWeightSpace I hT.isTorus β.1, ∀ e ∈ pdWeightSpace I hT.isTorus β'.1, ⁅d, e⁆ = 0 := fun β β' h1 h2 h3 d hd e he => by
    by_contra h4
    have h5 : β.1 + β'.1 ∈ rootSet I hT.isTorus := by
      refine ⟨fun h0 => ?_, (Submodule.ne_bot_iff _).2 ⟨_, lie_mem_pdWeightSpace' (hT := hT.isTorus) hd he, h4⟩⟩
      have h6 := congrArg (cocharLatticeOf I ω hω) h0
      rw [map_add, map_zero, hW, hW, h1, h2] at h6
      omega
    exact h3 (hadd β β' ⟨_, h5⟩ 1 (by rw [one_smul]) ▸ hmem _)
  -- brackets which are not zero
  have hpair : ∀ β β' : rootSet I hT.isTorus, β.1 + β'.1 = θ.1 → (w β).getD 0 0 = 1 → (w β').getD 0 0 = 1 → (∀ m : Fin 5, add8 (w β') (w β) ((m : ℕ) - 3) ∈ signed posE8 → (m : ℕ) = 3 ∨ (m : ℕ) = 4) →
      ∀ d ∈ pdWeightSpace I hT.isTorus β.1, ∀ e ∈ pdWeightSpace I hT.isTorus β'.1, ⁅d, e⁆ = 0 → d = 0 ∨ e = 0 := fun β β' h1 h2 h3 h4 d hd e he hbr => by
    by_contra! h0
    have hl0 : ∀ (μ : rootSet I hT.isTorus) (m : ℤ), μ.1 = β'.1 - m • β.1 → m = 0 ∨ m = -1 := fun μ m hμ => by
      have h5 := hadd β' β μ (-m) (by rw [hμ, neg_smul, sub_eq_add_neg])
      have h6 := hW μ
      rw [hμ, map_sub, map_zsmul, hW, hW, h2, h3, smul_eq_mul, mul_one] at h6
      have h7 := last11 _ (hmem μ)
      have h8 : (((3 - m).toNat : ℕ) : ℤ) = 3 - m := Int.toNat_of_nonneg (by omega)
      have h9 := h4 ⟨(3 - m).toNat, by omega⟩ (by
        rw [show (((⟨(3 - m).toNat, by omega⟩ : Fin 5) : ℕ) : ℤ) - 3 = -m by change (((3 - m).toNat : ℕ) : ℤ) - 3 = -m; omega, ← h5]; exact hmem μ)
      change (3 - m).toNat = 3 ∨ (3 - m).toNat = 4 at h9
      omega
    have hp1 := hl0 ⟨_, refl_mem (hred := hred) β.2 β'.2⟩ (cor hred hT β.1 β'.1) rfl
    have hp2 := hl0 ⟨_, refl_mem (hred := hred) β.2 θ.2⟩ (cor hred hT β.1 β'.1 + 1) (by
      change θ.1 - cor hred hT β.1 θ.1 • β.1 = _
      rw [← h1, map_add, cor_self hred hT β.2, add_smul, add_smul, two_smul, one_smul]; abel)
    have hW2 : ∀ (m m' : ℤ), m + m' = 3 → m • β'.1 + m' • β.1 ∉ rootSet I hT.isTorus := fun m m' hm hmem' => by
      have h5 := hlev _ hmem'
      rw [map_add, map_zsmul, map_zsmul, hW, hW, h2, h3, smul_eq_mul, smul_eq_mul] at h5
      omega
    refine (lie_ne_zero_of_add_mem I hred hT β.2 β'.2 (by rw [add_comm, h1]; exact θ.2) (show cor hred hT β.1 β'.1 = -1 by omega) ?_ ?_ hd h0.1 he h0.2).2 hbr
    · have := hW2 1 2 (by norm_num); rwa [one_smul] at this
    · have := hW2 2 1 (by norm_num); rwa [one_smul] at this
  have hone : ∀ β : rootSet I hT.isTorus, ∃ e, pdWeightSpace I hT.isTorus β.1 = Submodule.span k {e} := fun β => by
    obtain ⟨e, he⟩ := finrank_eq_one_iff'.1 (finrank_pdWeightSpace_eq_one_of_mem_rootSet I hred hT β.1 β.2)
    refine ⟨e, le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 e.2)⟩
    obtain ⟨r, hr⟩ := he.2 ⟨x, hx⟩
    exact Submodule.mem_span_singleton.2 ⟨r, congrArg Subtype.val hr⟩
  -- the vector `w`
  have hstep : ∀ β δ : CharLattice k I, (∀ (θ : Cocharacter k (Spec[k] A)) (hθ : CocharFactorsThrough I θ), ptHom ψ (upper 1) ∈ parSubgroup k k θ → cocharLatticeOf I θ hθ β ≤ cocharLatticeOf I θ hθ δ) →
      ∀ s, cw hred hT a datE8 s β ≤ cw hred hT a datE8 s δ := fun β δ h1 s => by
    obtain ⟨ϑ, hϑ, hϑe⟩ := exists_cocharLatticeOf_eq I hT.isTorus (cw hred hT a datE8 s)
    have := h1 ϑ hϑ (hpar s ϑ hϑ hϑe)
    rwa [hϑe] at this
  have hX : ∀ l : List ℤ, val X11 l = -26 * l.getD 0 0 + 2 * l.getD 1 0 + 2 * l.getD 2 0 + 2 * l.getD 3 0 + 2 * l.getD 4 0 + 2 * l.getD 5 0 + 2 * l.getD 6 0 + 12 * l.getD 7 0 := fun l => by
    rw [val, Fin.sum_univ_eight]
    change l.getD 0 0 * -26 + l.getD 1 0 * 2 + l.getD 2 0 * 2 + l.getD 3 0 * 2 + l.getD 4 0 * 2 + l.getD 5 0 * 2 + l.getD 6 0 * 2 + l.getD 7 0 * 12 = _
    ring
  have height : ∀ β δ : rootSet I hT.isTorus, (w β).getD 0 0 = (w δ).getD 0 0 → Γ δ.1 = Γ β.1 + 2 * (11 ^ i : ℕ) → (∀ s, cw hred hT a datE8 s β.1 ≤ cw hred hT a datE8 s δ.1) →
      (w δ).getD 7 0 = (w β).getD 7 0 := fun β δ h1 h2 h3 => by
    rw [hΓ, hΓ, ← add_mul] at h2
    have h4 := mul_right_cancel₀ hq'.ne' h2
    rw [hX, hX] at h4
    have h5 := fun s : Fin 8 => h3 s
    simp only [← hwg] at h5
    have e1 : (w β).getD 1 0 ≤ (w δ).getD 1 0 := h5 1
    have e2 : (w β).getD 2 0 ≤ (w δ).getD 2 0 := h5 2
    have e3 : (w β).getD 3 0 ≤ (w δ).getD 3 0 := h5 3
    have e4 : (w β).getD 4 0 ≤ (w δ).getD 4 0 := h5 4
    have e5 : (w β).getD 5 0 ≤ (w δ).getD 5 0 := h5 5
    have e6 : (w β).getD 6 0 ≤ (w δ).getD 6 0 := h5 6
    have e7 : (w β).getD 7 0 ≤ (w δ).getD 7 0 := h5 7
    omega
  let U : CharLattice k I → Prop := fun β => β ∈ rootSet I hT.isTorus ∧ cw hred hT a datE8 0 β = 1 ∧ cw hred hT a datE8 7 β = 1
  let av : CharLattice k I → ℤ := fun β => if hβ : β ∈ rootSet I hT.isTorus then val X11 (w ⟨β, hβ⟩) else 0
  have hav : ∀ β : rootSet I hT.isTorus, av β.1 = val X11 (w β) := fun β => dite_eq_left β.2
  have hψL : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k ω := by
    rintro _ ⟨x, rfl⟩
    rw [hψ']; exact limitMapPoints_mem_leviSubgroup ω _
  have hne0 : ∀ {β δ : CharLattice k I}, U β → cocharLatticeOf I ω hω δ = cocharLatticeOf I ω hω β → δ ≠ 0 := fun h1 h2 h0 => by
    rw [h0, map_zero, hωe, h1.2.1] at h2; omega
  obtain ⟨x₀, hx₀, δ, hδU, hδ6, z, hz, hzt⟩ := exists_string_component (p := 11) (i := i) (U := U) (a := av) hred hT hω hγI hγ hψL (fun β hβ => hβ.1)
    (fun β hβ => (hΓ ⟨β, hβ.1⟩).trans (by rw [← hav ⟨β, hβ.1⟩]))
    (fun β δ hβ h1 h2 h3 h4 => by
      have hδ := h2 (hne0 hβ h1)
      have h0 : cw hred hT a datE8 0 δ = 1 := by rw [hωe] at h1; exact h1.trans hβ.2.1
      have h5 := height ⟨β, hβ.1⟩ ⟨δ, hδ⟩ ((hwg _ 0).trans ((hβ.2.1.trans h0.symm).trans (hwg ⟨δ, hδ⟩ 0).symm)) h3 (hstep β δ h4)
      exact ⟨hδ, h0, (hwg ⟨δ, hδ⟩ 7).symm.trans (h5.trans ((hwg ⟨β, hβ.1⟩ 7).trans hβ.2.2))⟩)
    (fun β δ hβ h1 h2 h3 h4 => by
      have hδ := h2 (hne0 hβ h1)
      have h0 : cw hred hT a datE8 0 δ = 1 := by rw [hωe] at h1; exact h1.trans hβ.2.1
      have h5 := height ⟨δ, hδ⟩ ⟨β, hβ.1⟩ ((hwg ⟨δ, hδ⟩ 0).trans ((h0.trans hβ.2.1.symm).trans (hwg ⟨β, hβ.1⟩ 0).symm)) h3 (hstep δ β h4)
      exact ⟨hδ, h0, (hwg ⟨δ, hδ⟩ 7).symm.trans (h5.symm.trans ((hwg ⟨β, hβ.1⟩ 7).trans hβ.2.2))⟩)
    (β₀ := β₀.1) ⟨β₀.2, by rw [← hwg, hβ₀]; rfl, by rw [← hwg, hβ₀]; rfl⟩
    (fun β hβ => by
      rw [hav ⟨β, hβ.1⟩, hav, hβ₀]
      exact (last11 _ (hmem ⟨β, hβ.1⟩)).2.2.2.2 ((hwg _ 0).trans hβ.2.1) ((hwg _ 7).trans hβ.2.2))
    (by rw [hav, hβ₀]; decide) (by rw [hav, hβ₀]; decide)
  have hv0 : av β₀.1 = -4 := by rw [hav, hβ₀]; rfl
  have hδ2 : δ = b₁.1 ∨ δ = b₂.1 := by
    have h1 : val X11 (w ⟨δ, hδU.1⟩) = 2 := by rw [← hav, hδ6, hv0]; rfl
    rcases (last11 _ (hmem ⟨δ, hδU.1⟩)).2.2.2.1 ((hwg _ 0).trans hδU.2.1) h1 with h2 | h2 | h2
    · exact .inl (congrArg Subtype.val (hinj ⟨δ, hδU.1⟩ b₁ (h2.trans hb₁.symm)))
    · exact .inr (congrArg Subtype.val (hinj ⟨δ, hδU.1⟩ b₂ (h2.trans hb₂.symm)))
    · have h3 := (hwg ⟨δ, hδU.1⟩ 7).trans hδU.2.2
      rw [h2] at h3
      exact absurd h3 (by decide)
  have hx₀1 : x₀ ∈ Wge hT hω 1 := mem_Wge hT (by rw [hW, hβ₀]; decide) hx₀
  have hcomp : torusWeightProj I hT.isTorus δ (E (3 * 11 ^ i) x₀) ≠ 0 := by
    intro h0
    refine hz (IsOps.ext_dual (k := k) fun f => ?_)
    have h1 := hE.coeff_eq (f := f ∘ₗ torusWeightProj I hT.isTorus δ) (v := x₀) (q := Polynomial.C (f z) * Polynomial.X ^ (3 * 11 ^ i)) (fun t => by
      have h2 := Ad_limit_sub_mem (hT := hT) hred hω (hφ' (SLHopf.pt (upper t))) hx₀1
      rw [← hψ'] at h2
      have h3 : torusWeightProj I hT.isTorus δ (Ad (ptHom φ' (upper t)) x₀ - Ad (ptHom ψ (upper t)) x₀) = 0 :=
        (mem_iSup_pdWeightSpace_iff I hT.isTorus _ _).1 h2 δ (by rw [hωe, hδU.2.1]; norm_num)
      rw [map_sub, sub_eq_zero] at h3
      change f (torusWeightProj I hT.isTorus δ (Ad (ptHom φ' (upper t)) x₀)) = _
      rw [h3, hzt, map_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]) (3 * 11 ^ i)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, LinearMap.comp_apply, h0, map_zero] at h1
    rw [h1, map_zero]
  refine false_of_top_two (p := 11) (I := I) hred hT hω hγI hE hlev hφ' hφγ (by decide) (i := i) (i' := i') (a₁ := a₁.1) (a₂ := a₂.1) (b₁ := b₁.1) (b₂ := b₂.1) (by rw [hW, ha₁]; rfl) (by rw [hW, ha₂]; rfl)
    (fun β hβ _ => ⟨_, (hΓ ⟨β, hβ⟩).trans (mul_comm _ _)⟩) (fun β hβ h1 h2 => ?_) (fun β hβ h1 m hm h2 => ?_) b₁.2 b₂.2 ⟨by rw [hW, hb₁]; rfl, by rw [hΓ, hb₁]; rfl⟩ ⟨by rw [hW, hb₂]; rfl, by rw [hΓ, hb₂]; rfl⟩
    (fun β hβ h1 h2 => ?_) (hone b₁) (hone b₂) (hzero b₁ a₂ (by rw [hb₁]; rfl) (by rw [ha₂]; rfl) (by rw [hb₁, ha₂]; decide +kernel))
    (hzero b₂ a₁ (by rw [hb₂]; rfl) (by rw [ha₁]; rfl) (by rw [hb₂, ha₁]; decide +kernel)) hθ₁ hθ₂ (hone θ)
    (hpair b₁ a₁ hθ₁ (by rw [hb₁]; rfl) (by rw [ha₁]; rfl) (by rw [hb₁, ha₁]; decide +kernel)) (hpair b₂ a₂ hθ₂ (by rw [hb₂]; rfl) (by rw [ha₂]; rfl) (by rw [hb₂, ha₂]; decide +kernel))
    ⟨E (3 * 11 ^ i) x₀, ops_Wge hT hω hE hφ' hx₀1 _, ?_, ?_, ?_⟩ hne'
  · obtain ⟨h3, ⟨z, h4⟩, h5⟩ := (last11 _ (hmem ⟨β, hβ⟩)).2.2.1 (by rw [← hW]; exact h1)
    rw [hΓ ⟨β, hβ⟩] at h2
    push_cast at h2
    have hii : i' = i := by
      rcases lt_trichotomy i' i with h6 | h6 | h6
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h6
        exfalso
        have h7 : (11 : ℤ) ^ i' ≠ 0 := by positivity
        have h8 : val X11 (w ⟨β, hβ⟩) * 11 ^ m * 11 = 20 := mul_right_cancel₀ h7 (by rw [pow_add, pow_add, pow_one] at h2; linear_combination h2)
        omega
      · exact h6
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h6
        exfalso
        have h7 : (11 : ℤ) ^ i ≠ 0 := by positivity
        have h8 : val X11 (w ⟨β, hβ⟩) = 220 * 11 ^ m := mul_right_cancel₀ h7 (by rw [pow_add, pow_add, pow_one] at h2; linear_combination h2)
        have h9 : (1 : ℤ) ≤ 11 ^ m := one_le_pow₀ (by norm_num)
        omega
    refine ⟨hii, ?_⟩
    rcases h5 (mul_right_cancel₀ (show (11 : ℤ) ^ i ≠ 0 by positivity) (by rw [h2, hii]; ring)) with h6 | h6
    · exact .inl (congrArg Subtype.val (hinj ⟨β, hβ⟩ a₁ (h6.trans ha₁.symm)))
    · exact .inr (congrArg Subtype.val (hinj ⟨β, hβ⟩ a₂ (h6.trans ha₂.symm)))
  · obtain ⟨h3, ⟨z, h4⟩, -⟩ := (last11 _ (hmem ⟨β, hβ⟩)).2.2.1 (by rw [← hW]; exact h1)
    rw [hΓ ⟨β, hβ⟩] at h2
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    have h5 : (20 : ℤ) < val X11 (w ⟨β, hβ⟩) := by
      refine lt_of_mul_lt_mul_right ?_ hq'.le
      rw [h2]; push_cast; linarith
    have h8 : (((z - 10).toNat : ℕ) : ℤ) = z - 10 := Int.toNat_of_nonneg (by omega)
    refine ⟨(z - 10).toNat, by omega, by omega, ?_⟩
    have h7 : (m : ℤ) = ((11 ^ i : ℕ) : ℤ) * (z - 10) := by rw [h4] at h2; push_cast at h2 ⊢; linarith
    rw [← h8] at h7; exact_mod_cast h7
  · have h3 := (last11 _ (hmem ⟨β, hβ⟩)).2.2.2.1 (by rw [← hW]; exact h1) (mul_right_cancel₀ hq'.ne' (by rw [← hΓ]; exact h2))
    rcases h3 with h3 | h3 | h3
    · exact .inl (congrArg Subtype.val (hinj ⟨β, hβ⟩ b₁ (h3.trans hb₁.symm)))
    · exact .inr (.inl (congrArg Subtype.val (hinj ⟨β, hβ⟩ b₂ (h3.trans hb₂.symm))))
    · exact .inr (.inr fun d hd => ⟨hzero ⟨β, hβ⟩ a₁ (by rw [h3]; rfl) (by rw [ha₁]; rfl) (by rw [h3, ha₁]; decide +kernel) d hd,
        hzero ⟨β, hβ⟩ a₂ (by rw [h3]; rfl) (by rw [ha₂]; rfl) (by rw [h3, ha₂]; decide +kernel) d hd⟩)
  · have h1 := ops_wt hE hφγ (wt_of_mem hT hγI hx₀) (3 * 11 ^ i)
    rwa [show cocharLatticeOf I γ hγI β₀.1 + 2 * ((3 * 11 ^ i : ℕ) : ℤ) = 2 * ((11 ^ i : ℕ) : ℤ) by
      rw [show cocharLatticeOf I γ hγI β₀.1 = _ from hΓ β₀, ← hav, hv0]; push_cast; ring] at h1
  · have h1 := hE.comp_upper (11 ^ i * 9) (11 ^ i * 3) x₀
    rw [← mul_add, cast_choose_pow, show (((9 + 3 : ℕ).choose 3 : ℕ) : k) = ((11 * 20 : ℕ) : k) from rfl, Nat.cast_mul, CharP.cast_eq_zero k 11, zero_mul, zero_smul] at h1
    rw [mul_comm 3]; exact h1
  · rcases hδ2 with h1 | h1 <;> rw [h1] at hcomp
    · exact .inl hcomp
    · exact .inr hcomp

end Eleven

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
