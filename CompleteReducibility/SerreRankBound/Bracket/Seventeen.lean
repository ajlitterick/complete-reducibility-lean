/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Bracket.Chain
import CompleteReducibility.SerreRankBound.Bracket.E8
import CompleteReducibility.SerreRankBound.Bracket.Top

/-!
# Serre's theorem for subgroups of type `A₁`: type `E₈` in characteristic `17`

* `gcr_E8_seventeen`: **the image of every homomorphism from `SL₂` to a simply connected group of type `E₈` in characteristic `17` is completely reducible.** No
  classification of subgroups is used.
* `serreA1_E8_seventeen`: the same as a `SerreBound.SerreA1`.

The finite computations are in `Bracket.E8`, where the argument is described. `values_of_chain` determines the values of the simple roots, and `false_of_values` is the case which is left.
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

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

theorem getD_ofFn {α : Type*} {r : ℕ} (f : Fin r → α) (s : Fin r) (d : α) : (List.ofFn f).getD s d = f s := by simp

/-- The reflection of a root in a root is a root. -/
theorem refl_mem {δ ρ : CharLattice k I} (hδ : δ ∈ rootSet I hT.isTorus) (hρ : ρ ∈ rootSet I hT.isTorus) : ρ - cor hred hT δ ρ • δ ∈ rootSet I hT.isTorus := by
  have h2 : ((reductiveRootDatum I hred hT).reflectionPerm ⟨δ, hδ⟩ ⟨ρ, hρ⟩).1 = ρ - cor hred hT δ ρ • δ :=
    ((reductiveRootDatum I hred hT).root_reflectionPerm ⟨δ, hδ⟩ ⟨ρ, hρ⟩).trans ((reductiveRootDatum I hred hT).reflection_apply ⟨δ, hδ⟩ _)
  rw [← h2]; exact Subtype.property _

variable {b : (reductiveRootDatum I hred hT).Base} {a : Fin 8 → rootSet I hT.isTorus}

theorem mc_E8 (β : rootSet I hT.isTorus) (s : Fin 8) : mc hred hT a datE8 β s = cw hred hT a datE8 s β.1 := by
  rw [mc, show ((datE8.d : ℕ) : ℤ) = 1 from by decide, Int.ediv_one]

section Seventeen
variable [CharP k 17]

set_option maxHeartbeats 1000000 in
/-- **The values of the simple roots.** -/
theorem values_of_chain (h : IsLabelled b a datE8) (hss : IsSemisimpleGroup I hred hT) {c γ : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) (hγI : CocharFactorsThrough I γ)
    {ψ : A →ₐc[k] SLHopf k (Fin 2)} (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s) (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c)
    (hca : ∀ j, 0 ≤ cocharLatticeOf I c hc (a j).1) (hγa : ∀ j, cocharLatticeOf I c hc (a j).1 = 0 → 0 ≤ cocharLatticeOf I γ hγI (a j).1)
    (hpar : ∀ (j : Fin 8) (θ : Cocharacter k (Spec[k] A)) (hθ : CocharFactorsThrough I θ), cocharLatticeOf I θ hθ = cw hred hT a datE8 j → ptHom ψ (upper 1) ∈ parSubgroup k k θ)
    {n : ℤ} (hn0 : 0 < n) {i : ℕ} {β₀ β₁ β₂ : rootSet I hT.isTorus} (hβ : cocharLatticeOf I c hc β₀.1 = n)
    (hβΓ : cocharLatticeOf I γ hγI β₀.1 = -(2 * (17 - 1 : ℕ) * ((17 : ℕ) : ℤ) ^ i))
    (hr : Reach (Up hred hT a datE8 (cocharLatticeOf I c hc) (cocharLatticeOf I γ hγI) (17 ^ i)) 15 β₀ β₁)
    (hu : Up hred hT a datE8 (cocharLatticeOf I c hc) (cocharLatticeOf I γ hγI) (17 ^ (i + 1)) β₁ β₂) :
    0 < cocharLatticeOf I c hc (a 0).1 ∧ (∀ s, s ≠ 0 → cocharLatticeOf I c hc (a s).1 = 0) ∧ ∀ s, cocharLatticeOf I γ hγI (a s).1 = X17 s * ((17 ^ i : ℕ) : ℤ) := by
  classical
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hD := validE8
  set C := cocharLatticeOf I c hc with hCdef
  set Γ := cocharLatticeOf I γ hγI with hΓdef
  have hq : 0 < 17 ^ i := pow_pos (by norm_num) _
  have hq' : (0 : ℤ) < ((17 ^ i : ℕ) : ℤ) := by exact_mod_cast hq
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := Reach.coeffs h hD hca hγa hq _ hr
  obtain ⟨f1, f2, -, f4, -⟩ := hu.coeffs h hD hca hγa
  let v : rootSet I hT.isTorus → List ℕ := fun β => List.ofFn fun s => (mc hred hT a datE8 β s).toNat
  have hvg' : ∀ β (s : Fin 8), (v β).getD s 0 = (mc hred hT a datE8 β s).toNat := fun β s => getD_ofFn _ s 0
  have hvec : ∀ β : rootSet I hT.isTorus, C β.1 = n → v β ∈ posE8 ∧ ∀ s, mc hred hT a datE8 β s = ((v β).getD s 0 : ℕ) := fun β hβ => by
    have h3' : ∀ j, 0 ≤ cw hred hT a datE8 j β.1 := fun j => mc_nonneg h hD rootList_E8' hca (by rw [hβ]; exact hn0) j
    have h3 := heights_E8'.mem _ (mem_rootList h rootList_E8' β) fun j => by rw [← cw_eq]; exact h3' j
    obtain ⟨l, hl, h4⟩ := List.mem_map.1 h3
    rw [coe_eq_ofFn] at h4
    have h5 : v β = l := by
      have h6 := congrArg (List.map Int.toNat) h4
      rw [List.map_map, List.map_ofFn] at h6
      rw [show v β = List.ofFn (Int.toNat ∘ mc hred hT a datE8 β) from rfl, ← h6]
      exact List.map_id'' (fun _ => rfl) l
    refine ⟨h5 ▸ hl, fun s => ?_⟩
    rw [hvg', mc_E8]
    exact (Int.toNat_of_nonneg (h3' s)).symm
  have hsum : ∀ β : rootSet I hT.isTorus, C β.1 = n → ∑ j, mc hred hT a datE8 β j = ((v β).sum : ℕ) := fun β hβ => by
    rw [show (v β).sum = ∑ s, (mc hred hT a datE8 β s).toNat from List.sum_ofFn, Nat.cast_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [← hvg']; exact (hvec β hβ).2 s
  have hβ₁ : C β₁.1 = n := e0.trans hβ
  have hβ₂ : C β₂.1 = n := hu.1.trans hβ₁
  have hle : ∀ {β β' : rootSet I hT.isTorus}, C β.1 = n → C β'.1 = n → ∀ s, (mc hred hT a datE8 β s ≤ mc hred hT a datE8 β' s ↔ (v β).getD s 0 ≤ (v β').getD s 0) := fun h3 h4 s => by
    rw [(hvec _ h3).2 s, (hvec _ h4).2 s]; exact_mod_cast Iff.rfl
  have heq : ∀ {β β' : rootSet I hT.isTorus}, C β.1 = n → C β'.1 = n → ∀ s, (mc hred hT a datE8 β s = mc hred hT a datE8 β' s ↔ (v β).getD s 0 = (v β').getD s 0) := fun h3 h4 s => by
    rw [(hvec _ h3).2 s, (hvec _ h4).2 s]; exact_mod_cast Iff.rfl
  -- the simple root outside the Levi subgroup
  obtain ⟨j₀, hj₀, hj₀'⟩ : ∃ j, 0 < C (a j).1 ∧ 0 < mc hred hT a datE8 β₀ j := by
    by_contra! hcon
    have h3 := apply_eq_mc h hD C β₀
    refine absurd (hn0.trans_eq (hβ.symm.trans h3)) (not_lt.2 (Finset.sum_nonpos fun j _ => ?_))
    rcases (hca j).eq_or_lt with h4 | h4
    · rw [← h4, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (hcon j h4) h4.le
  have hpos : 0 < (v β₀).getD j₀ 0 := by have := (hvec _ hβ).2 j₀; rw [this] at hj₀'; exact_mod_cast hj₀'
  -- the simple root with a large value
  obtain ⟨g₀, hg₀, hg₀'⟩ : ∃ g, C (a g).1 = 0 ∧ 2 * ((17 ^ i : ℕ) : ℤ) < Γ (a g).1 := by
    by_contra! hG
    have h3 := (heights_E8'.chk _ (hvec _ hβ).1 _ (hvec _ hβ₂).1 (fun j => (hle hβ hβ₂ j).1 ((e1 j).trans (f1 j))) j₀ ((heq hβ hβ₂ _).1 ((e2 _ hj₀).trans (f2 _ hj₀))) hpos).1
    have h4 : ∑ j, (mc hred hT a datE8 β₂ j - mc hred hT a datE8 β₀ j) * Γ (a j).1 = 2 * (17 ^ i : ℕ) * 32 := by
      have h5 : ∑ j, (mc hred hT a datE8 β₂ j - mc hred hT a datE8 β₀ j) * Γ (a j).1 = 2 * (17 ^ i : ℕ) * (15 : ℕ) + 2 * (17 ^ (i + 1) : ℕ) := by
        rw [← e4, ← f4, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h5]; push_cast; ring
    have h5 : ∑ j, (mc hred hT a datE8 β₂ j - mc hred hT a datE8 β₀ j) * Γ (a j).1 ≤ ∑ j, (mc hred hT a datE8 β₂ j - mc hred hT a datE8 β₀ j) * (2 * (17 ^ i : ℕ)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rcases (hca j).eq_or_lt with h6 | h6
      · exact mul_le_mul_of_nonneg_left (hG j h6.symm) (sub_nonneg.2 ((e1 j).trans (f1 j)))
      · rw [(e2 j h6).trans (f2 j h6), sub_self, zero_mul, zero_mul]
    rw [h4, ← Finset.sum_mul, Finset.sum_sub_distrib, hsum _ hβ, hsum _ hβ₂, mul_comm] at h5
    have h6 : (32 : ℤ) ≤ ((v β₂).sum : ℤ) - (v β₀).sum := le_of_mul_le_mul_right h5 (by positivity)
    omega
  have hgj : g₀ ≠ j₀ := fun h => by rw [h] at hg₀; exact hj₀.ne' hg₀
  have hht : (v β₀).sum + 15 ≤ (v β₁).sum := by
    rw [hsum _ hβ, hsum _ hβ₁] at e5; exact_mod_cast e5
  obtain ⟨hcase, hrest⟩ := table17 _ (hvec _ hβ).1 _ (hvec _ hβ₁).1 hht (fun s => (hle hβ hβ₁ s).1 (e1 s)) j₀ g₀ hgj ((heq hβ hβ₁ _).1 (e2 _ hj₀)) ((heq hβ hβ₁ _).1 (e3 _ hg₀ hg₀')) hpos
  -- the other simple roots
  have hC0 : ∀ s, s ≠ j₀ → C (a s).1 = 0 := fun s hs => by
    by_cases hsg : s = g₀
    · rw [hsg]; exact hg₀
    by_contra h3
    have h4 := (heq hβ hβ₁ s).1 (e2 s (lt_of_le_of_ne (hca s) (Ne.symm h3)))
    have h5 := hrest s hs hsg
    omega
  have hx2 : ∀ s, s ≠ j₀ → s ≠ g₀ → Γ (a s).1 = 2 * ((17 ^ i : ℕ) : ℤ) := fun s hs hsg => by
    by_contra h3
    have h4 := Reach.height (n₀ := n) (s := s) h hD hca hγa hq h3 (fun β β' h5 h6 h7 => by
      have h8 := single_E8 _ (hvec _ h5).1 _ (hvec _ h6).1 s fun j hj => (heq h5 h6 j).1 (h7 j hj)
      rw [(hvec _ h5).2 s, (hvec _ h6).2 s]; exact_mod_cast h8) 15 hβ hr
    rw [hsum _ hβ, hsum _ hβ₁, (hvec _ hβ).2 s, (hvec _ hβ₁).2 s] at h4
    have h5 := hrest s hs hsg
    omega
  have hS : Sys 17 i 8 (signed posE8) j₀ fun s => Γ (a s).1 := sys_of_levi (by decide) h hD hss rootList_E8' rootGen_E8 full_E8 hc hγI hγ hψ hγa hpar i hj₀ hC0
  have hval : valN (fun s => Γ (a s).1) (v β₀) = -(32 * ((17 ^ i : ℕ) : ℤ)) := by
    have h3 : valN (fun s => Γ (a s).1) (v β₀) = Γ β₀.1 := by
      rw [apply_eq_mc h hD Γ β₀, valN]
      exact Finset.sum_congr rfl fun s _ => by rw [(hvec β₀ hβ).2 s]
    rw [h3, hβΓ]; push_cast; ring
  obtain ⟨rfl, h3⟩ := values17 (i := i) rfl hq' hcase hS hx2 hg₀' hval
  exact ⟨hj₀, hC0, fun s => congrFun h3 s⟩

set_option maxHeartbeats 1000000 in
/-- **The last case**, by the bracket argument. -/
theorem false_of_values (h : IsLabelled b a datE8) (hss : IsSemisimpleGroup I hred hT) {c γ : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) (hγI : CocharFactorsThrough I γ)
    {φ ψ : A →ₐc[k] SLHopf k (Fin 2)} (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s) (hφ : ∀ x, kPointsPullHom (k := k) φ x ∈ parSubgroup k k c)
    (hψ : ∀ x, kPointsPullHom (k := k) ψ x = limitMapPoints c ⟨kPointsPullHom (k := k) φ x, hφ x⟩) (hcr : GCR (kPointsPullHom (k := k) ψ).range) {i : ℕ}
    (hc0 : 0 < cocharLatticeOf I c hc (a 0).1) (hc' : ∀ s, s ≠ 0 → cocharLatticeOf I c hc (a s).1 = 0)
    (hx : ∀ s, cocharLatticeOf I γ hγI (a s).1 = X17 s * ((17 ^ i : ℕ) : ℤ)) (hn : ¬ GCR (kPointsPullHom (k := k) φ).range) : False := by
  classical
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hD := validE8
  obtain ⟨ω, hω, hωe⟩ := exists_cocharLatticeOf_eq I hT.isTorus (cw hred hT a datE8 0)
  have H := fun x => limit_of_fundamental h hD hc hω hc0 hc' hωe (hφ x) (hψ x)
  set Γ := cocharLatticeOf I γ hγI with hΓdef
  have hq' : (0 : ℤ) < ((17 ^ i : ℕ) : ℤ) := by exact_mod_cast pow_pos (by norm_num) i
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
  have hΓ : ∀ β, Γ β.1 = val X17 (w β) * ((17 ^ i : ℕ) : ℤ) := fun β => by
    rw [← val_scaled, ← val_mc h hD Γ β]
    exact congrArg (fun x => val x (w β)) (funext hx)
  have hW : ∀ β : rootSet I hT.isTorus, cocharLatticeOf I ω hω β.1 = (w β).getD 0 0 := fun β => by rw [hωe]; exact (hwg β 0).symm
  have hlev : ∀ α ∈ rootSet I hT.isTorus, cocharLatticeOf I ω hω α ≤ 2 := fun α hα => by rw [hW ⟨α, hα⟩]; exact (last17 _ (hmem _)).1
  obtain ⟨φ', hφ', -, htor, i', f, q, hfq, hne⟩ := exists_normal_form (p := 17) hred hT hω (by decide) hlev φ ψ (fun x => (H x).choose) (fun x => (H x).choose_spec) hcr hn
  have hrat : IsRational (adAct φ') := fun f v => by
    obtain ⟨F, hF⟩ := isRational_AdRep (k := k) (A := A) f v
    exact ⟨φ' F, fun g => hF _⟩
  obtain ⟨N, hN, -⟩ := exists_polyLE_mat hrat
  obtain ⟨E, hE⟩ := exists_isOps hN
  have hne' : E (17 ^ i' * (17 - 1)) (cocharDer k ω) ≠ 0 := fun h0 => hne (by
    rw [hE.coeff_eq (f := f) (v := cocharDer k ω) hfq, mul_comm, h0, map_zero])
  -- the two roots
  obtain ⟨βt, hβt⟩ := hsur [1, 3, 3, 5, 4, 3, 2, 1] (by decide +kernel)
  obtain ⟨β₁, hβ₁⟩ := hsur [1, 0, 1, 1, 1, 1, 1, 1] (by decide +kernel)
  obtain ⟨β₃, hβ₃⟩ := hsur [2, 3, 4, 6, 5, 4, 3, 2] (by decide +kernel)
  have ct : ∀ s : Fin 8, cw hred hT a datE8 s βt.1 = [1, 3, 3, 5, 4, 3, 2, 1].getD s 0 := fun s => by rw [← hwg, hβt]
  have c1 : ∀ s : Fin 8, cw hred hT a datE8 s β₁.1 = [1, 0, 1, 1, 1, 1, 1, 1].getD s 0 := fun s => by rw [← hwg, hβ₁]
  have c3 : ∀ s : Fin 8, cw hred hT a datE8 s β₃.1 = [2, 3, 4, 6, 5, 4, 3, 2].getD s 0 := fun s => by rw [← hwg, hβ₃]
  have hadd : β₃.1 = βt.1 + β₁.1 := by
    refine h.lab_injective hss (funext fun s => ?_)
    have h1 := fun β => apply_eq_mc h hD ((Pi.evalAddMonoidHom (fun _ => ℤ) s).comp (lab hred hT a : CharLattice k I →+ Fin 8 → ℤ)) β
    rw [map_add, Pi.add_apply]
    refine (h1 β₃).trans (Eq.trans ?_ (congrArg₂ (· + ·) (h1 βt) (h1 β₁)).symm)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_mul, mc_E8, mc_E8, mc_E8, ct, c1, c3]
    congr 1
    fin_cases j <;> rfl
  refine false_of_top (p := 17) hred hT hω hγI hE hlev hφ' (fun s => (htor s).trans (hγ s)) (i := i) (i' := i') (βt := βt.1) (β₁ := β₁.1) (by rw [hW, hβt]; rfl)
    (fun β hβ h1 h2 => ?_) (fun β hβ h1 m hm h2 => ?_) (fun β hβ h1 h2 => ?_) (fun d hd e he he0 hbr => ?_) hne'
  · obtain ⟨h3, ⟨z, h4⟩, h5⟩ := (last17 _ (hmem ⟨β, hβ⟩)).2.1 (by rw [← hW]; exact h1)
    rw [hΓ ⟨β, hβ⟩] at h2
    push_cast at h2
    have hii : i' = i := by
      rcases lt_trichotomy i' i with h6 | h6 | h6
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h6
        exfalso
        have h7 : (17 : ℤ) ^ i' ≠ 0 := by positivity
        have h8 : val X17 (w ⟨β, hβ⟩) * 17 ^ m * 17 = 32 := mul_right_cancel₀ h7 (by rw [pow_add, pow_add, pow_one] at h2; linear_combination h2)
        omega
      · exact h6
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h6
        exfalso
        have h7 : (17 : ℤ) ^ i ≠ 0 := by positivity
        have h8 : val X17 (w ⟨β, hβ⟩) = 544 * 17 ^ m := mul_right_cancel₀ h7 (by rw [pow_add, pow_add, pow_one] at h2; linear_combination h2)
        have h9 : (1 : ℤ) ≤ 17 ^ m := one_le_pow₀ (by norm_num)
        omega
    refine ⟨hii, congrArg Subtype.val (hinj ⟨β, hβ⟩ βt ?_)⟩
    rw [hβt]
    refine h5 (mul_right_cancel₀ (show (17 : ℤ) ^ i ≠ 0 by positivity) ?_)
    rw [h2, hii]; ring
  · obtain ⟨h3, ⟨z, h4⟩, -⟩ := (last17 _ (hmem ⟨β, hβ⟩)).2.1 (by rw [← hW]; exact h1)
    rw [hΓ ⟨β, hβ⟩] at h2
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    have h5 : (32 : ℤ) < val X17 (w ⟨β, hβ⟩) := by
      refine lt_of_mul_lt_mul_right ?_ hq'.le
      rw [h2]; push_cast; linarith
    have h6 : val X17 (w ⟨β, hβ⟩) = 34 := by omega
    rw [h6] at h2
    refine ⟨1, one_pos, by norm_num, ?_⟩
    have h7 : (m : ℤ) = ((17 ^ i : ℕ) : ℤ) := by push_cast at h2 ⊢; linarith
    rw [mul_one]; exact_mod_cast h7
  · refine congrArg Subtype.val (hinj ⟨β, hβ⟩ β₁ ?_)
    rw [hβ₁]
    refine (last17 _ (hmem ⟨β, hβ⟩)).2.2.1 (by rw [← hW]; exact h1) (mul_right_cancel₀ hq'.ne' ?_)
    rw [← hΓ]; exact h2
  · by_contra hd0
    -- the pairing of the two roots
    have hl0 : ∀ (μ : rootSet I hT.isTorus) (m : ℤ), μ.1 = βt.1 - m • β₁.1 → 1 - m = 1 ∨ 1 - m = 2 := fun μ m hμ => by
      have h1 : ∀ s : Fin 8, (w μ).getD s 0 = [1, 3, 3, 5, 4, 3, 2, 1].getD s 0 - m * [1, 0, 1, 1, 1, 1, 1, 1].getD s 0 := fun s => by
        rw [hwg, hμ, map_sub, map_zsmul, ct, c1, smul_eq_mul]
      have h2 := (last17 _ (hmem μ)).2.2.2
      have a0 : (w μ).getD 0 0 = 1 - m * 1 := h1 0
      have a1 : (w μ).getD 1 0 = 3 - m * 0 := h1 1
      have a2 : (w μ).getD 2 0 = 3 - m * 1 := h1 2
      have a3 : (w μ).getD 3 0 = 5 - m * 1 := h1 3
      rw [a0, a1, a2, a3] at h2
      have h3 := h2 (by ring) (by ring) (by ring)
      rwa [mul_one] at h3
    have hp1 := hl0 ⟨_, refl_mem (hred := hred) β₁.2 βt.2⟩ (cor hred hT β₁.1 βt.1) rfl
    have hp2 := hl0 ⟨_, refl_mem (hred := hred) β₁.2 β₃.2⟩ (cor hred hT β₁.1 βt.1 + 1) (by
      change β₃.1 - cor hred hT β₁.1 β₃.1 • β₁.1 = _
      rw [hadd, map_add, cor_self hred hT β₁.2, add_smul, add_smul, two_smul, one_smul]; abel)
    have hpair : cor hred hT β₁.1 βt.1 = -1 := by omega
    have hW2 : ∀ (m m' : ℤ), m + m' = 3 → m • βt.1 + m' • β₁.1 ∉ rootSet I hT.isTorus := fun m m' hm hmem' => by
      have h1 := hlev _ hmem'
      have h2 : cocharLatticeOf I ω hω βt.1 = 1 := by rw [hW, hβt]; rfl
      have h3 : cocharLatticeOf I ω hω β₁.1 = 1 := by rw [hW, hβ₁]; rfl
      rw [map_add, map_zsmul, map_zsmul, h2, h3, smul_eq_mul, smul_eq_mul] at h1
      omega
    refine (lie_ne_zero_of_add_mem I hred hT β₁.2 βt.2 (hadd ▸ β₃.2) hpair ?_ ?_ hd hd0 he he0).2 hbr
    · have := hW2 1 2 (by norm_num); rwa [one_smul] at this
    · have := hW2 2 1 (by norm_num); rwa [one_smul] at this

end Seventeen

/-- **Type `E₈`, characteristic `17`**: the image of every homomorphism from `SL₂` to a simply connected group of type `E₈` is completely reducible. -/
theorem gcr_E8_seventeen {k : Type u} [Field k] [IsAlgClosed k] [CharP k 17] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
    (hred : IsReductive k (Spec[k] A)) (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I) (hsc : IsSimplyConnected I hred hT)
    (hty : IsOfDynkinType I hred hT .E8) (φ : A →ₐc[k] SLHopf k (Fin 2)) : GCR (kPointsPullHom (k := k) φ).range := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  by_contra hn
  obtain ⟨J, _, _, hJ, b, a, c, hc, ψ, γ, hγJ, n, i, hssJ, h, hirr, hγ, hn0, hca, hγa, -, hpar, ⟨hφ, hψ⟩, hch⟩ :=
    exists_generic_chain_hom (p := 17) cartE8 validE8 rootList_E8' hsc.isSemisimpleGroup hty (by decide) φ hn
  obtain ⟨β₀, β₁, β₂, β₃, hβ, hβΓ, hr, hu, -⟩ := hch 15 0 (by norm_num)
  obtain ⟨h1, h2, h3⟩ := values_of_chain h hssJ hc hγJ hγ hirr.1 hca hγa hpar hn0 hβ hβΓ hr hu
  exact false_of_values h hssJ hc hγJ hγ hφ hψ (hirr.gcr hred) h1 h2 h3 hn

/-- The same as a statement about all simply connected groups of this type. -/
theorem serreA1_E8_seventeen (k : Type u) [Field k] [IsAlgClosed k] [CharP k 17] : SerreBound.SerreA1 k .E8 :=
  fun _ _ _ _ _ hred I _ _ hT hsc hty φ => gcr_E8_seventeen hred I hT hsc hty φ

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
