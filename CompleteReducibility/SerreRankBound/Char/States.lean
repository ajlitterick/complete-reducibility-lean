/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Char.Lists

/-!
# A chain of roots with all relations

* `Chain`: a chain of `p - 2` steps of value `2 q` and one step of value `2 p q` on a level, in terms of vectors of coefficients.
* `exists_situation`: if the image of a homomorphism from `SL₂` to a simple group is not completely reducible, there is a chain, and the values of the simple roots satisfy the relations `Sys` and `Lis`. The
  hypotheses on the heights guarantee that there is only one simple root outside the Levi subgroup.
-/

open CategoryTheory AlgebraicGeometry WithConv SL2Poly SL2Restricted SL2Restricted.IsRestricted SL2Ext Module.End
open scoped TensorProduct

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

open IntVector Dat IsLabelled LeviProjection SerreBound LinearlyReductiveExtension LevelCohomology LevelModule DiagonalCocharacter
open _root_.AlgebraicGeometry.GroupScheme.SerreRankBound.Graded
open SL2Hom (ptHom)

/-- A step of value `2 q` between vectors of natural numbers. -/
def StpN (r : ℕ) (j : Fin r) (x : Fin r → ℤ) (q : ℤ) (l l' : List ℕ) : Prop := l'.getD j 0 = l.getD j 0 ∧ (∀ s : Fin r, l.getD s 0 ≤ l'.getD s 0) ∧ valN x l' = valN x l + 2 * q

/-- A chain `c 0, …, c (p - 2), l₂` on a level. The field `short` is the consequence of `no_short_level`. -/
structure Chain (p i r : ℕ) (P : List (List ℕ)) (j : Fin r) (x : Fin r → ℤ) (c : ℕ → List ℕ) (l₂ : List ℕ) : Prop where
  nonneg : ∀ s, s ≠ j → 0 ≤ x s
  mem : ∀ s ≤ p - 2, c s ∈ P
  mem₂ : l₂ ∈ P
  pos : 0 < (c 0).getD j 0
  first : valN x (c 0) = -(2 * (p - 1 : ℕ) * (p ^ i : ℕ))
  step : ∀ s < p - 2, StpN r j x (p ^ i : ℕ) (c s) (c (s + 1))
  last : StpN r j x (p * (p ^ i : ℕ)) (c (p - 2)) l₂
  short : ∀ f : List ℤ → ℤ, (∀ l ∈ signed P, l.getD j 0 = (((c 0).getD j 0 : ℕ) : ℤ) → val x l = f l * (p ^ i : ℕ)) →
    ((signed P).filter fun l => l.getD j 0 = (((c 0).getD j 0 : ℕ) : ℤ) ∧ f l = -(2 * (p - 1 : ℕ))).length = 1 → (∃ l ∈ signed P, l.getD j 0 = (((c 0).getD j 0 : ℕ) : ℤ) ∧ f l = -(2 * (p - 1 : ℕ) + 4)) →
    (∀ l ∈ signed P, l.getD j 0 = (((c 0).getD j 0 : ℕ) : ℤ) → f l ≠ -(2 * (p - 1 : ℕ) + 6)) → False

section Group
variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

/-- A chain as a sequence. -/
theorem Reach.exists_seq {ι : Type*} {R : ι → ι → Prop} (s : ℕ) : ∀ {β β' : ι}, Reach R s β β' → ∃ f : ℕ → ι, f 0 = β ∧ f s = β' ∧ ∀ t < s, R (f t) (f (t + 1)) := by
  induction s with
  | zero => rintro β _ rfl; exact ⟨fun _ => β, rfl, rfl, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | succ s ih =>
    rintro β β' ⟨δ, h1, h2⟩
    obtain ⟨f, h3, h4, h5⟩ := ih h1
    refine ⟨fun t => if t ≤ s then f t else β', by simp [h3], by simp, fun t ht => ?_⟩
    rcases (Nat.lt_succ_iff.1 ht).eq_or_lt with rfl | h6
    · simp [h4, h2]
    · simp [h6.le, Nat.succ_le_of_lt h6, h5 t h6]

set_option maxHeartbeats 1000000 in
/-- **Reduction to chains.** -/
theorem exists_situation {p : ℕ} [Fact p.Prime] [CharP k p] {t : SimpleDynkinType} {D : Dat} (hCt : ∀ i j, t.cartanMatrix i j = D.cart t.rank i j) (hD : D.Valid t.rank)
    {L : List (List ℤ)} {N₀ : ℕ} (hL : RootList D t.rank L N₀) (hG : RootGen D t.rank L) {P : List (List ℕ)} {r₀ r₁ : ℕ} (hP : Heights D t.rank L P r₀ r₁)
    (hF : Full D t.rank L P) (hz : zer t.rank ∉ signed P)
    (hP2 : ∀ l ∈ P, ∀ l' ∈ P, l.sum + 2 * (p - 1) ≤ l'.sum → (∀ s : Fin t.rank, l.getD s 0 ≤ l'.getD s 0) → ∀ j s : Fin t.rank, s ≠ j → l.getD j 0 = l'.getD j 0 → l.getD s 0 ≠ l'.getD s 0)
    (hP3 : ∀ l ∈ P, ∀ l' ∈ P, l.sum + (p - 2) ≤ l'.sum → (∀ s : Fin t.rank, l.getD s 0 ≤ l'.getD s 0) → ∀ j s : Fin t.rank, s ≠ j → l.getD j 0 = l'.getD j 0 → l.getD s 0 = l'.getD s 0 →
      ∀ g : Fin t.rank, g ≠ j → g ≠ s → l.getD g 0 ≠ l'.getD g 0)
    (hss : IsSemisimpleGroup I hred hT) (hty : IsOfDynkinType I hred hT t) (h2 : Odd p) (φ : A →ₐc[k] SLHopf k (Fin 2)) (hn : ¬ GCR (kPointsPullHom (k := k) φ).range) :
    ∃ (i : ℕ) (x : Fin t.rank → ℤ) (j : Fin t.rank) (c : ℕ → List ℕ) (l₂ : List ℕ), Sys p i t.rank (signed P) j x ∧ Lis p i t.rank (signed P) j x ∧ Chain p i t.rank P j x c l₂ := by
  classical
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    rcases this.eq_or_lt with h | h
    · rw [← h] at h2; exact absurd h2 (by decide)
    · exact h
  obtain ⟨J, _, _, hJ, b, a, c, hc, ψ, γ, hγJ, n, i, hssJ, h, hirr, hγ, hn0, hca, hγa, hlink, hpar, hch⟩ := exists_generic_chain hCt hD hL hss hty h2 φ hn
  obtain ⟨β₀, β₁, β₂, β₃, hβ, hβΓ, hr, hu, -⟩ := hch (p - 2) 0 (by omega)
  set C := cocharLatticeOf J c hc with hCdef
  set Γ := cocharLatticeOf J γ hγJ with hΓdef
  have hq : 0 < p ^ i := pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := Reach.coeffs h hD hca hγa hq _ hr
  obtain ⟨f1, f2, -, f4, -⟩ := hu.coeffs h hD hca hγa
  have hd : (0 : ℤ) < D.d := by exact_mod_cast hD.dpos
  let x : Fin t.rank → ℤ := fun s => Γ (a s).1
  let v : rootSet J hJ.isTorus → List ℕ := fun β => List.ofFn fun s => (mc hred hJ a D β s).toNat
  have hvg' : ∀ β (s : Fin t.rank), (v β).getD s 0 = (mc hred hJ a D β s).toNat := fun β s => by simp [v]
  have hvec : ∀ β : rootSet J hJ.isTorus, C β.1 = n → v β ∈ P ∧ ∀ s, mc hred hJ a D β s = ((v β).getD s 0 : ℕ) := fun β hβ => by
    have h3' : ∀ j, 0 ≤ cw hred hJ a D j β.1 := fun j => mc_nonneg h hD hL hca (by rw [hβ]; exact hn0) j
    have h3 := hP.mem _ (mem_rootList h hL β) fun j => by rw [← cw_eq]; exact h3' j
    obtain ⟨l, hl, h4⟩ := List.mem_map.1 h3
    rw [coe_eq_ofFn] at h4
    have h5 : v β = l := by
      have h6 := congrArg (List.map Int.toNat) h4
      rw [List.map_map, List.map_ofFn] at h6
      rw [show v β = List.ofFn (Int.toNat ∘ mc hred hJ a D β) from rfl, ← h6]
      exact List.map_id'' (fun _ => rfl) l
    refine ⟨h5 ▸ hl, fun s => ?_⟩
    rw [hvg']
    exact (Int.toNat_of_nonneg (Int.ediv_nonneg (h3' s) hd.le)).symm
  have hval : ∀ β : rootSet J hJ.isTorus, C β.1 = n → valN x (v β) = Γ β.1 := fun β hβ => by
    rw [apply_eq_mc h hD Γ β, valN]
    exact Finset.sum_congr rfl fun s _ => by rw [(hvec β hβ).2 s]
  have hβ₁ : C β₁.1 = n := e0.trans hβ
  have hβ₂ : C β₂.1 = n := hu.1.trans hβ₁
  have hle : ∀ {β β' : rootSet J hJ.isTorus}, C β.1 = n → C β'.1 = n → ∀ s, (mc hred hJ a D β s ≤ mc hred hJ a D β' s ↔ (v β).getD s 0 ≤ (v β').getD s 0) := fun h3 h4 s => by
    rw [(hvec _ h3).2 s, (hvec _ h4).2 s]; exact_mod_cast Iff.rfl
  have heq : ∀ {β β' : rootSet J hJ.isTorus}, C β.1 = n → C β'.1 = n → ∀ s, (mc hred hJ a D β s = mc hred hJ a D β' s ↔ (v β).getD s 0 = (v β').getD s 0) := fun h3 h4 s => by
    rw [(hvec _ h3).2 s, (hvec _ h4).2 s]; exact_mod_cast Iff.rfl
  -- the simple root outside the Levi subgroup
  obtain ⟨j₀, hj₀, hj₀'⟩ : ∃ j, 0 < C (a j).1 ∧ 0 < mc hred hJ a D β₀ j := by
    by_contra! hcon
    have h3 := apply_eq_mc h hD C β₀
    refine absurd (hn0.trans_eq (hβ.symm.trans h3)) (not_lt.2 (Finset.sum_nonpos fun j _ => ?_))
    rcases (hca j).eq_or_lt with h4 | h4
    · rw [← h4, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (hcon j h4) h4.le
  have hpos : 0 < (v β₀).getD j₀ 0 := by have := (hvec _ hβ).2 j₀; rw [this] at hj₀'; exact_mod_cast hj₀'
  -- values of the simple roots which occur in the first steps
  have hsm : ∀ s, mc hred hJ a D β₀ s ≠ mc hred hJ a D β₁ s → C (a s).1 = 0 ∧ x s ≤ 2 * (p ^ i : ℕ) := fun s hs => by
    have h3 : C (a s).1 = 0 := by by_contra h3; exact hs (e2 s (lt_of_le_of_ne (hca s) (Ne.symm h3)))
    exact ⟨h3, by by_contra h4; exact hs (e3 s h3 (not_le.1 h4))⟩
  have hsm' : ∀ s, mc hred hJ a D β₁ s ≠ mc hred hJ a D β₂ s → C (a s).1 = 0 := fun s hs => by
    by_contra h3; exact hs (f2 s (lt_of_le_of_ne (hca s) (Ne.symm h3)))
  have hsum : ∀ β : rootSet J hJ.isTorus, C β.1 = n → ∑ j, mc hred hJ a D β j = ((v β).sum : ℕ) := fun β hβ => by
    rw [show (v β).sum = ∑ s, (mc hred hJ a D β s).toNat from List.sum_ofFn, Nat.cast_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [← hvg']; exact (hvec β hβ).2 s
  -- there is only one simple root outside the Levi subgroup
  have hjC : ∀ s, s ≠ j₀ → C (a s).1 = 0 := fun s hs => by
    by_contra hs0
    have hs1 : 0 < C (a s).1 := lt_of_le_of_ne (hca s) (Ne.symm hs0)
    by_cases hG : ∃ g, mc hred hJ a D β₁ g ≠ mc hred hJ a D β₂ g ∧ 2 * ((p ^ i : ℕ) : ℤ) < x g
    · obtain ⟨g, hg, hg'⟩ := hG
      have hgC := hsm' g hg
      have h3 : (v β₀).sum + (p - 2) ≤ (v β₁).sum := by
        have h4 := e5
        rw [hsum _ hβ, hsum _ hβ₁] at h4
        exact_mod_cast h4
      exact hP3 _ (hvec _ hβ).1 _ (hvec _ hβ₁).1 h3 (fun s => (hle hβ hβ₁ s).1 (e1 s)) j₀ s hs ((heq hβ hβ₁ _).1 (e2 _ hj₀)) ((heq hβ hβ₁ _).1 (e2 _ hs1)) g
        (fun h => by rw [h] at hgC; exact hj₀.ne' hgC) (fun h => by rw [h] at hgC; exact hs1.ne' hgC) ((heq hβ hβ₁ _).1 (e3 _ hgC hg'))
    · push Not at hG
      have hht : ∀ (β β' : rootSet J hJ.isTorus) (N : ℕ), C β.1 = n → C β'.1 = n → (∀ s, mc hred hJ a D β s ≤ mc hred hJ a D β' s) →
          (∀ s, mc hred hJ a D β s ≠ mc hred hJ a D β' s → x s ≤ 2 * (p ^ i : ℕ)) → ∑ j, (mc hred hJ a D β' j - mc hred hJ a D β j) * Γ (a j).1 = 2 * (p ^ i : ℕ) * N →
          N + (v β).sum ≤ (v β').sum := fun β β' N h3 h4 h5 h6 h7 => by
        have h8 : ∑ j, (mc hred hJ a D β' j - mc hred hJ a D β j) * Γ (a j).1 ≤ ∑ j, (mc hred hJ a D β' j - mc hred hJ a D β j) * (2 * (p ^ i : ℕ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases h9 : mc hred hJ a D β j = mc hred hJ a D β' j
          · rw [h9, sub_self, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (h6 j h9) (sub_nonneg.2 (h5 j))
        rw [h7, ← Finset.sum_mul, Finset.sum_sub_distrib, hsum _ h3, hsum _ h4, mul_comm] at h8
        have h9 : (N : ℤ) ≤ ((v β').sum : ℤ) - (v β).sum := le_of_mul_le_mul_right h8 (by positivity)
        have h10 : ((N + (v β).sum : ℕ) : ℤ) ≤ (v β').sum := by rw [Nat.cast_add]; linarith
        exact_mod_cast h10
      have hs02 : ∀ s, mc hred hJ a D β₀ s ≠ mc hred hJ a D β₂ s → x s ≤ 2 * (p ^ i : ℕ) := fun s hs => by
        by_cases h6 : mc hred hJ a D β₀ s = mc hred hJ a D β₁ s
        · exact hG s fun h7 => hs (h6.trans h7)
        · exact (hsm s h6).2
      have hh2 := hht β₀ β₂ (2 * (p - 1)) hβ hβ₂ (fun s => (e1 s).trans (f1 s)) hs02 (by
        have h5 : ∑ j, (mc hred hJ a D β₂ j - mc hred hJ a D β₀ j) * Γ (a j).1 = 2 * (p ^ i : ℕ) * (p - 2 : ℕ) + 2 * (p ^ (i + 1) : ℕ) := by
          rw [← e4, ← f4, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [h5]
        have h6 : ((p - 2 : ℕ) : ℤ) = p - 2 := by rw [Nat.cast_sub (by omega)]; rfl
        have h7 : ((p - 1 : ℕ) : ℤ) = p - 1 := by rw [Nat.cast_sub (by omega)]; rfl
        rw [h6, Nat.cast_mul, h7]; push_cast; ring)
      exact hP2 _ (hvec _ hβ).1 _ (hvec _ hβ₂).1 (by omega) (fun s => (hle hβ hβ₂ s).1 ((e1 s).trans (f1 s))) j₀ s hs ((heq hβ hβ₂ _).1 ((e2 _ hj₀).trans (f2 _ hj₀)))
        ((heq hβ hβ₂ _).1 ((e2 _ hs1).trans (f2 _ hs1)))
  obtain ⟨F, hF0, hF1, hF2⟩ := hr.exists_seq
  have hFn : ∀ s, s ≤ p - 2 → C (F s).1 = n := fun s => by
    induction s with
    | zero => intro _; rw [hF0]; exact hβ
    | succ s ih => intro hs; exact (hF2 s hs).1.trans (ih (Nat.le_of_succ_le hs))
  have hstp : ∀ (m : ℕ) (β β' : rootSet J hJ.isTorus), C β.1 = n → Up hred hJ a D C Γ m β β' → StpN t.rank j₀ x (m : ℤ) (v β) (v β') := fun m β β' h3 h4 => by
    have h5 := h4.coeffs h hD hca hγa
    have h6 : C β'.1 = n := h4.1.trans h3
    exact ⟨((heq h3 h6 _).1 (h5.2.1 _ hj₀)).symm, fun s => (hle h3 h6 s).1 (h5.1 s), by rw [hval _ h6, hval _ h3, h4.2.1]⟩
  refine ⟨i, x, j₀, fun s => v (F s), v β₂, sys_of_levi h2 h hD hssJ hL hG hF hc hγJ hγ hirr.1 hγa hpar i hj₀ hjC, lis_of_levi h2 h hD hssJ hL hG hF hz hc hγJ hγ hirr.1 hpar i hj₀ hjC, ?_⟩
  refine ⟨fun s hs => hγa s (hjC s hs), fun s hs => (hvec _ (hFn s hs)).1, (hvec _ hβ₂).1, by rw [hF0]; exact hpos, by rw [hF0, hval _ hβ, hβΓ]; push_cast; ring,
    fun s hs => hstp _ _ _ (hFn s hs.le) (hF2 s hs), ?_, fun f hf h3 h4 h5 => ?_⟩
  · have h3 := hstp _ _ _ hβ₁ hu
    rw [hF1]
    rwa [show ((p ^ (i + 1) : ℕ) : ℤ) = p * (p ^ i : ℕ) by push_cast; ring] at h3
  · -- the short string
    rw [hF0] at hf h3 h4 h5
    let vz : rootSet J hJ.isTorus → List ℤ := fun β => List.ofFn (mc hred hJ a D β)
    have hvz : ∀ β, val x (vz β) = Γ β.1 := val_mc h hD Γ
    have hvzg : ∀ β (s : Fin t.rank), (vz β).getD s 0 = mc hred hJ a D β s := fun β s => by simp [vz]
    have hmem : ∀ β, vz β ∈ signed P := fun β => by
      have := hF.mem _ (mem_rootList h hL β)
      rwa [coe_eq_ofFn] at this
    have hsur : ∀ z ∈ signed P, ∃ β, vz β = z := fun z hz => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (hF.sur z hz)
      obtain ⟨β, rfl⟩ := exists_root_of_genFrom h L [] (by simp) hG.gen l hl
      exact ⟨β, (coe_eq_ofFn β).symm⟩
    have hinj : Function.Injective vz := fun β β' e => by
      refine Subtype.ext (h.lab_injective hssJ (funext fun s => ?_))
      have h1 := val_mc h hD ((Pi.evalAddMonoidHom (fun _ => ℤ) s).comp (lab hred hJ a : CharLattice k J →+ Fin t.rank → ℤ)) β
      have h2 := val_mc h hD ((Pi.evalAddMonoidHom (fun _ => ℤ) s).comp (lab hred hJ a : CharLattice k J →+ Fin t.rank → ℤ)) β'
      rw [show List.ofFn (mc hred hJ a D β) = List.ofFn (mc hred hJ a D β') from e] at h1
      exact h1.symm.trans h2
    have hCm : ∀ β : rootSet J hJ.isTorus, C β.1 = mc hred hJ a D β j₀ * C (a j₀).1 := fun β => by
      rw [apply_eq_mc h hD C β, Finset.sum_eq_single j₀ (fun s _ hs => by rw [hjC s hs, mul_zero]) (by simp)]
    have hlev : ∀ β : rootSet J hJ.isTorus, C β.1 = n ↔ (vz β).getD j₀ 0 = ((v β₀).getD j₀ 0 : ℕ) := fun β => by
      rw [← hβ, hCm β, hCm β₀, hvzg, ← (hvec _ hβ).2 j₀]
      exact ⟨fun h => mul_right_cancel₀ hj₀.ne' h, fun h => by rw [h]⟩
    refine no_short_level (hT := hJ) (p := p) (i := i) (f := fun β => f (vz β)) hred h2 hc hγJ hγ hirr.1 hn0.ne' hlink (fun β hβ' => ?_) (fun β β' hβ1 hβ2 h6 h7 => ?_) ?_ ?_ (fun β hβ1 => h5 _ (hmem β) ((hlev β).1 hβ1))
    · rw [← hf _ (hmem β) ((hlev β).1 hβ'), hvz]
    · obtain ⟨l, hl⟩ := List.length_eq_one_iff.1 h3
      have h8 : ∀ β, C β.1 = n → f (vz β) = -(2 * (p - 1 : ℕ)) → vz β = l := fun β h9 h10 => by
        have h11 : vz β ∈ (signed P).filter fun l => l.getD j₀ 0 = (((v β₀).getD j₀ 0 : ℕ) : ℤ) ∧ f l = -(2 * (p - 1 : ℕ)) :=
          List.mem_filter.2 ⟨hmem β, decide_eq_true ⟨(hlev β).1 h9, h10⟩⟩
        rw [hl] at h11; exact List.mem_singleton.1 h11
      exact hinj ((h8 β hβ1 h6).trans (h8 β' hβ2 h7).symm)
    · obtain ⟨l, hl⟩ := List.length_eq_one_iff.1 h3
      have h8 := hl ▸ List.mem_singleton_self l
      obtain ⟨h9, h10⟩ := List.mem_filter.1 h8
      obtain ⟨β, rfl⟩ := hsur l h9
      have h11 := of_decide_eq_true h10
      exact ⟨β, (hlev β).2 h11.1, h11.2⟩
    · obtain ⟨l, h8, h9, h10⟩ := h4
      obtain ⟨β, rfl⟩ := hsur l h8
      exact ⟨β, (hlev β).2 h9, h10⟩

end Group

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
