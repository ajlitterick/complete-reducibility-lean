/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Char.Cases
import CompleteReducibility.SerreRankBound.Char.Strings

/-!
# Strings of roots, in terms of vectors of coefficients

Let `ψ : SL₂ → L` be a homomorphism to a Levi subgroup of a simple group, as in `Char.Cases`, and let `Z` be the list of the vectors of coefficients of all roots. A set `C` of vectors is closed if it
is closed under the steps of weight `± 2 q` for which no coefficient decreases (`Stp`). `structure Lis` contains the consequences of `Char.Strings` for closed sets with values in `q ℤ`:

* `tr`: the sum of the values of a closed set is divisible by `p q`;
* `up`, `down`: if the value `(m - 2) q` is less frequent than the value `m q`, `p ∤ m`, then the values `(m + 2 n) q`, `n + (m mod p) ≤ p`, occur; and the same with all signs changed;
* `eig`: several strings in a level which meet in one value;
* `twice`: the case of a level with the highest value `2 p q`.

`lis_of_levi` proves these for `ψ`, and `no_short_level` excludes a special case for the level with the composition factor.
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

/-- The zero vector. -/
def zer (r : ℕ) : List ℤ := List.ofFn fun _ : Fin r => 0

/-- A step of value `2 q`: the coefficient at `j` does not change and no coefficient decreases. -/
def Stp (r : ℕ) (j : Fin r) (x : Fin r → ℤ) (q : ℤ) (l l' : List ℤ) : Prop := l'.getD j 0 = l.getD j 0 ∧ (∀ s : Fin r, l.getD s 0 ≤ l'.getD s 0) ∧ val x l' = val x l + 2 * q

/-- `C` is closed under steps. -/
def Closed (r : ℕ) (Z : List (List ℤ)) (j : Fin r) (x : Fin r → ℤ) (q : ℤ) (C : List ℤ → Prop) : Prop :=
  ∀ l l', (l ∈ Z ∨ l = zer r) → (l' ∈ Z ∨ l' = zer r) → Stp r j x q l l' → (C l ↔ C l')

/-- The consequences of the theory of strings. -/
structure Lis (p i r : ℕ) (Z : List (List ℤ)) (j : Fin r) (x : Fin r → ℤ) : Prop where
  /-- The trace on a closed set. -/
  tr : ∀ (C : List ℤ → Prop) [DecidablePred C] (f : List ℤ → ℤ), (∀ l, (l ∈ Z ∨ l = zer r) → C l → val x l = f l * (p ^ i : ℕ)) → Closed r Z j x (p ^ i : ℕ) C → (p : ℤ) ∣ ((Z.filter C).map f).sum
  /-- Strings upwards. -/
  up : ∀ (C : List ℤ → Prop) [DecidablePred C] (f : List ℤ → ℤ), (∀ l, (l ∈ Z ∨ l = zer r) → C l → val x l = f l * (p ^ i : ℕ)) → Closed r Z j x (p ^ i : ℕ) C →
    ∀ m : ℤ, ¬ (p : ℤ) ∣ m → (C (zer r) → m ≠ 2) → (Z.filter fun l => C l ∧ f l = m - 2).length < (Z.filter fun l => C l ∧ f l = m).length →
    ∀ n : ℕ, n + m % p ≤ p → ∃ l, (l ∈ Z ∨ l = zer r) ∧ C l ∧ f l = m + 2 * n
  /-- Strings downwards. -/
  down : ∀ (C : List ℤ → Prop) [DecidablePred C] (f : List ℤ → ℤ), (∀ l, (l ∈ Z ∨ l = zer r) → C l → val x l = f l * (p ^ i : ℕ)) → Closed r Z j x (p ^ i : ℕ) C →
    ∀ m : ℤ, ¬ (p : ℤ) ∣ m → (C (zer r) → m ≠ 2) → (Z.filter fun l => C l ∧ f l = -(m - 2)).length < (Z.filter fun l => C l ∧ f l = -m).length →
    ∀ n : ℕ, n + m % p ≤ p → ∃ l, (l ∈ Z ∨ l = zer r) ∧ C l ∧ f l = -(m + 2 * n)
  /-- Several strings downwards in a level. -/
  eig : ∀ e : ℤ, e ≠ 0 → ∀ f : List ℤ → ℤ, (∀ l ∈ Z, l.getD j 0 = e → val x l = f l * (p ^ i : ℕ)) → ∀ (t : ℤ) (ks : List ℕ),
    (∀ k ∈ ks, 0 < k ∧ ¬ (p : ℤ) ∣ -t - 2 * k ∧ k + (-t - 2 * k) % p ≤ p ∧ (Z.filter fun l => l.getD j 0 = e ∧ f l = t + 2 * k + 2).length < (Z.filter fun l => l.getD j 0 = e ∧ f l = t + 2 * k).length) →
    (ks.map fun k : ℕ => (k * (-t - k - 1)) % (p : ℤ)).Nodup → ks.length ≤ (Z.filter fun l => l.getD j 0 = e ∧ f l = t).length
  /-- A level with the highest value `2 p q`. -/
  twice : ∀ e : ℤ, e ≠ 0 → ∀ f : List ℤ → ℤ, (∀ l ∈ Z, l.getD j 0 = e → val x l = f l * (p ^ i : ℕ)) → (∃ l ∈ Z, l.getD j 0 = e ∧ f l = 2 * p) → (∀ l ∈ Z, l.getD j 0 = e → f l ≤ 2 * p) →
    (∀ l ∈ Z, l.getD j 0 = e → f l ≠ 2 * p - 2) → (Z.filter fun l => l.getD j 0 = e ∧ f l = 0).length ≤ (Z.filter fun l => l.getD j 0 = e ∧ f l = -2).length →
    ∀ n : ℕ, n + 2 ≤ p → ∃ l ∈ Z, l.getD j 0 = e ∧ f l = -(2 + 2 * n)

section Group
variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {r : ℕ} {b : (reductiveRootDatum I hred hT).Base} {a : Fin r → rootSet I hT.isTorus} {D : Dat}

/-- The representation on the Lie algebra, with a basis which is indexed by vectors of coefficients. -/
theorem exists_vectors (h : IsLabelled b a D) (hD : D.Valid r) (hss : IsSemisimpleGroup I hred hT) {L : List (List ℤ)} {N₀ : ℕ}
    (hL : RootList D r L N₀) (hG : RootGen D r L) {P : List (List ℕ)} (hF : Full D r L P) (hz : zer r ∉ signed P)
    {c γ : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) (hγI : CocharFactorsThrough I γ) {ψ : A →ₐc[k] SLHopf k (Fin 2)}
    (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s) (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c)
    (hpar : ∀ (j : Fin r) (θ : Cocharacter k (Spec[k] A)) (hθ : CocharFactorsThrough I θ), cocharLatticeOf I θ hθ = cw hred hT a D j → ptHom ψ (upper 1) ∈ parSubgroup k k θ)
    {j : Fin r} (hj : 0 < cocharLatticeOf I c hc (a j).1) (hj' : ∀ s, s ≠ j → cocharLatticeOf I c hc (a s).1 = 0) :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι) (V : ι → List ℤ) (σ : Matrix.SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k)) (E : ℕ),
      Diag σ (fun t => val (fun s => cocharLatticeOf I γ hγI (a s).1) (V t)) ∧ PolyLE E (fun t => σ (upper t)) ∧ PolyLE E (fun t => σ (lower t)) ∧
      (∀ t, V t ∈ signed P ∨ V t = zer r) ∧ (∀ t t', V t ∈ signed P → V t = V t' → t = t') ∧ (∀ l ∈ signed P, ∃ t, V t = l) ∧
      ∀ t t', ent σ t' t ≠ 0 → (V t').getD j 0 = (V t).getD j 0 ∧ ∀ s : Fin r, (V t).getD s 0 ≤ (V t').getD s 0 := by
  classical
  obtain ⟨ι, hι, χ, σ, E, hd, hx, hy, h1, h2, h3, h4, h5⟩ := exists_total hred hT hc hγI hγ hψ
  have hd0 : (0 : ℤ) < D.d := by exact_mod_cast hD.dpos
  let V : ι → List ℤ := fun t => List.ofFn fun s => cw hred hT a D s (χ t) / D.d
  have hvg : ∀ t (s : Fin r), (V t).getD s 0 = cw hred hT a D s (χ t) / D.d := fun t s => by simp [V]
  have hV : ∀ t (ht : χ t ≠ 0), V t = List.ofFn (mc hred hT a D ⟨χ t, h1 t ht⟩) := fun _ _ => rfl
  have hV0 : ∀ t, χ t = 0 → V t = zer r := fun t ht => by simp [V, ht, zer]
  have hmem : ∀ β, List.ofFn (mc hred hT a D β) ∈ signed P := fun β => by
    have := hF.mem _ (mem_rootList h hL β)
    rwa [coe_eq_ofFn] at this
  have hsur : ∀ z ∈ signed P, ∃ β, List.ofFn (mc hred hT a D β) = z := fun z hz => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (hF.sur z hz)
    obtain ⟨β, rfl⟩ := exists_root_of_genFrom h L [] (by simp) hG.gen l hl
    exact ⟨β, (coe_eq_ofFn β).symm⟩
  have hinj : Function.Injective fun β => List.ofFn (mc hred hT a D β) := fun β β' e => by
    refine Subtype.ext (h.lab_injective hss (funext fun s => ?_))
    have h1 := val_mc h hD ((Pi.evalAddMonoidHom (fun _ => ℤ) s).comp (lab hred hT a : CharLattice k I →+ Fin r → ℤ)) β
    have h2 := val_mc h hD ((Pi.evalAddMonoidHom (fun _ => ℤ) s).comp (lab hred hT a : CharLattice k I →+ Fin r → ℤ)) β'
    rw [show List.ofFn (mc hred hT a D β) = List.ofFn (mc hred hT a D β') from e] at h1
    exact h1.symm.trans h2
  have hval : ∀ (y : CharLattice k I →+ ℤ) t, val (fun s => y (a s).1) (V t) = y (χ t) := fun y t => by
    by_cases ht : χ t = 0
    · rw [hV0 t ht, ht, map_zero, val]; exact Finset.sum_eq_zero fun s _ => by simp [zer]
    · rw [hV t ht]; exact val_mc h hD y ⟨χ t, h1 t ht⟩
  have hne : ∀ t, V t ∈ signed P → χ t ≠ 0 := fun t ht h0 => hz (by rwa [← hV0 t h0])
  refine ⟨ι, hι, inferInstance, V, σ, E, ?_, hx, hy, fun t => ?_, fun t t' ht htt => ?_, fun l hl => ?_, fun t t' htt => ⟨?_, fun s => ?_⟩⟩
  · rw [funext fun t => hval (cocharLatticeOf I γ hγI) t]; exact hd
  · by_cases ht : χ t = 0
    · exact .inr (hV0 t ht)
    · exact .inl (hmem ⟨χ t, h1 t ht⟩)
  · have h6 := hne t ht
    have h7 := hne t' (htt ▸ ht)
    exact h2 t t' h6 (congrArg Subtype.val (@hinj ⟨χ t, h1 t h6⟩ ⟨χ t', h1 t' h7⟩ htt))
  · obtain ⟨β, rfl⟩ := hsur l hl
    obtain ⟨t, ht⟩ := h3 β.1 β.2
    refine ⟨t, ?_⟩
    simp only [V, ht]; rfl
  · have h6 := h4 _ _ _ htt
    rw [← hval, ← hval (cocharLatticeOf I c hc) t] at h6
    have h7 : ∀ l : List ℤ, val (fun s => cocharLatticeOf I c hc (a s).1) l = l.getD j 0 * cocharLatticeOf I c hc (a j).1 := fun l =>
      Finset.sum_eq_single j (fun s _ hs => (congrArg (l.getD s 0 * ·) (hj' s hs)).trans (mul_zero _)) (by simp)
    rw [h7, h7] at h6
    exact mul_right_cancel₀ hj.ne' h6
  · obtain ⟨θ, hθ, hθs⟩ := exists_cocharLatticeOf_eq I hT.isTorus (cw hred hT a D s)
    have h6 := h5 _ θ hθ (hpar s θ hθ hθs) _ _ htt
    rw [hθs] at h6
    rw [hvg, hvg]; exact Int.ediv_le_ediv hd0 h6

/-- **The consequences of the theory of strings for a homomorphism to a Levi subgroup.** -/
theorem lis_of_levi {p : ℕ} [Fact p.Prime] [CharP k p] (hodd : Odd p) (h : IsLabelled b a D) (hD : D.Valid r) (hss : IsSemisimpleGroup I hred hT) {L : List (List ℤ)} {N₀ : ℕ}
    (hL : RootList D r L N₀) (hG : RootGen D r L) {P : List (List ℕ)} (hF : Full D r L P) (hz : zer r ∉ signed P)
    {c γ : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) (hγI : CocharFactorsThrough I γ) {ψ : A →ₐc[k] SLHopf k (Fin 2)}
    (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s) (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c)
    (hpar : ∀ (j : Fin r) (θ : Cocharacter k (Spec[k] A)) (hθ : CocharFactorsThrough I θ), cocharLatticeOf I θ hθ = cw hred hT a D j → ptHom ψ (upper 1) ∈ parSubgroup k k θ)
    (i : ℕ) {j : Fin r} (hj : 0 < cocharLatticeOf I c hc (a j).1) (hj' : ∀ s, s ≠ j → cocharLatticeOf I c hc (a s).1 = 0) :
    Lis p i r (signed P) j fun s => cocharLatticeOf I γ hγI (a s).1 := by
  classical
  obtain ⟨ι, _, _, V, σ, E, hd, hx, hy, h1, h2, h3, h4⟩ := exists_vectors h hD hss hL hG hF hz hc hγI hγ hψ hpar hj hj'
  set x : Fin r → ℤ := fun s => cocharLatticeOf I γ hγI (a s).1 with hxdef
  have hq : (0 : ℤ) < (p ^ i : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos i
  have hv0 : val x (zer r) = 0 := Finset.sum_eq_zero fun s _ => by simp [zer]
  -- sums and numbers
  have hsum : ∀ (C : List ℤ → Prop) [DecidablePred C] (f : List ℤ → ℤ), (C (zer r) → f (zer r) = 0) → (((signed P).filter C).map f).sum = ∑ t with C (V t), f (V t) := fun C _ f h0 => by
    rw [← List.sum_toFinset _ (hF.nodup.filter _), ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun t => C (V t)) (fun t => V t ∈ signed P)]
    rw [Finset.sum_eq_zero (s := (Finset.univ.filter fun t => C (V t)).filter fun t => ¬ V t ∈ signed P), add_zero]
    · refine (Finset.sum_bij (fun t _ => V t) (fun t ht => ?_) (fun t ht t' _ e => h2 t t' (Finset.mem_filter.1 ht).2 e) (fun l hl => ?_) fun t _ => rfl).symm
      · obtain ⟨h5, h6⟩ := Finset.mem_filter.1 ht
        exact List.mem_toFinset.2 (List.mem_filter.2 ⟨h6, decide_eq_true (Finset.mem_filter.1 h5).2⟩)
      · obtain ⟨h5, h6⟩ := List.mem_filter.1 (List.mem_toFinset.1 hl)
        obtain ⟨t, rfl⟩ := h3 l h5
        exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, of_decide_eq_true h6⟩, h5⟩, rfl⟩
    · intro t ht
      obtain ⟨h5, h6⟩ := Finset.mem_filter.1 ht
      have h7 := (h1 t).resolve_left h6
      have h8 := (Finset.mem_filter.1 h5).2
      rw [h7] at h8 ⊢; exact h0 h8
  have hcard : ∀ (C : List ℤ → Prop) [DecidablePred C], ¬ C (zer r) → ((signed P).filter C).length = (Finset.univ.filter fun t => C (V t)).card := fun C _ h0 => by
    have h5 := hsum C (fun _ => 1) fun h => absurd h h0
    rw [Finset.sum_const, nsmul_one, List.map_const', List.sum_replicate, nsmul_one] at h5
    exact_mod_cast h5
  -- the closed set
  have hS : ∀ (C : List ℤ → Prop) [DecidablePred C] (f : List ℤ → ℤ), (∀ l, (l ∈ signed P ∨ l = zer r) → C l → val x l = f l * (p ^ i : ℕ)) → Closed r (signed P) j x (p ^ i : ℕ) C →
      (∀ t ∈ Finset.univ.filter (fun t => C (V t)), val x (V t) = f (V t) * (p ^ i : ℕ)) ∧
      (∀ t ∈ Finset.univ.filter (fun t => C (V t)), ∀ y, ent σ y t ≠ 0 → val x (V y) = val x (V t) + 2 * (p ^ i : ℕ) → y ∈ Finset.univ.filter (fun t => C (V t))) ∧
      (∀ t ∈ Finset.univ.filter (fun t => C (V t)), ∀ y, ent σ t y ≠ 0 → val x (V t) = val x (V y) + 2 * (p ^ i : ℕ) → y ∈ Finset.univ.filter (fun t => C (V t))) ∧ (C (zer r) → f (zer r) = 0) :=
    fun C _ f hf hC => by
      refine ⟨fun t ht => hf _ (h1 t) (Finset.mem_filter.1 ht).2, fun t ht y h5 h6 => ?_, fun t ht y h5 h6 => ?_, fun h0 => ?_⟩
      · obtain ⟨h7, h8⟩ := h4 _ _ h5
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hC _ _ (h1 t) (h1 y) ⟨h7, h8, h6⟩).1 (Finset.mem_filter.1 ht).2⟩
      · obtain ⟨h7, h8⟩ := h4 _ _ h5
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hC _ _ (h1 y) (h1 t) ⟨h7, h8, h6⟩).2 (Finset.mem_filter.1 ht).2⟩
      · have h5 := hf _ (.inr rfl) h0
        rw [hv0] at h5
        exact (mul_eq_zero.1 h5.symm).resolve_right hq.ne'
  have hnum : ∀ (C : List ℤ → Prop) [DecidablePred C] (f : List ℤ → ℤ) (e : ℤ), (C (zer r) → f (zer r) = 0) → (C (zer r) → e ≠ 0) →
      ((signed P).filter fun l => C l ∧ f l = e).length = ((Finset.univ.filter fun t => C (V t)).filter fun t => f (V t) = e).card := fun C _ f e h0 he => by
    rw [hcard (fun l => C l ∧ f l = e) fun ⟨h5, h6⟩ => he h5 (h6.symm.trans (h0 h5)), Finset.filter_filter]
  refine ⟨fun C _ f hf hC => ?_, fun C _ f hf hC m hm hm2 hlt n hn => ?_, fun C _ f hf hC m hm hm2 hlt n hn => ?_, fun e he f hf t ks hks hnd => ?_, fun e he f hf h5 htop hgap hle n hn => ?_⟩
  · obtain ⟨h5, h6, h7, h8⟩ := hS C f hf hC
    rw [hsum C f h8]
    exact dvd_sum_closed (p := p) (i := i) (a := fun t => f (V t)) hd hx hy h5 h6 h7
  · obtain ⟨h5, h6, h7, h8⟩ := hS C f hf hC
    have hm0 : m ≠ 0 := fun h0 => hm (h0 ▸ dvd_zero _)
    obtain ⟨t, ht, ht'⟩ := exists_string_up (p := p) (i := i) (a := fun t => f (V t)) hd hx hy h5 h6 h7 hm (by
      rw [← hnum C f _ h8 fun h => sub_ne_zero.2 (hm2 h), ← hnum C f _ h8 fun _ => hm0]; exact hlt) n hn
    exact ⟨V t, h1 t, (Finset.mem_filter.1 ht).2, ht'⟩
  · obtain ⟨h5, h6, h7, h8⟩ := hS C f hf hC
    have hm0 : m ≠ 0 := fun h0 => hm (h0 ▸ dvd_zero _)
    obtain ⟨t, ht, ht'⟩ := exists_string_down (p := p) (i := i) (a := fun t => f (V t)) hd hx hy h5 h6 h7 hm (by
      rw [← hnum C f _ h8 fun h => neg_ne_zero.2 (sub_ne_zero.2 (hm2 h)), ← hnum C f _ h8 fun _ => neg_ne_zero.2 hm0]; exact hlt) n hn
    exact ⟨V t, h1 t, (Finset.mem_filter.1 ht).2, ht'⟩
  · have hCz : ¬ (zer r).getD j 0 = e := fun h0 => he (h0.symm.trans (by simp [zer]))
    have hZ : ∀ t, (V t).getD j 0 = e → V t ∈ signed P := fun t ht => (h1 t).resolve_right fun h0 => hCz (by rwa [h0] at ht)
    have hSm : ∀ t, t ∈ Finset.univ.filter (fun t => (V t).getD j 0 = e) ↔ (V t).getD j 0 = e := fun t => by simp
    have hN := fun e' => hnum (fun l => l.getD j 0 = e) f e' (fun h => absurd h hCz) fun h => absurd h hCz
    rw [hN]
    exact length_le_of_strings_down (p := p) (i := i) (S := Finset.univ.filter fun t => (V t).getD j 0 = e) (a := fun t => f (V t)) hd hx hy
      (fun t ht => hf _ (hZ t ((hSm t).1 ht)) ((hSm t).1 ht)) (fun t ht y h5 _ => (hSm y).2 ((h4 _ _ h5).1.trans ((hSm t).1 ht))) (fun t ht y h5 _ => (hSm y).2 ((h4 _ _ h5).1.symm.trans ((hSm t).1 ht)))
      t ks (fun k hk => by
        obtain ⟨h5, h6, h7, h8⟩ := hks k hk
        exact ⟨h5, h6, h7, by rw [← hN, ← hN]; exact h8⟩) hnd
  · have hz0 : (zer r).getD j 0 = 0 := by simp [zer]
    have hCz : ¬ (zer r).getD j 0 = e := fun h0 => he (h0.symm.trans hz0)
    have hZ : ∀ t, (V t).getD j 0 = e → V t ∈ signed P := fun t ht => (h1 t).resolve_right fun h0 => hCz (by rwa [h0] at ht)
    obtain ⟨l₀, hl₀, hl₀', hl₀''⟩ := h5
    obtain ⟨t₀, rfl⟩ := h3 l₀ hl₀
    have hSm : ∀ t, t ∈ Finset.univ.filter (fun t => (V t).getD j 0 = e) ↔ (V t).getD j 0 = e := fun t => by simp
    obtain ⟨t, ht, ht'⟩ := not_twice_top (p := p) (i := i) (S := Finset.univ.filter fun t => (V t).getD j 0 = e) (a := fun t => f (V t)) (x₀ := t₀) hd hx hy hodd
      (fun t ht => hf _ (hZ t ((hSm t).1 ht)) ((hSm t).1 ht)) (fun t ht y h5 => (hSm y).2 ((h4 _ _ h5).1.trans ((hSm t).1 ht))) (fun t ht y h5 => (hSm y).2 ((h4 _ _ h5).1.symm.trans ((hSm t).1 ht)))
      ((hSm _).2 hl₀') hl₀'' (fun t ht => htop _ (hZ t ((hSm t).1 ht)) ((hSm t).1 ht)) (fun t ht => hgap _ (hZ t ((hSm t).1 ht)) ((hSm t).1 ht)) (by
        rw [← hnum (fun l => l.getD j 0 = e) f _ (fun h => absurd h hCz) fun h => absurd h hCz, ← hnum (fun l => l.getD j 0 = e) f _ (fun h => absurd h hCz) fun h => absurd h hCz]; exact hle) n hn
    exact ⟨V t, hZ t ((hSm t).1 ht), (hSm t).1 ht, ht'⟩

/-- **The special case of a short string**, on the level with the composition factor. -/
theorem no_short_level (hred : IsReductive k (Spec[k] A)) {p : ℕ} [Fact p.Prime] [CharP k p] (hodd : Odd p) {c γ : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) (hγI : CocharFactorsThrough I γ)
    {ψ : A →ₐc[k] SLHopf k (Fin 2)} (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s) (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c) {n : ℤ} (hn : n ≠ 0) {i : ℕ}
    (hlink : HasLink p i (mat (adAct ψ)) (lev c n)) {f : rootSet I hT.isTorus → ℤ} (hf : ∀ β : rootSet I hT.isTorus, cocharLatticeOf I c hc β.1 = n → cocharLatticeOf I γ hγI β.1 = f β * (p ^ i : ℕ))
    (h1 : ∀ β β' : rootSet I hT.isTorus, cocharLatticeOf I c hc β.1 = n → cocharLatticeOf I c hc β'.1 = n → f β = -(2 * (p - 1 : ℕ)) → f β' = -(2 * (p - 1 : ℕ)) → β = β')
    (h2 : ∃ β : rootSet I hT.isTorus, cocharLatticeOf I c hc β.1 = n ∧ f β = -(2 * (p - 1 : ℕ)))
    (h3 : ∃ β : rootSet I hT.isTorus, cocharLatticeOf I c hc β.1 = n ∧ f β = -(2 * (p - 1 : ℕ) + 4)) (h4 : ∀ β : rootSet I hT.isTorus, cocharLatticeOf I c hc β.1 = n → f β ≠ -(2 * (p - 1 : ℕ) + 6)) :
    False := by
  classical
  have : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨σ, hσ, hrat⟩ := exists_levelRep (hred := hred) (hT := hT) (hc := hc) ψ hψ hn
  let w : Lev I hT c hc n → ℤ := fun β => cocharLatticeOf I γ hγI β.1.1
  have hsingle : ∀ β, levVec I hred hT c hc n (Pi.single β 1) = rootDer I hred hT β.1.2 := fun β => by
    change ∑ β', (Pi.single β 1 : Lev I hT c hc n → k) β' • rootDer I hred hT β'.1.2 = _
    rw [Finset.sum_eq_single β (fun β' _ hne => by rw [Pi.single_eq_of_ne hne, zero_smul]) (by simp), Pi.single_eq_same, one_smul]
  have hdiag : Diag (mat σ) w := fun t z β => by
    rw [mat_apply]
    refine congrFun (levVec_injective (hred := hred) n (a₁ := σ (SLHopf.pt (tor t)) z) (a₂ := fun β => ((t ^ w β : kˣ) : k) * z β) ((hσ _ z).trans ?_)) β
    change Ad (ptHom ψ (tor t)) _ = ∑ β, _ • rootDer I hred hT β.1.2
    rw [hγ, map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_smul, Ad_of_mem_pdWeightSpace I hT.isTorus _ (cocharEval_kills I γ hγI t) (rootDer_mem_pdWeightSpace I hred hT β.1.2), torusPtChar_cocharEval I γ hγI, smul_smul,
      Units.val_zpow_eq_zpow_val, mul_comm]
  have hrange : ∀ v ∈ lev c n, ∃ z, levVec I hred hT c hc n z = v := fun v hv => by
    have h1 : v ∈ dynWeightSpace c n := mem_dynWeightSpace_of_Ad c fun t => by rw [hv t, Units.val_zpow_eq_zpow_val]
    have h2 := proj_mem_span I hred hT c hc hn v
    rw [(mem_dynWeightSpace_iff _ _ _).1 h1] at h2
    refine (Submodule.span_le.2 ?_ : _ ≤ LinearMap.range (levVec I hred hT c hc n)) h2
    rintro _ ⟨β, rfl⟩
    exact ⟨Pi.single β 1, hsingle β⟩
  obtain ⟨e, he⟩ := LinearMap.exists_leftInverse_of_injective (levVec I hred hT c hc n) (LinearMap.ker_eq_bot.2 (levVec_injective n))
  have he' : ∀ z, e (levVec I hred hT c hc n z) = z := fun z => LinearMap.congr_fun he z
  have hlink' : HasLink p i (mat σ) ⊤ := hlink.map e (fun v hv h0 => by
      obtain ⟨z, rfl⟩ := hrange v hv
      rw [he'] at h0; rw [h0, map_zero]) (fun _ _ => trivial) fun g v hv => by
    obtain ⟨z, rfl⟩ := hrange v hv
    rw [he', mat_apply, mat_apply]
    exact (congrArg e (hσ (SLHopf.pt g) z)).symm.trans (he' _)
  obtain ⟨D', hx, hy⟩ := exists_polyLE_mat hrat
  obtain ⟨β₀, hβ₀, hβ₀'⟩ := h2
  obtain ⟨β₁, hβ₁, hβ₁'⟩ := h3
  exact not_short_string (p := p) (i := i) hdiag hx hy hodd hlink' (a := fun β => f β.1) (x₀ := ⟨β₀, hβ₀⟩) (x₁ := ⟨β₁, hβ₁⟩) (fun β => hf β.1 β.2)
    (fun β hβ => Subtype.ext (h1 _ _ β.2 hβ₀ hβ hβ₀')) hβ₁' fun β => h4 β.1 β.2

end Group

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
