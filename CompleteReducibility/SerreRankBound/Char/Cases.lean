/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Char.Total

/-!
# Homomorphisms from `SL₂` which are not completely reducible: reduction to a finite list of cases

Let `H` be semisimple of type `t`, and let `φ : SL₂ → H` be a homomorphism whose image is not completely reducible. By `exists_generic_chain` a level of a parabolic subgroup contains a
chain of roots. If the bound of `gcr_of_heights` fails, but only slightly, then the chains leave few possibilities, which can be listed.

* `Sys`: the relations between the values `x_s = ⟨α_s, γ⟩` which were proved in `Char.Total`, in terms of lists of vectors of coefficients.
* `Table`: the kernel checks that a list `cfgs` contains all chains.
* `exists_sys`: if the image of `φ` is not completely reducible then there are a member of the list and values `x` with the relations `Sys` and the values of the chain.
* `Sys.not_sum`, `Sys.not_tr`, `Sys.not_below`, `Sys.not_two`, `Sys.not_seven`: tests for values which are given multiples of `q = pⁱ`.
-/

open CategoryTheory AlgebraicGeometry WithConv SL2Poly SL2Restricted SL2Restricted.IsRestricted SL2Ext Module.End
open scoped TensorProduct

universe u

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

open IntVector Dat IsLabelled LeviProjection SerreBound LinearlyReductiveExtension LevelCohomology LevelModule DiagonalCocharacter
open _root_.AlgebraicGeometry.GroupScheme.SerreRankBound.Graded
open SL2Hom (ptHom)

/-! ### The relations -/

/-- The value of a vector of coefficients. -/
def val {r : ℕ} (x : Fin r → ℤ) (l : List ℤ) : ℤ := ∑ s : Fin r, l.getD s 0 * x s

/-- The value of a vector of natural numbers. -/
def valN {r : ℕ} (x : Fin r → ℤ) (l : List ℕ) : ℤ := ∑ s : Fin r, (l.getD s 0 : ℤ) * x s

/-- The sum of the values of a list of vectors. -/
theorem sum_map_val {r : ℕ} (x : Fin r → ℤ) (S : List (List ℤ)) : (S.map (val x)).sum = val x (List.ofFn fun s : Fin r => (S.map (·.getD s 0)).sum) := by
  have hg : ∀ (f : Fin r → ℤ) (s : Fin r), (List.ofFn f).getD s 0 = f s := fun f s => by simp
  induction S with
  | nil => rw [val, Finset.sum_eq_zero fun s _ => by rw [hg]; simp]; rfl
  | cons l S ih =>
    rw [List.map_cons, List.sum_cons, ih, val, val, val, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [hg, hg, List.map_cons, List.sum_cons, add_mul]

/-- The vectors of the positive roots and their negatives. -/
def signed (P : List (List ℕ)) : List (List ℤ) := P.map (·.map fun n => (n : ℤ)) ++ P.map (·.map fun n => -(n : ℤ))

/-- The relations between the values `x` of the simple roots. Here `Z` is the list of all roots, `q = pⁱ`, and `j` is the simple root outside the Levi subgroup. -/
structure Sys (p i r : ℕ) (Z : List (List ℤ)) (j : Fin r) (x : Fin r → ℤ) : Prop where
  /-- The sum of the values of a level is zero. -/
  sum : ∀ e : ℤ, e ≠ 0 → ((Z.filter fun l => l.getD j 0 = e).map (val x)).sum = 0
  /-- The trace on a part of a level. -/
  tr : ∀ e : ℤ, e ≠ 0 → ∀ g : Fin r, g ≠ j → 2 * ((p ^ i : ℕ) : ℤ) < x g → ∀ (m : ℤ) (f : List ℤ → ℤ), (∀ l ∈ Z, l.getD j 0 = e → l.getD g 0 = m → val x l = f l * (p ^ i : ℕ)) →
    (p : ℤ) ∣ ((Z.filter fun l => l.getD j 0 = e ∧ l.getD g 0 = m).map f).sum
  /-- The next weight in a level. The next vector is not larger for `η` if `η ≥ 0` on the roots of the Levi subgroup with a positive even value. -/
  below : ∀ l ∈ Z, ∀ m s : ℕ, s < p ^ i → ¬ p ∣ m → val x l = (m * p ^ i + s : ℕ) → val x l ≠ 2 * (p ^ i : ℕ) →
    (∀ l' ∈ Z, l'.getD j 0 = l.getD j 0 → ∀ n : ℕ, 0 < n → n ≤ p ^ i → val x l' ≠ val x l + 2 * n) → ∃ l' ∈ Z, l'.getD j 0 = l.getD j 0 ∧ val x l = val x l' + 2 * (p ^ i : ℕ) ∧
      ∀ η : Fin r → ℤ, (∀ m ∈ Z, m.getD j 0 = 0 → 0 < val x m → Even (val x m) → 0 ≤ val η m) → val η l' ≤ val η l
  /-- The next weight in a level, multiplicity two. -/
  two : ∀ l ∈ Z, ∀ l₁ ∈ Z, l ≠ l₁ → l₁.getD j 0 = l.getD j 0 → ∀ m s : ℕ, s < p ^ i → ¬ p ∣ m → val x l = (m * p ^ i + s : ℕ) → val x l₁ = (m * p ^ i + s : ℕ) →
    val x l ≠ 2 * (p ^ i : ℕ) → (∀ l' ∈ Z, l'.getD j 0 = l.getD j 0 → ∀ n : ℕ, 0 < n → n ≤ p ^ i → val x l' ≠ val x l + 2 * n) →
    ∃ l' ∈ Z, ∃ l₁' ∈ Z, l' ≠ l₁' ∧ l'.getD j 0 = l.getD j 0 ∧ l₁'.getD j 0 = l.getD j 0 ∧ val x l = val x l' + 2 * (p ^ i : ℕ) ∧ val x l = val x l₁' + 2 * (p ^ i : ℕ)
  /-- There is no level with the values `±10 q, ±4 q, ±2 q, 0` in characteristic `5`. -/
  seven : p = 5 → ∀ e : ℤ, e ≠ 0 → (∀ l ∈ Z, l.getD j 0 = e → val x l = 10 * (p ^ i : ℕ) ∨ val x l = 4 * (p ^ i : ℕ) ∨ val x l = 2 * (p ^ i : ℕ) ∨ val x l = 0 ∨
      val x l = -(2 * (p ^ i : ℕ)) ∨ val x l = -(4 * (p ^ i : ℕ)) ∨ val x l = -(10 * (p ^ i : ℕ))) →
    (∀ l ∈ Z, ∀ l' ∈ Z, l.getD j 0 = e → l'.getD j 0 = e → val x l = val x l' → l = l') → ∀ la ∈ Z, ∀ lb ∈ Z, ∀ lc ∈ Z, ∀ ld ∈ Z, la.getD j 0 = e → lb.getD j 0 = e →
    lc.getD j 0 = e → ld.getD j 0 = e → val x la = 10 * (p ^ i : ℕ) → val x lb = 4 * (p ^ i : ℕ) → val x lc = 2 * (p ^ i : ℕ) → val x ld = 0 → False

/-! ### The list of chains -/

/-- The difference of two vectors. -/
def dif (r : ℕ) (l m : List ℕ) : List ℕ := List.ofFn fun s : Fin r => m.getD s 0 - l.getD s 0

/-- A step which does not change the coefficients at `j` and `g`. -/
def isStep (r : ℕ) (j g : Fin r) (l m : List ℕ) : Bool :=
  decide (m.getD j 0 = l.getD j 0) && decide (m.getD g 0 = l.getD g 0) && (decide (∀ s : Fin r, l.getD s 0 ≤ m.getD s 0) && decide (m ≠ l))

/-- All chains of `s` steps which begin at `l` satisfy `f`; the list `ds` contains the differences. -/
def steps (r : ℕ) (P : List (List ℕ)) (j g : Fin r) (f : List ℕ → List (List ℕ) → Bool) : ℕ → List ℕ → List (List ℕ) → Bool
  | 0, l, ds => f l ds
  | s + 1, l, ds => P.all fun m => !isStep r j g l m || steps r P j g f s m (dif r l m :: ds)

theorem steps_succ' (r : ℕ) (P : List (List ℕ)) (j g : Fin r) (f : List ℕ → List (List ℕ) → Bool) (s : ℕ) : ∀ l ds,
    steps r P j g f (s + 1) l ds = steps r P j g (fun l ds => P.all fun m => !isStep r j g l m || f m (dif r l m :: ds)) s l ds := by
  induction s with
  | zero => intro l ds; rfl
  | succ s ih =>
    intro l ds
    rw [steps, steps]
    exact congrArg _ (funext fun m => by rw [ih])

/-- A case: the simple root `j` outside the Levi subgroup, the simple root `g` with a large value, the first vector `l₀` of the chain, the vectors `l₁` and `l₂` before and after the step of
weight `2 p q`, and some of the differences in the first `p - 2` steps. -/
structure Cfg (r : ℕ) where
  /-- The simple root outside the Levi subgroup. -/
  j : Fin r
  /-- The simple root with a large value. -/
  g : Fin r
  /-- The first vector. -/
  l₀ : List ℕ
  /-- The vector before the large step. -/
  l₁ : List ℕ
  /-- The vector after the large step. -/
  l₂ : List ℕ
  /-- Some of the differences. -/
  us : List (List ℕ)

/-- The list `cfgs` contains all chains for which the last step changes the coefficient of a simple root with a large value, and `cfgs'` contains the chains whose steps are so long that they
are possible without such a simple root. In the second list `g = j`. -/
structure Table (r p : ℕ) (P : List (List ℕ)) (cfgs cfgs' : List (Cfg r)) : Prop where
  all : ∀ j g : Fin r, j ≠ g → ∀ l₀ ∈ P, 0 < l₀.getD j 0 → steps r P j g (fun l₁ ds => P.all fun l₂ =>
    !(decide (l₂.getD j 0 = l₁.getD j 0) && decide (l₁.getD g 0 < l₂.getD g 0) && decide (∀ s : Fin r, l₁.getD s 0 ≤ l₂.getD s 0)) ||
      cfgs.any fun c => decide (c.j = j) && decide (c.g = g) && decide (c.l₀ = l₀) && decide (c.l₁ = l₁) && decide (c.l₂ = l₂) && c.us.all fun u => decide (u ∈ ds)) (p - 2) l₀ [] = true
  mov : ∀ c ∈ cfgs, ∀ s : Fin r, s ≠ c.j → c.l₀.getD s 0 < c.l₂.getD s 0
  all' : ∀ j : Fin r, ∀ l₀ ∈ P, 0 < l₀.getD j 0 → steps r P j j (fun l₁ ds => P.all fun l₂ =>
    !(decide (l₂.getD j 0 = l₁.getD j 0) && decide (2 * (p - 1) + l₀.sum ≤ l₂.sum ∧ p + l₁.sum ≤ l₂.sum) && decide (∀ s : Fin r, l₁.getD s 0 ≤ l₂.getD s 0)) ||
      cfgs'.any fun c => decide (c.j = j) && decide (c.l₀ = l₀) && decide (c.l₁ = l₁) && decide (c.l₂ = l₂) && c.us.all fun u => decide (u ∈ ds)) (p - 2) l₀ [] = true
  mov' : ∀ c ∈ cfgs', ∀ s : Fin r, s ≠ c.j → c.l₀.getD s 0 < c.l₂.getD s 0

/-! ### From groups to lists -/

section Group
variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {r : ℕ} {b : (reductiveRootDatum I hred hT).Base} {a : Fin r → rootSet I hT.isTorus} {D : Dat}

theorem val_mc (h : IsLabelled b a D) (hD : D.Valid r) (y : CharLattice k I →+ ℤ) (β : rootSet I hT.isTorus) : val (fun s => y (a s).1) (List.ofFn (mc hred hT a D β)) = y β.1 := by
  rw [apply_eq_mc h hD y β, val]
  exact Finset.sum_congr rfl fun s _ => by rw [show (List.ofFn (mc hred hT a D β)).getD s 0 = mc hred hT a D β s by simp]

/-- The data for the list `P` of the positive roots: `signed P` is the list of all roots. -/
structure Full (D : Dat) (r : ℕ) (L : List (List ℤ)) (P : List (List ℕ)) : Prop where
  mem : ∀ l ∈ L, coe D r l ∈ signed P
  sur : ∀ z ∈ signed P, z ∈ L.map (coe D r)
  nodup : (signed P).Nodup

/-- **The relations for a homomorphism to a Levi subgroup.** -/
theorem sys_of_levi {p : ℕ} [Fact p.Prime] [CharP k p] (hodd : Odd p) (h : IsLabelled b a D) (hD : D.Valid r) (hss : IsSemisimpleGroup I hred hT) {L : List (List ℤ)} {N₀ : ℕ}
    (hL : RootList D r L N₀) (hG : RootGen D r L) {P : List (List ℕ)} (hF : Full D r L P)
    {c γ : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) (hγI : CocharFactorsThrough I γ) {ψ : A →ₐc[k] SLHopf k (Fin 2)}
    (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s) (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c)
    (hΓa : ∀ j, cocharLatticeOf I c hc (a j).1 = 0 → 0 ≤ cocharLatticeOf I γ hγI (a j).1)
    (hpar : ∀ (j : Fin r) (θ : Cocharacter k (Spec[k] A)) (hθ : CocharFactorsThrough I θ), cocharLatticeOf I θ hθ = cw hred hT a D j → ptHom ψ (upper 1) ∈ parSubgroup k k θ)
    (i : ℕ) {j : Fin r} (hj : 0 < cocharLatticeOf I c hc (a j).1) (hj' : ∀ s, s ≠ j → cocharLatticeOf I c hc (a s).1 = 0) :
    Sys p i r (signed P) j fun s => cocharLatticeOf I γ hγI (a s).1 := by
  classical
  set C := cocharLatticeOf I c hc with hCdef
  set Γ := cocharLatticeOf I γ hγI with hΓdef
  let v : rootSet I hT.isTorus → List ℤ := fun β => List.ofFn (mc hred hT a D β)
  have hv : ∀ β, val (fun s => Γ (a s).1) (v β) = Γ β.1 := val_mc h hD Γ
  have hvg : ∀ β (s : Fin r), (v β).getD s 0 = mc hred hT a D β s := fun β s => by simp [v]
  have hmem : ∀ β, v β ∈ signed P := fun β => by
    have := hF.mem _ (mem_rootList h hL β)
    rwa [coe_eq_ofFn] at this
  have hsur : ∀ z ∈ signed P, ∃ β, v β = z := fun z hz => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (hF.sur z hz)
    obtain ⟨β, rfl⟩ := exists_root_of_genFrom h L [] (by simp) hG.gen l hl
    exact ⟨β, (coe_eq_ofFn β).symm⟩
  have hinj : Function.Injective v := fun β β' e => by
    refine Subtype.ext (h.lab_injective hss (funext fun s => ?_))
    have h1 := val_mc h hD ((Pi.evalAddMonoidHom (fun _ => ℤ) s).comp (lab hred hT a : CharLattice k I →+ Fin r → ℤ)) β
    have h2 := val_mc h hD ((Pi.evalAddMonoidHom (fun _ => ℤ) s).comp (lab hred hT a : CharLattice k I →+ Fin r → ℤ)) β'
    rw [show List.ofFn (mc hred hT a D β) = List.ofFn (mc hred hT a D β') from e] at h1
    exact h1.symm.trans h2
  have hC : ∀ β : rootSet I hT.isTorus, C β.1 = mc hred hT a D β j * C (a j).1 := fun β => by
    rw [apply_eq_mc h hD C β, Finset.sum_eq_single j (fun s _ hs => by rw [hj' s hs, mul_zero]) (by simp)]
  have hCi : ∀ β β' : rootSet I hT.isTorus, C β'.1 = C β.1 ↔ (v β').getD j 0 = (v β).getD j 0 := fun β β' => by
    rw [hvg, hvg, hC β, hC β']; exact ⟨fun h => mul_right_cancel₀ hj.ne' h, fun h => by rw [h]⟩
  have hCe : ∀ (e : ℤ) (β : rootSet I hT.isTorus), C β.1 = e * C (a j).1 ↔ (v β).getD j 0 = e := fun e β => by
    rw [hvg, hC β]; exact ⟨fun h => mul_right_cancel₀ hj.ne' h, fun h => by rw [h]⟩
  have hCa : ∀ s, 0 ≤ C (a s).1 := fun s => by
    by_cases hs : s = j
    · rw [hs]; exact hj.le
    · rw [hj' s hs]
  -- sums over lists are sums over roots
  have hsum : ∀ (q : List ℤ → Prop) [DecidablePred q] (f : List ℤ → ℤ), (((signed P).filter q).map f).sum = ∑ β : rootSet I hT.isTorus with q (v β), f (v β) := fun q _ f => by
    rw [← List.sum_toFinset _ (hF.nodup.filter _)]
    refine (Finset.sum_bij (fun β _ => v β) (fun β hβ => ?_) (fun β _ β' _ e => hinj e) (fun l hl => ?_) fun β _ => rfl).symm
    · exact List.mem_toFinset.2 (List.mem_filter.2 ⟨hmem β, decide_eq_true (Finset.mem_filter.1 hβ).2⟩)
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 (List.mem_toFinset.1 hl)
      obtain ⟨β, rfl⟩ := hsur l h1
      exact ⟨β, Finset.mem_filter.2 ⟨Finset.mem_univ _, of_decide_eq_true h2⟩, rfl⟩
  have hno : ∀ β, (∀ l' ∈ signed P, l'.getD j 0 = (v β).getD j 0 → ∀ n : ℕ, 0 < n → n ≤ p ^ i → val (fun s => Γ (a s).1) l' ≠ val (fun s => Γ (a s).1) (v β) + 2 * n) →
      ∀ β' : rootSet I hT.isTorus, C β'.1 = C β.1 → ∀ n : ℕ, 0 < n → n ≤ p ^ i → Γ β'.1 ≠ Γ β.1 + 2 * n := fun β h1 β' h2 n hn hn' => by
    have := h1 _ (hmem β') ((hCi β β').1 h2) n hn hn'
    rwa [hv, hv] at this
  refine ⟨fun e he => ?_, fun e he g hg hxg m f hf => ?_, fun l hl m s hs hm h1 h2 h3 => ?_, fun l hl l₁ hl₁ hne hl' m s hs hm h1 h1' h2 h3 => ?_, ?_⟩
  · rw [hsum]
    have h1 := sum_level_eq_zero (hT := hT) (hc := hc) hred hψ (mul_ne_zero he hj.ne') hγ hγI
    refine Eq.trans ?_ h1
    refine Finset.sum_bij' (fun β hβ => (⟨β, (hCe e β).2 (Finset.mem_filter.1 hβ).2⟩ : Lev I hT c hc _)) (fun β _ => β.1) (fun _ _ => Finset.mem_univ _)
      (fun β _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (hCe e β.1).1 β.2⟩) (fun _ _ => rfl) (fun _ _ => rfl) fun β _ => hv β
  · rw [hsum]
    have h1 := dvd_sum_level (hc := hc) (hγI := hγI) hodd h hD hγ hψ hCa hΓa hpar (i := i) (g := g) (hj' g hg) hxg (n := e * C (a j).1) (mul_ne_zero he hj.ne') m (f := fun β => f (v β))
      fun β h1 h2 => by rw [← hΓdef, ← hv]; exact hf _ (hmem β) ((hCe e β).1 h1) (by rw [hvg, h2])
    refine h1.trans (dvd_of_eq (Finset.sum_congr (Finset.filter_congr fun β _ => ?_) fun _ _ => rfl))
    rw [← hCe, hvg]
  · obtain ⟨β, rfl⟩ := hsur l hl
    rw [hv] at h1 h2
    obtain ⟨β', h4, h5, h6⟩ := exists_root_below (hT := hT) (hc := hc) (hγI := hγI) (p := p) hred hodd hγ hψ hs hm h1 h2 (hno β h3)
    refine ⟨_, hmem β', (hCi β β').1 h4, by rw [hv, hv]; exact h5, fun η hη => ?_⟩
    have hd : (0 : ℤ) < D.d := by exact_mod_cast hD.dpos
    -- a cocharacter which is `d η` on the simple roots
    obtain ⟨θ, hθ, hθη⟩ := exists_cocharLatticeOf_eq I hT.isTorus (∑ s, η s • cw hred hT a D s)
    have hθv : ∀ β : rootSet I hT.isTorus, cocharLatticeOf I θ hθ β.1 = D.d * val η (v β) := fun β => by
      rw [hθη, AddMonoidHom.finsetSum_apply, val, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hvg, AddMonoidHom.smul_apply, smul_eq_mul, mc, ← mul_assoc, Int.mul_ediv_cancel' (d_dvd_cw h hD s β), mul_comm]
    have h7 := h6 θ hθ fun β₁ hβ₁ h8 h9 h10 => by
      rw [hθv ⟨β₁, hβ₁⟩]
      refine mul_nonneg hd.le (hη _ (hmem ⟨β₁, hβ₁⟩) ((hCe 0 ⟨β₁, hβ₁⟩).1 (by rw [zero_mul]; exact h8)) ?_ ?_)
      · rw [hv]; exact h9
      · rw [hv]; exact h10
    rw [hθv, hθv] at h7
    exact le_of_mul_le_mul_left h7 hd
  · obtain ⟨β, rfl⟩ := hsur l hl
    obtain ⟨β₁, rfl⟩ := hsur l₁ hl₁
    rw [hv] at h1 h1' h2
    obtain ⟨β', β₁', h4, h5, h6, h7, h8⟩ := exists_two_roots_below (hT := hT) (hc := hc) (hγI := hγI) (p := p) hred hγ hψ hs hm (fun h => hne (by rw [h])) ((hCi β β₁).2 hl') h1 h1' h2 (hno β h3)
    exact ⟨_, hmem β', _, hmem β₁', fun h => h4 (hinj h), (hCi β β').1 h5, (hCi β β₁').1 h6, by rw [hv, hv]; exact h7, by rw [hv, hv]; exact h8⟩
  · rintro rfl e he h1 h2 la hla lb hlb lc hlc ld hld ha hb hc' hd' h3 h4 h5 h6
    obtain ⟨βa, rfl⟩ := hsur la hla
    obtain ⟨βb, rfl⟩ := hsur lb hlb
    obtain ⟨βc, rfl⟩ := hsur lc hlc
    obtain ⟨βd, rfl⟩ := hsur ld hld
    rw [hv] at h3 h4 h5 h6
    exact no_level_seven (hT := hT) (hc := hc) (hγI := hγI) hred hγ hψ (n := e * C (a j).1) (mul_ne_zero he hj.ne') (fun β hβ => by have := h1 _ (hmem β) ((hCe e β).1 hβ); rwa [hv] at this)
      (fun β β' hβ hβ' h => hinj (h2 _ (hmem β) _ (hmem β') ((hCe e β).1 hβ) ((hCe e β').1 hβ') (by rw [hv, hv]; exact h))) ((hCe e βa).2 ha) ((hCe e βb).2 hb) ((hCe e βc).2 hc')
      ((hCe e βd).2 hd') h3 h4 h5 h6

/-- A chain of roots satisfies the test `f`, and the differences of the first steps have the value `2 q`. -/
theorem steps_reach {P : List (List ℕ)} {j g : Fin r} {x : Fin r → ℤ} {q : ℕ} {ι : Type*} {R : ι → ι → Prop} {v : ι → List ℕ}
    (hR : ∀ β β', R β β' → v β ∈ P → v β' ∈ P ∧ isStep r j g (v β) (v β') = true ∧ valN x (dif r (v β) (v β')) = 2 * q) (s : ℕ) :
    ∀ {β β' : ι} (f : List ℕ → List (List ℕ) → Bool) (ds : List (List ℕ)), v β ∈ P → Reach R s β β' → steps r P j g f s (v β) ds = true →
      v β' ∈ P ∧ ∃ ds', f (v β') ds' = true ∧ ∀ u ∈ ds', u ∈ ds ∨ valN x u = 2 * q := by
  induction s with
  | zero => rintro β _ f ds hβ rfl h; exact ⟨hβ, ds, h, fun u hu => .inl hu⟩
  | succ s ih =>
    rintro β β' f ds hβ ⟨δ, h1, h2⟩ h
    rw [steps_succ'] at h
    obtain ⟨h3, ds', h4, h5⟩ := ih _ ds hβ h1 h
    obtain ⟨h6, h7, h8⟩ := hR _ _ h2 h3
    have h9 := List.all_eq_true.1 h4 _ h6
    rw [h7, Bool.not_true, Bool.false_or] at h9
    refine ⟨h6, _, h9, fun u hu => ?_⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · exact .inr h8
    · exact h5 u hu

variable {C Γ : CharLattice k I →+ ℤ}

theorem Reach.level {m : ℕ} (s : ℕ) : ∀ {β β' : rootSet I hT.isTorus}, Reach (Up hred hT a D C Γ m) s β β' → C β'.1 = C β.1 := by
  induction s with
  | zero => rintro β _ rfl; rfl
  | succ s ih => rintro β β' ⟨δ, h1, h2⟩; exact h2.1.trans (ih h1)

set_option maxHeartbeats 1000000 in
/-- **Reduction to a finite list.** -/
theorem exists_sys {p : ℕ} [Fact p.Prime] [CharP k p] {t : SimpleDynkinType} {D : Dat} (hCt : ∀ i j, t.cartanMatrix i j = D.cart t.rank i j) (hD : D.Valid t.rank)
    {L : List (List ℤ)} {N₀ : ℕ} (hL : RootList D t.rank L N₀) (hG : RootGen D t.rank L) {P : List (List ℕ)} {r₀ r₁ : ℕ} (hP : Heights D t.rank L P r₀ r₁)
    (hF : Full D t.rank L P) {cfgs cfgs' : List (Cfg t.rank)} (hT' : Table t.rank p P cfgs cfgs') (hss : IsSemisimpleGroup I hred hT)
    (hty : IsOfDynkinType I hred hT t) (h2 : Odd p) (φ : A →ₐc[k] SLHopf k (Fin 2)) (hn : ¬ GCR (kPointsPullHom (k := k) φ).range) :
    ∃ (i : ℕ) (x : Fin t.rank → ℤ) (c : Cfg t.rank), (c ∈ cfgs ∧ 2 * ((p ^ i : ℕ) : ℤ) < x c.g ∧ (∀ s : Fin t.rank, c.l₀.getD s 0 < c.l₁.getD s 0 → x s ≤ 2 * (p ^ i : ℕ)) ∨
        c ∈ cfgs' ∧ ∀ s : Fin t.rank, c.l₀.getD s 0 < c.l₂.getD s 0 → x s ≤ 2 * (p ^ i : ℕ)) ∧
      Sys p i t.rank (signed P) c.j x ∧ (∀ s, s ≠ c.j → 0 ≤ x s) ∧ valN x c.l₀ = -(2 * (p - 1 : ℕ) * (p ^ i : ℕ)) ∧
      valN x c.l₁ = valN x c.l₀ + 2 * (p - 2 : ℕ) * (p ^ i : ℕ) ∧ valN x c.l₂ = valN x c.l₁ + 2 * p * (p ^ i : ℕ) ∧ ∀ u ∈ c.us, valN x u = 2 * (p ^ i : ℕ) := by
  classical
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    rcases this.eq_or_lt with h | h
    · rw [← h] at h2; exact absurd h2 (by decide)
    · exact h
  obtain ⟨J, _, _, hJ, b, a, c, hc, ψ, γ, hγJ, n, i, hssJ, h, hirr, hγ, hn0, hca, hγa, -, hpar, hch⟩ := exists_generic_chain hCt hD hL hss hty h2 φ hn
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
  -- the steps
  have hstep : ∀ g₀ : Fin t.rank, (∀ β β' : rootSet J hJ.isTorus, Up hred hJ a D C Γ (p ^ i) β β' → mc hred hJ a D β g₀ = mc hred hJ a D β' g₀) →
      ∀ β β' : {β : rootSet J hJ.isTorus // C β.1 = n}, Up hred hJ a D C Γ (p ^ i) β.1 β'.1 → v β.1 ∈ P →
      v β'.1 ∈ P ∧ isStep t.rank j₀ g₀ (v β.1) (v β'.1) = true ∧ valN x (dif t.rank (v β.1) (v β'.1)) = 2 * (p ^ i : ℕ) := fun g₀ hg₀ β β' h3 _ => by
    obtain ⟨g1, g2, g3, g4, g5⟩ := h3.coeffs h hD hca hγa
    refine ⟨(hvec _ β'.2).1, ?_, ?_⟩
    · rw [isStep, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff]
      refine ⟨⟨((heq β.2 β'.2 _).1 (g2 _ hj₀)).symm, ((heq β.2 β'.2 _).1 (hg₀ _ _ h3)).symm⟩, fun s => (hle β.2 β'.2 s).1 (g1 s), fun h4 => ?_⟩
      have h5 := g5 hq
      have h6 : ∑ s, mc hred hJ a D β.1 s = ∑ s, mc hred hJ a D β'.1 s := Finset.sum_congr rfl fun s _ => (heq β.2 β'.2 s).2 (by rw [h4])
      linarith
    · rw [← g4, valN]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [show (dif t.rank (v β.1) (v β'.1)).getD s 0 = (v β'.1).getD s 0 - (v β.1).getD s 0 by simp [dif], (hvec _ β.2).2 s, (hvec _ β'.2).2 s,
        Nat.cast_sub ((hle β.2 β'.2 s).1 (g1 s))]
  have hr' : Reach (fun β β' : {β : rootSet J hJ.isTorus // C β.1 = n} => Up hred hJ a D C Γ (p ^ i) β.1 β'.1) (p - 2) ⟨β₀, hβ⟩ ⟨β₁, hβ₁⟩ := by
    have lift : ∀ s (β : rootSet J hJ.isTorus) (hβ : C β.1 = n) β' (hβ' : C β'.1 = n), Reach (Up hred hJ a D C Γ (p ^ i)) s β β' →
        Reach (fun β β' : {β : rootSet J hJ.isTorus // C β.1 = n} => Up hred hJ a D C Γ (p ^ i) β.1 β'.1) s ⟨β, hβ⟩ ⟨β', hβ'⟩ := by
      intro s
      induction s with
      | zero => rintro β hβ _ hβ' rfl; rfl
      | succ s ih => rintro β hβ β' hβ' ⟨δ, h1, h2⟩; exact ⟨⟨δ, (Reach.level s h1).trans hβ⟩, ih _ _ _ _ h1, h2⟩
    exact lift _ _ _ _ _ hr
  -- the conclusion for a member of one of the lists
  have hfin : ∀ (cf : Cfg t.rank) (ds : List (List ℕ)), cf.j = j₀ → cf.l₀ = v β₀ → cf.l₁ = v β₁ → cf.l₂ = v β₂ → (∀ u ∈ cf.us, u ∈ ds) → (∀ u ∈ ds, valN x u = 2 * (p ^ i : ℕ)) →
      (∀ s : Fin t.rank, s ≠ cf.j → cf.l₀.getD s 0 < cf.l₂.getD s 0) →
      Sys p i t.rank (signed P) cf.j x ∧ (∀ s, s ≠ cf.j → 0 ≤ x s) ∧ valN x cf.l₀ = -(2 * (p - 1 : ℕ) * (p ^ i : ℕ)) ∧
      valN x cf.l₁ = valN x cf.l₀ + 2 * (p - 2 : ℕ) * (p ^ i : ℕ) ∧ valN x cf.l₂ = valN x cf.l₁ + 2 * p * (p ^ i : ℕ) ∧ ∀ u ∈ cf.us, valN x u = 2 * (p ^ i : ℕ) := by
    intro cf ds g1 g3 g4 g5 g6 h4 hmov
    have hjC : ∀ s, s ≠ cf.j → C (a s).1 = 0 := fun s hs => by
      have h8 := hmov s hs
      rw [g3, g5] at h8
      by_cases h9 : mc hred hJ a D β₀ s = mc hred hJ a D β₁ s
      · refine hsm' s fun h10 => h8.ne ((heq hβ hβ₂ s).1 (h9.trans h10))
      · exact (hsm s h9).1
    refine ⟨sys_of_levi h2 h hD hssJ hL hG hF hc hγJ hγ hirr.1 hγa hpar i (by rw [g1]; exact hj₀) hjC, fun s hs => hγa s (hjC s hs), ?_, ?_, ?_, fun u hu => h4 u (g6 u hu)⟩
    · rw [g3, hval _ hβ, hβΓ]; push_cast; ring
    · rw [g3, g4, hval _ hβ, hval _ hβ₁]
      have h8 : Γ β₁.1 - Γ β₀.1 = ∑ j, (mc hred hJ a D β₁ j - mc hred hJ a D β₀ j) * Γ (a j).1 := by
        rw [apply_eq_mc h hD Γ β₀, apply_eq_mc h hD Γ β₁, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => (sub_mul _ _ _).symm
      rw [e4] at h8; linear_combination h8
    · rw [g4, g5, hval _ hβ₁, hval _ hβ₂, hu.2.1]; push_cast; ring
  by_cases hG : ∃ s, mc hred hJ a D β₁ s ≠ mc hred hJ a D β₂ s ∧ 2 * ((p ^ i : ℕ) : ℤ) < x s
  · -- the simple root with a large value
    obtain ⟨g₀, hg₀, hg₀'⟩ := hG
    have hgC := hsm' g₀ hg₀
    have hjg : j₀ ≠ g₀ := fun h => by rw [h] at hj₀; exact hj₀.ne' hgC
    obtain ⟨-, ds, h3, h4⟩ := steps_reach (v := fun β : {β : rootSet J hJ.isTorus // C β.1 = n} => v β.1) (hstep g₀ fun β β' h3 => (h3.coeffs h hD hca hγa).2.2.1 _ hgC hg₀') (p - 2) _ []
      (hvec _ hβ).1 hr' (hT'.all j₀ g₀ hjg _ (hvec _ hβ).1 hpos)
    have h5 := List.all_eq_true.1 h3 _ (hvec _ hβ₂).1
    rw [Bool.or_eq_true, Bool.not_eq_true'] at h5
    have h6 := h5.resolve_left (by
      rw [Bool.not_eq_false, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff]
      exact ⟨⟨((heq hβ₁ hβ₂ _).1 (f2 _ hj₀)).symm, lt_of_le_of_ne ((hle hβ₁ hβ₂ _).1 (f1 g₀)) fun h => hg₀ ((heq hβ₁ hβ₂ _).2 h)⟩, fun s => (hle hβ₁ hβ₂ s).1 (f1 s)⟩)
    obtain ⟨cf, hcf, h7⟩ := List.any_eq_true.1 h6
    simp only [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at h7
    obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := h7
    refine ⟨i, x, cf, .inl ⟨hcf, by rw [g2]; exact hg₀', fun s hs => ?_⟩, hfin cf ds g1 g3 g4 g5 g6 (fun u hu => (h4 u hu).resolve_left (by simp)) (hT'.mov cf hcf)⟩
    rw [g3, g4] at hs
    exact (hsm s fun h => hs.ne ((heq hβ hβ₁ s).1 h)).2
  · -- all values are small
    push Not at hG
    have hsum : ∀ β : rootSet J hJ.isTorus, C β.1 = n → ∑ j, mc hred hJ a D β j = ((v β).sum : ℕ) := fun β hβ => by
      rw [show (v β).sum = ∑ s, (mc hred hJ a D β s).toNat from List.sum_ofFn, Nat.cast_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [← hvg']; exact (hvec β hβ).2 s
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
    have hh1 := hht β₁ β₂ p hβ₁ hβ₂ f1 hG (by rw [f4]; push_cast; ring)
    have hh2 := hht β₀ β₂ (2 * (p - 1)) hβ hβ₂ (fun s => (e1 s).trans (f1 s)) hs02 (by
      have h5 : ∑ j, (mc hred hJ a D β₂ j - mc hred hJ a D β₀ j) * Γ (a j).1 = 2 * (p ^ i : ℕ) * (p - 2 : ℕ) + 2 * (p ^ (i + 1) : ℕ) := by
        rw [← e4, ← f4, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h5]
      have h6 : ((p - 2 : ℕ) : ℤ) = p - 2 := by rw [Nat.cast_sub (by omega)]; rfl
      have h7 : ((p - 1 : ℕ) : ℤ) = p - 1 := by rw [Nat.cast_sub (by omega)]; rfl
      rw [h6, Nat.cast_mul, h7]; push_cast; ring)
    obtain ⟨-, ds, h3, h4⟩ := steps_reach (v := fun β : {β : rootSet J hJ.isTorus // C β.1 = n} => v β.1) (hstep j₀ fun β β' h3 => (h3.coeffs h hD hca hγa).2.1 _ hj₀) (p - 2) _ []
      (hvec _ hβ).1 hr' (hT'.all' j₀ _ (hvec _ hβ).1 hpos)
    have h5 := List.all_eq_true.1 h3 _ (hvec _ hβ₂).1
    rw [Bool.or_eq_true, Bool.not_eq_true'] at h5
    have h6 := h5.resolve_left (by
      rw [Bool.not_eq_false, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff]
      exact ⟨⟨((heq hβ₁ hβ₂ _).1 (f2 _ hj₀)).symm, hh2, hh1⟩, fun s => (hle hβ₁ hβ₂ s).1 (f1 s)⟩)
    obtain ⟨cf, hcf, h7⟩ := List.any_eq_true.1 h6
    simp only [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at h7
    obtain ⟨⟨⟨⟨g1, g3⟩, g4⟩, g5⟩, g6⟩ := h7
    refine ⟨i, x, cf, .inr ⟨hcf, fun s hs => ?_⟩, hfin cf ds g1 g3 g4 g5 g6 (fun u hu => (h4 u hu).resolve_left (by simp)) (hT'.mov' cf hcf)⟩
    rw [g3, g5] at hs
    exact hs02 s fun h => hs.ne ((heq hβ hβ₂ s).1 h)

end Group

/-! ### Values which are given multiples of `q` -/

section Scaled
variable {p i r : ℕ} {Z : List (List ℤ)} {j : Fin r} {X : Fin r → ℤ}

theorem val_scaled (X : Fin r → ℤ) (q : ℤ) (l : List ℤ) : val (fun s => X s * q) l = val X l * q := by
  rw [val, val, Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _).symm

/-- The sum of a level is not zero. -/
theorem Sys.not_sum (h : Sys p i r Z j fun s => X s * (p ^ i : ℕ)) (hp : 0 < p) (e : ℤ) (he : e ≠ 0) (h1 : ((Z.filter fun l => l.getD j 0 = e).map (val X)).sum ≠ 0) : False := by
  have h2 := h.sum e he
  rw [show val (fun s => X s * ((p ^ i : ℕ) : ℤ)) = fun l => val X l * (p ^ i : ℕ) from funext (val_scaled X _), List.sum_map_mul_right] at h2
  exact h1 ((mul_eq_zero.1 h2).resolve_right (by exact_mod_cast (pow_pos hp i).ne'))

/-- The trace is not divisible by `p`. -/
theorem Sys.not_tr (h : Sys p i r Z j fun s => X s * (p ^ i : ℕ)) (hp : 0 < p) (e : ℤ) (g : Fin r) (m : ℤ)
    (h1 : e ≠ 0 ∧ g ≠ j ∧ 2 < X g ∧ ¬ (p : ℤ) ∣ ((Z.filter fun l => l.getD j 0 = e ∧ l.getD g 0 = m).map (val X)).sum) : False :=
  h1.2.2.2 (h.tr e h1.1 g h1.2.1 (mul_lt_mul_of_pos_right h1.2.2.1 (by exact_mod_cast pow_pos hp i)) m (val X) fun l _ _ _ => val_scaled X _ l)

theorem Sys.gap (hp : 0 < p) {l : List ℤ} (h1 : ∀ l' ∈ Z, l'.getD j 0 = l.getD j 0 → val X l < val X l' → val X l + 2 < val X l') :
    ∀ l' ∈ Z, l'.getD j 0 = l.getD j 0 → ∀ n : ℕ, 0 < n → n ≤ p ^ i → val (fun s => X s * (p ^ i : ℕ)) l' ≠ val (fun s => X s * (p ^ i : ℕ)) l + 2 * n := fun l' hl' hj n hn hn' h2 => by
  have hq : (0 : ℤ) < (p ^ i : ℕ) := by exact_mod_cast pow_pos hp i
  rw [val_scaled, val_scaled] at h2
  have h3 : (n : ℤ) ≤ (p ^ i : ℕ) := by exact_mod_cast hn'
  have h4 : (0 : ℤ) < n := by exact_mod_cast hn
  have h5 : val X l < val X l' := lt_of_mul_lt_mul_right (by linarith) hq.le
  have h6 := mul_lt_mul_of_pos_right (h1 l' hl' hj h5) hq
  rw [add_mul] at h6
  linarith

theorem Sys.exists_nat {v : ℤ} (h : 0 < v) (h' : ¬ (p : ℤ) ∣ v) : ∃ m : ℕ, ¬ p ∣ m ∧ v * (p ^ i : ℕ) = (m * p ^ i + 0 : ℕ) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h.le
  exact ⟨m, fun h => h' (by exact_mod_cast h), by push_cast; ring⟩

/-- The next weight does not occur. -/
theorem Sys.not_below (h : Sys p i r Z j fun s => X s * (p ^ i : ℕ)) (hp : 0 < p) (l : List ℤ)
    (h1 : l ∈ Z ∧ 0 < val X l ∧ ¬ (p : ℤ) ∣ val X l ∧ val X l ≠ 2 ∧ (∀ l' ∈ Z, l'.getD j 0 = l.getD j 0 → val X l < val X l' → val X l + 2 < val X l') ∧
      ∀ l' ∈ Z, l'.getD j 0 = l.getD j 0 → val X l ≠ val X l' + 2) : False := by
  obtain ⟨hl, h2, h3, h4, h5, h6⟩ := h1
  have hq : ((p ^ i : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (pow_pos hp i).ne'
  obtain ⟨m, hm, hm'⟩ := Sys.exists_nat (i := i) h2 h3
  obtain ⟨l', h7, h8, h9, -⟩ := h.below l hl m 0 (pow_pos hp i) hm (by rw [val_scaled, hm']) (by rw [val_scaled]; exact fun h => h4 (mul_right_cancel₀ hq h)) (Sys.gap hp h5)
  rw [val_scaled, val_scaled, ← add_mul] at h9
  exact h6 l' h7 h8 (mul_right_cancel₀ hq h9)

/-- The next weight occurs only for vectors which are excluded by parity. -/
theorem Sys.not_below_even (h : Sys p i r Z j fun s => X s * (p ^ i : ℕ)) (hp : 0 < p) (l : List ℤ) (η : Fin r → ℤ)
    (h1 : l ∈ Z ∧ 0 < val X l ∧ ¬ (p : ℤ) ∣ val X l ∧ val X l ≠ 2 ∧ (∀ l' ∈ Z, l'.getD j 0 = l.getD j 0 → val X l < val X l' → val X l + 2 < val X l') ∧
      (∀ l' ∈ Z, l'.getD j 0 = l.getD j 0 → val X l = val X l' + 2 → val η l < val η l') ∧ (∀ m ∈ Z, m.getD j 0 = 0 → 0 < val X m → Even (val X m) → 0 ≤ val η m) ∧ Odd p) : False := by
  obtain ⟨hl, h2, h3, h4, h5, h6, h7, h8⟩ := h1
  have hq : ((p ^ i : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (pow_pos hp i).ne'
  have hq0 : (0 : ℤ) < ((p ^ i : ℕ) : ℤ) := by exact_mod_cast pow_pos hp i
  obtain ⟨m, hm, hm'⟩ := Sys.exists_nat (i := i) h2 h3
  obtain ⟨l', h9, h10, h11, h12⟩ := h.below l hl m 0 (pow_pos hp i) hm (by rw [val_scaled, hm']) (by rw [val_scaled]; exact fun h => h4 (mul_right_cancel₀ hq h)) (Sys.gap hp h5)
  rw [val_scaled, val_scaled, ← add_mul] at h11
  refine absurd (h12 η fun m hm h13 h14 h15 => h7 m hm h13 ?_ ?_) (not_le.2 (h6 l' h9 h10 (mul_right_cancel₀ hq h11)))
  · rw [val_scaled] at h14; exact pos_of_mul_pos_left h14 hq0.le
  · rw [val_scaled, Int.even_mul] at h15
    refine h15.resolve_right fun h16 => ?_
    have h17 : Even (p ^ i) := by exact_mod_cast h16
    exact Nat.not_even_iff_odd.2 h8.pow h17

/-- The next weight does not occur twice. -/
theorem Sys.not_two (h : Sys p i r Z j fun s => X s * (p ^ i : ℕ)) (hp : 0 < p) (l l₁ : List ℤ)
    (h1 : l ∈ Z ∧ l₁ ∈ Z ∧ l ≠ l₁ ∧ l₁.getD j 0 = l.getD j 0 ∧ val X l₁ = val X l ∧ 0 < val X l ∧ ¬ (p : ℤ) ∣ val X l ∧ val X l ≠ 2 ∧
      (∀ l' ∈ Z, l'.getD j 0 = l.getD j 0 → val X l < val X l' → val X l + 2 < val X l') ∧
      (Z.filter fun l' => l'.getD j 0 = l.getD j 0 ∧ val X l = val X l' + 2).length ≤ 1) : False := by
  obtain ⟨hl, hl₁, hne, hj, hv, h2, h3, h4, h5, h6⟩ := h1
  have hq : ((p ^ i : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (pow_pos hp i).ne'
  obtain ⟨m, hm, hm'⟩ := Sys.exists_nat (i := i) h2 h3
  obtain ⟨l', h7, l₁', h8, h9, h10, h11, h12, h13⟩ := h.two l hl l₁ hl₁ hne hj m 0 (pow_pos hp i) hm (by rw [val_scaled, hm']) (by rw [val_scaled, hv, hm'])
    (by rw [val_scaled]; exact fun h => h4 (mul_right_cancel₀ hq h)) (Sys.gap hp h5)
  rw [val_scaled, val_scaled, ← add_mul] at h12 h13
  have e1 : l' ∈ Z.filter fun l' => l'.getD j 0 = l.getD j 0 ∧ val X l = val X l' + 2 := List.mem_filter.2 ⟨h7, decide_eq_true ⟨h10, mul_right_cancel₀ hq h12⟩⟩
  have e2 : l₁' ∈ Z.filter fun l' => l'.getD j 0 = l.getD j 0 ∧ val X l = val X l' + 2 := List.mem_filter.2 ⟨h8, decide_eq_true ⟨h11, mul_right_cancel₀ hq h13⟩⟩
  rcases h14 : Z.filter fun l' => l'.getD j 0 = l.getD j 0 ∧ val X l = val X l' + 2 with _ | ⟨z, _ | ⟨z', T⟩⟩
  · rw [h14] at e1; simp at e1
  · rw [h14, List.mem_singleton] at e1 e2; exact h9 (e1.trans e2.symm)
  · rw [h14] at h6; simp at h6

/-- A level with the values `±10, ±4, ±2, 0`. -/
theorem Sys.not_seven (h : Sys 5 i r Z j fun s => X s * (5 ^ i : ℕ)) (e : ℤ) (la lb lc ld : List ℤ) (h1 : e ≠ 0 ∧ (∀ l ∈ Z, l.getD j 0 = e → val X l = 10 ∨ val X l = 4 ∨ val X l = 2 ∨
      val X l = 0 ∨ val X l = -2 ∨ val X l = -4 ∨ val X l = -10) ∧ (∀ l ∈ Z, ∀ l' ∈ Z, l.getD j 0 = e → l'.getD j 0 = e → val X l = val X l' → l = l') ∧
      (la ∈ Z ∧ lb ∈ Z ∧ lc ∈ Z ∧ ld ∈ Z) ∧ (la.getD j 0 = e ∧ lb.getD j 0 = e ∧ lc.getD j 0 = e ∧ ld.getD j 0 = e) ∧ val X la = 10 ∧ val X lb = 4 ∧ val X lc = 2 ∧ val X ld = 0) :
    False := by
  obtain ⟨he, h2, h3, ⟨ha, hb, hc, hd⟩, ⟨ha', hb', hc', hd'⟩, h4, h5, h6, h7⟩ := h1
  have hq : ((5 ^ i : ℕ) : ℤ) ≠ 0 := by positivity
  refine h.seven rfl e he (fun l hl hle => ?_) (fun l hl l' hl' h8 h9 h10 => h3 l hl l' hl' h8 h9 (mul_right_cancel₀ hq ?_)) la ha lb hb lc hc ld hd ha' hb' hc' hd' ?_ ?_ ?_ ?_
  · rw [val_scaled]
    rcases h2 l hl hle with h | h | h | h | h | h | h <;> rw [h] <;> simp
  · rwa [val_scaled, val_scaled] at h10
  all_goals rw [val_scaled]
  · rw [h4]
  · rw [h5]
  · rw [h6]
  · rw [h7, zero_mul]

end Scaled

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
