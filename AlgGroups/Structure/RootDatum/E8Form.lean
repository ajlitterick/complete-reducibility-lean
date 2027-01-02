/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Cited.CitedGaribaldi
import AlgGroups.Structure.RootDatum.SimplyConnected

/-!
# The Weyl-invariant form of a simply connected group of type `E₈`

For a connected reductive group `G = Spec A` with maximal torus `T = Spec (A ⧸ I)` whose root datum
has type `E₈` (`IsOfDynkinType I hred hT .E8`) and whose coroots span `Y(T)` (`IsSimplyConnected`):

`e8_rootsIrreducible_and_normalisation` proves two things:

* the root system is irreducible (`RootsIrreducible`);
* some `s : ℚ` gives `s (α^∨, α^∨) = 2` for every
  coroot and `s (γ, γ) ∈ 2ℤ` for every `γ ∈ Y(T)`.

The proof: the Cartan matrix of `E₈` is symmetric and connected, so all simple coroots have the
same length; `Y(T)` is the `ℤ`-span of the simple coroots, on which `s (·,·)` is the Cartan form
(even); finally a coroot `α^∨` with `s (α^∨, α^∨) = 2m` equals `m v` with `v ∈ Y(T)` the image of
`α` under `α_i ↦ α_i^∨`, and `s (v, v) = 2/m ∈ 2ℤ` forces `m = 1`.
-/

open CategoryTheory AlgebraicGeometry Submodule

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

/-- `Y(T) ⊗ ℚ = Hom(X(T), ℚ)` is spanned by `Y(T)`. -/
lemma span_range_cocharToRat
    {k : Type u} [Field k] [IsAlgClosed k]
    {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hT : IsTorus k (Spec[k] (A ⧸ I))) :
    span ℚ (Set.range (cocharToRat (k := k) (I := I))) = ⊤ := by
  let : Module.Free ℤ (CharLattice k I) := free_charLattice I hT
  let : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT
  let bs := Module.Free.chooseBasis ℤ (CharLattice k I)
  refine eq_top_iff.mpr fun v _ => ?_
  have hv : v = ∑ i, v (bs i) • cocharToRat (bs.coord i).toAddMonoidHom := by
    refine AddMonoidHom.ext fun x => ?_
    conv_lhs => rw [← bs.sum_repr x, map_sum]
    simp [Module.Basis.coord_apply, mul_comm]
  rw [hv]
  exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨_, rfl⟩)

/-- Propagation along the non-zero entries of a matrix. -/
private lemma propagate {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (p : Fin n → Prop)
    (step : ∀ i j, M i j ≠ 0 → p i → p j) (S : Finset (Fin n)) (hS : ∀ i ∈ S, p i) :
    ∀ j ∈ S ∪ Finset.univ.filter (fun j => ∃ i ∈ S, M i j ≠ 0), p j := by
  intro j hj
  rcases Finset.mem_union.mp hj with h | h
  · exact hS j h
  · obtain ⟨i, hi, hM⟩ := (Finset.mem_filter.mp h).2
    exact step i j hM (hS i hi)

private def grow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ Finset.univ.filter (fun j => ∃ i ∈ S, M i j ≠ 0)

private lemma grow_E8 : (grow (CartanMatrix.E 8))^[7] {0} = Finset.univ := by decide

/-- Connectedness of the `E₈` diagram, as an induction principle. -/
lemma E8_connected (p : Fin 8 → Prop) (h0 : p 0)
    (step : ∀ i j, CartanMatrix.E 8 i j ≠ 0 → p i → p j) (j : Fin 8) : p j := by
  have key : ∀ m (S : Finset (Fin 8)), (∀ i ∈ S, p i) →
      ∀ i ∈ (grow (CartanMatrix.E 8))^[m] S, p i := by
    intro m
    induction m with
    | zero => intro S hS; simpa using hS
    | succ m ih =>
      intro S hS
      rw [Function.iterate_succ_apply']
      exact propagate _ p step _ (ih S hS)
  exact key 7 {0} (by simpa using h0) j (by rw [grow_E8]; exact Finset.mem_univ j)

private lemma E8_symm (i j : Fin 8) : CartanMatrix.E 8 i j = CartanMatrix.E 8 j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Connectedness of the `E₈` diagram from any node. -/
lemma E8_connected' (i₀ : Fin 8) (p : Fin 8 → Prop) (h0 : p i₀)
    (step : ∀ i j, CartanMatrix.E 8 i j ≠ 0 → p i → p j) (j : Fin 8) : p j := by
  have hsymm : ∀ i j : Fin 8, CartanMatrix.E 8 i j = CartanMatrix.E 8 j i := E8_symm
  have h0' : p 0 := by
    by_contra hp0
    have := E8_connected (fun j => ¬ p j) hp0 (fun i j hij hi hj =>
      hi (step j i (by rwa [hsymm]) hj)) i₀
    exact this h0
  exact E8_connected p h0' step j


variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

section E8


local notation "B" => weylInvariantForm hT

/-- Shorthand: `α^∨ ∈ Y(T) ⊗ ℚ`. -/
private noncomputable abbrev C (hred : IsReductive k (Spec[k] A))
    (hT : IsMaxTorusIdeal k A I) (a : rootSet I hT.isTorus) : CharLattice k I →+ ℚ :=
  cocharToRat ((reductiveRootDatum I hred hT).coroot a)

private lemma C_apply (a b : rootSet I hT.isTorus) :
    C hred hT a b.1 = ((reductiveRootDatum I hred hT).pairing b a : ℚ) := rfl

private lemma B_C_right (a : rootSet I hT.isTorus) (v : CharLattice k I →+ ℚ) :
    B v (C hred hT a) = B (C hred hT a) (C hred hT a) / 2 * v a.1 :=
  weylInvariantForm_coroot_right hred hT a.2 v

private lemma B_symm (u v : CharLattice k I →+ ℚ) : B u v = B v u :=
  (weylInvariantForm_isSymm hT).eq u v

private lemma C_ne_zero (a : rootSet I hT.isTorus) : C hred hT a ≠ 0 := by
  intro h
  have := C_apply hred hT a a
  rw [h, RootPairing.pairing_same] at this
  simp at this

private lemma len_pos (a : rootSet I hT.isTorus) :
    0 < B (C hred hT a) (C hred hT a) :=
  weylInvariantForm_pos_of_ne_zero hT _ (C_ne_zero hred hT a)

/-- **The `E₈` form normalisation.** -/
theorem e8_rootsIrreducible_and_normalisation (hE8 : IsOfDynkinType I hred hT .E8)
    (hsc : IsSimplyConnected I hred hT) :
    RootsIrreducible I hred hT ∧ ∃ s : ℚ,
      (∀ α ∈ rootSet I hT.isTorus,
        s * B (cocharToRat ((weylRootDatum I hred hT).coroot α))
          (cocharToRat ((weylRootDatum I hred hT).coroot α)) = 2) ∧
      (∀ y : CocharLattice k I, ∃ m : ℤ, s * B (cocharToRat y) (cocharToRat y) = 2 * m) := by
  obtain ⟨b, e, he⟩ := hE8
  -- simple roots and the Cartan matrix
  let a : Fin 8 → rootSet I hT.isTorus := fun i => (e i : rootSet I hT.isTorus)
  have hpair : ∀ i j, ((reductiveRootDatum I hred hT).pairing (a i) (a j) : ℤ) = CartanMatrix.E 8 i j := by
    intro i j
    have := congrFun (congrFun he i) j
    change b.cartanMatrix (e i) (e j) = CartanMatrix.E 8 i j at this
    rw [← this, RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def]
    exact ((reductiveRootDatum I hred hT).algebraMap_pairingIn ℤ _ _).symm
  have hsupp : ∀ x ∈ b.support, ∃ i, a i = x := fun x hx => ⟨e.symm ⟨x, hx⟩, by simp [a]⟩
  set ℓ : rootSet I hT.isTorus → ℚ := fun c => B (C hred hT c) (C hred hT c)
    with hℓdef
  -- `B(α_i^∨, α_j^∨) = ℓ_j / 2 ⟨α_j, α_i^∨⟩`
  have hBij : ∀ c d : rootSet I hT.isTorus,
      B (C hred hT c) (C hred hT d) = ℓ d / 2 * ((reductiveRootDatum I hred hT).pairing d c : ℚ) := by
    intro c d; rw [B_C_right hred hT]; rfl
  -- all simple coroots have the same length
  have hℓ : ∀ j, ℓ (a j) = ℓ (a 0) := by
    refine fun j => (E8_connected (fun j => ℓ (a j) = ℓ (a 0)) rfl ?_ j)
    intro i j hij hi
    rw [← hi]
    have h1 := hBij (a i) (a j)
    have h2 := hBij (a j) (a i)
    rw [B_symm hT, h2, hpair, hpair, E8_symm j i] at h1
    have : (CartanMatrix.E 8 i j : ℚ) ≠ 0 := by exact_mod_cast hij
    have := mul_right_cancel₀ this h1
    linarith
  set s : ℚ := 2 / ℓ (a 0) with hs
  have hℓ0 : 0 < ℓ (a 0) := len_pos hred hT _
  have hsℓ : ∀ j, s * ℓ (a j) = 2 := fun j => by
    rw [hℓ, hs]; field_simp
  -- `Y(T)` is the `ℤ`-span of the simple coroots
  have hY : ∀ y : CocharLattice k I, y ∈ span ℤ ((reductiveRootDatum I hred hT).coroot '' (↑b.support : Set (rootSet I hT.isTorus))) := by
    intro y
    rw [b.span_int_coroot_support]
    have : y ∈ span ℤ (Set.range (reductiveRootDatum I hred hT).coroot) := by rw [hsc]; trivial
    exact this
  -- `s B(y, α_j^∨) = ⟨α_j, y⟩`
  have hint1 : ∀ (y : CharLattice k I →+ ℚ) j, s * B y (C hred hT (a j)) = y (a j).1 := by
    intro y j
    rw [B_C_right hred hT]
    linear_combination (y (a j).1 / 2) * hsℓ j
  -- `s B(y, z) ∈ ℤ` on `Y(T)`
  have hint : ∀ y z : CocharLattice k I, ∃ n : ℤ,
      s * B (cocharToRat y) (cocharToRat z) = n := by
    intro y z
    induction hY z using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hsupp c hc
      exact ⟨y (a j).1, by rw [hint1]; simp⟩
    | zero => exact ⟨0, by simp [show cocharToRat (0 : CocharLattice k I) = 0 by ext; simp]⟩
    | add x z _ _ hx hz =>
      obtain ⟨n, hn⟩ := hx; obtain ⟨m, hm⟩ := hz
      refine ⟨n + m, ?_⟩
      rw [show cocharToRat (x + z) = cocharToRat x + cocharToRat z by ext; simp, map_add,
        mul_add, hn, hm]; push_cast; ring
    | smul c x _ hx =>
      obtain ⟨n, hn⟩ := hx
      refine ⟨c * n, ?_⟩
      rw [cocharToRat_zsmul, map_smul, smul_eq_mul, ← mul_assoc, mul_comm s, mul_assoc, hn]
      push_cast; ring
  -- evenness
  have heven : ∀ y : CocharLattice k I, ∃ m : ℤ,
      s * B (cocharToRat y) (cocharToRat y) = 2 * m := by
    intro y
    induction hY y using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hsupp c hc
      exact ⟨1, by rw [Int.cast_one, mul_one]; exact hsℓ j⟩
    | zero => exact ⟨0, by simp [show cocharToRat (0 : CocharLattice k I) = 0 by ext; simp]⟩
    | add x z _ _ hx hz =>
      obtain ⟨n, hn⟩ := hx; obtain ⟨m, hm⟩ := hz
      obtain ⟨r, hr⟩ := hint x z
      refine ⟨n + m + r, ?_⟩
      have hzx : s * B (cocharToRat z) (cocharToRat x) = r := by rw [B_symm hT]; exact hr
      rw [show cocharToRat (x + z) = cocharToRat x + cocharToRat z by ext; simp]
      simp only [map_add, LinearMap.add_apply]
      push_cast
      linear_combination hn + hm + hr + hzx
    | smul c x _ hx =>
      obtain ⟨n, hn⟩ := hx
      refine ⟨c * c * n, ?_⟩
      rw [cocharToRat_zsmul]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      push_cast
      linear_combination ((c : ℚ) * c) * hn
  -- `B(w, α_j^∨) = 0` for all simple `j` and `w ∈ Y(T) ⊗ ℚ` forces `w = 0`
  have hspanQ : ∀ w : CharLattice k I →+ ℚ,
      w ∈ span ℚ (Set.range fun j => C hred hT (a j)) := by
    intro w
    have htop : span ℚ (Set.range (cocharToRat (k := k) (I := I))) ≤
        span ℚ (Set.range fun j => C hred hT (a j)) := by
      rw [span_le]
      rintro - ⟨y, rfl⟩
      induction hY y using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c, hc, rfl⟩ := hx
        obtain ⟨j, rfl⟩ := hsupp c hc
        exact subset_span ⟨j, rfl⟩
      | zero => simp [show cocharToRat (0 : CocharLattice k I) = 0 by ext; simp]
      | add x z _ _ hx hz =>
        rw [show cocharToRat (x + z) = cocharToRat x + cocharToRat z by ext; simp]
        exact add_mem hx hz
      | smul c x _ hx =>
        rw [cocharToRat_zsmul]; exact smul_mem _ _ hx
    exact htop (by rw [span_range_cocharToRat hT.isTorus]; trivial)
  have horth : ∀ w : CharLattice k I →+ ℚ,
      (∀ j, B w (C hred hT (a j)) = 0) → w = 0 := by
    intro w hw
    have hall : ∀ u ∈ span ℚ (Set.range fun j => C hred hT (a j)), B w u = 0 := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hw j
      | zero => simp
      | add x z _ _ hx hz => rw [map_add, hx, hz, add_zero]
      | smul c x _ hx => rw [map_smul, hx, smul_zero]
    by_contra h
    have := weylInvariantForm_pos_of_ne_zero hT w h
    rw [hall w (hspanQ w)] at this
    exact lt_irrefl _ this
  refine ⟨⟨⟨_, (a 0).2⟩, ?_⟩, s, ?_, heven⟩
  · -- irreducibility
    intro V hV hV0
    obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
    have hcV : ∀ c : rootSet I hT.isTorus, ∀ u ∈ V, u c.1 ≠ 0 → C hred hT c ∈ V := by
      intro c u hu huc
      have h1 := hV c.1 c.2 u hu
      have h2 : u c.1 • C hred hT c ∈ V := by
        have := sub_mem hu h1
        rwa [sub_sub_cancel] at this
      have := smul_mem V (u c.1)⁻¹ h2
      rwa [smul_smul, inv_mul_cancel₀ huc, one_smul] at this
    obtain ⟨j₀, hj₀⟩ : ∃ j, v (a j).1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (horth v fun j => by rw [B_C_right hred hT, h j, mul_zero])
    have hall : ∀ j, C hred hT (a j) ∈ V := by
      refine E8_connected' j₀ (fun j => C hred hT (a j) ∈ V) (hcV _ v hvV hj₀) ?_
      intro i j hij hi
      refine hcV (a j) _ hi ?_
      rw [C_apply hred hT, hpair, E8_symm]
      exact_mod_cast hij
    refine eq_top_iff.mpr fun w _ => ?_
    have : span ℚ (Set.range fun j => C hred hT (a j)) ≤ V := by
      rw [span_le]; rintro - ⟨j, rfl⟩; exact hall j
    exact this (hspanQ w)
  · -- every coroot has `s`-length `2`
    intro α hα
    let c : rootSet I hT.isTorus := ⟨α, hα⟩
    change s * ℓ c = 2
    obtain ⟨m, hm⟩ := heven ((reductiveRootDatum I hred hT).coroot c)
    change s * ℓ c = 2 * m at hm
    -- the image `y` of `α` under `α_i ↦ α_i^∨`
    have hroot : ∀ x ∈ span ℤ ((reductiveRootDatum I hred hT).root '' (↑b.support : Set (rootSet I hT.isTorus))), ∃ y : CocharLattice k I,
        ∀ j, y (a j).1 = (reductiveRootDatum I hred hT).coroot (a j) x := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c', hc', rfl⟩ := hx
        obtain ⟨i, rfl⟩ := hsupp c' hc'
        refine ⟨(reductiveRootDatum I hred hT).coroot (a i), fun j => ?_⟩
        change (reductiveRootDatum I hred hT).pairing (a j) (a i) = (reductiveRootDatum I hred hT).pairing (a i) (a j)
        rw [hpair, hpair, E8_symm]
      | zero => exact ⟨0, fun j => by simp⟩
      | add x z _ _ hx hz =>
        obtain ⟨y, hy⟩ := hx; obtain ⟨y', hy'⟩ := hz
        exact ⟨y + y', fun j => by simp [hy, hy']⟩
      | smul n x _ hx =>
        obtain ⟨y, hy⟩ := hx
        exact ⟨n • y, fun j => by simp [hy]⟩
    obtain ⟨y, hy⟩ := hroot _ (b.root_mem_span_int c)
    have hs0 : s ≠ 0 := by rw [hs]; positivity
    have hw : C hred hT c - (m : ℚ) • cocharToRat y = 0 := by
      refine horth _ fun j => ?_
      have e1 := hint1 (C hred hT c) j
      have e2 := hint1 (cocharToRat y) j
      have e3 : B (C hred hT c) (C hred hT (a j)) =
          ℓ c / 2 * (C hred hT (a j)) c.1 := by rw [B_symm hT, B_C_right hred hT]
      rw [cocharToRat_apply, hy] at e2
      have e4 : (C hred hT (a j)) c.1 = (((reductiveRootDatum I hred hT).coroot (a j) ((reductiveRootDatum I hred hT).root c) : ℤ) : ℚ) := rfl
      apply mul_left_cancel₀ hs0
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [mul_zero, mul_sub, mul_left_comm, e2, e3, ← e4]
      linear_combination (C hred hT (a j) c.1 / 2) * hm
    have hc : C hred hT c = (m : ℚ) • cocharToRat y := sub_eq_zero.mp hw
    obtain ⟨m', hm'⟩ := heven y
    have hℓc : 0 < ℓ c := len_pos hred hT c
    have hmpos : (0 : ℚ) < m := by
      have : 0 < s * ℓ c := mul_pos (by rw [hs]; positivity) hℓc
      linarith
    have hmm : (m : ℚ) = m * m * m' := by
      have : s * ℓ c = m * m * (s * B (cocharToRat y) (cocharToRat y)) := by
        change s * B (C hred hT c) (C hred hT c) = _
        rw [hc]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
      rw [hm', hm] at this
      linarith
    have hmz : m = m * m * m' := by exact_mod_cast hmm
    have hm0 : 0 < m := by exact_mod_cast hmpos
    have h1 : m * m' = 1 := by
      have : m * (m * m' - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · omega
      · linarith
    have : m = 1 := Int.eq_one_of_mul_eq_one_right hm0.le h1
    rw [hm, this]; norm_num

end E8

end GroupScheme
end AlgebraicGeometry
