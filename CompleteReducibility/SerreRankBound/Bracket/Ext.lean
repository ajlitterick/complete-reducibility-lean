/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Char.Chain

/-!
# Extensions of the trivial module for `SL₂` which do not split: the action of `x(t)` on a vector of weight zero

Let `ω : SL₂(k) → GL(V)` be a rational representation in odd characteristic `p`, let `W` be a submodule, and let `v₀ ∈ V` be a vector with `ω(g) v₀ - v₀ ∈ W` for all `g`.

* `exists_fixed_or_top`: **either the coset `v₀ + W` contains a fixed vector, or for some `i` it contains a vector `v` of weight zero such that the coefficient of `t ^ ((p - 1) pⁱ)` in
  `ω(x(t)) v` is not zero.** By `SL2Ext.exists_fixed_or_link_poly` the quotient of a minimal extension by a maximal submodule is a nonsplit extension of the trivial module by
  `(L(p - 2) ⊗ L(1)^[1])^[i]`, and in this extension `x(t) v` has a nonzero component in the highest weight space.
-/

open Matrix Polynomial SL2Poly SL2Restricted SL2Restricted.IsRestricted SL2Ext Module.End

universe u

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

open LeviProjection

variable {k : Type u} [Field k] [IsAlgClosed k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {p : ℕ} [Fact p.Prime]

/-- Elements with a nonzero entry in the corner are products `y(s) h(a) x(t)`. -/
theorem eq_lower_tor_upper (g : SpecialLinearGroup (Fin 2) k) (h : g 0 0 ≠ 0) : ∃ s t, g = lower s * tor (Units.mk0 _ h) * upper t := by
  refine ⟨g 1 0 / g 0 0, g 0 1 / g 0 0, ?_⟩
  have hd := SL2Poly.det_eq g
  apply ext_fin <;> simp only [mul_fin] <;> simp [lower, upper, tor]
  · field_simp
  · field_simp
  · field_simp; linear_combination hd

/-- A functional which is a multiple of itself under the torus with the largest weight is invariant under `y(s)`. If it is zero on `x(t) v` for all `t`, then it is zero on `ω(g) v` for all `g`. -/
theorem eq_zero_of_upper {D : ℕ} {ω : SpecialLinearGroup (Fin 2) k →* Module.End k V} (hy : PolyLE D fun t => ω (lower t)) {f : Module.Dual k V} {n : ℤ}
    (hf : ∀ r w, f (ω (tor r) w) = ((r ^ n : kˣ) : k) * f w) {ι : Type*} {b : ι → V} (hb : Submodule.span k (Set.range b) = ⊤) {w : ι → ℤ} (hw : ∀ i, w i ≤ n)
    (hbw : ∀ i r, ω (tor r) (b i) = ((r ^ w i : kˣ) : k) • b i) {v : V} (hv : ∀ t, f (ω (upper t) v) = 0) (g : SpecialLinearGroup (Fin 2) k) : f (ω g v) = 0 := by
  have hinf : Infinite k := IsAlgClosed.instInfinite
  have h1 : ∀ s, f ∘ₗ ω (lower s) = f := fun s => by
    refine LinearMap.ext_on_range hb fun i => ?_
    rw [LinearMap.comp_apply]
    obtain ⟨q, -, hq⟩ := hy f (b i)
    replace hq : ∀ t, f (ω (lower t) (b i)) = q.eval t := hq
    have h2 : ∀ {j}, q.coeff j ≠ 0 → j = 0 := fun {j} hj => by
      have := coeff_of_homog (q := q) (m := n - w i) (ε := -1) (fun r t => by
        rw [← hq, ← hq]
        have h3 := congrArg f (LinearMap.congr_fun (tor_lower ω r t) (b i))
        rw [mul_apply_eq_comp, mul_apply_eq_comp, hf, hbw, map_smul, map_smul, smul_eq_mul] at h3
        rw [_root_.zpow_sub, Units.val_mul, mul_assoc, mul_left_comm, h3, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]) hj
      have := hw i
      omega
    have h3 : q = C (q.coeff 0) := by
      ext j
      rw [coeff_C]
      split_ifs with h
      · rw [h]
      · by_contra h0; exact h (h2 h0)
    have h4 := hq 0
    rw [lower_zero, map_one] at h4
    rw [hq, h3, eval_C, ← eval_C (x := 0) (a := q.coeff 0), ← h3, ← h4]; rfl
  have h2 : ∀ g : SpecialLinearGroup (Fin 2) k, g 0 0 ≠ 0 → f (ω g v) = 0 := fun g hg => by
    obtain ⟨s, t, h3⟩ := eq_lower_tor_upper g hg
    rw [h3, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ← LinearMap.comp_apply f, h1, hf, hv, mul_zero]
  by_cases h0 : g 0 0 = 0
  · obtain ⟨q, -, hq⟩ := hy (f ∘ₗ ω g) v
    replace hq : ∀ t, (f ∘ₗ ω g) (ω (lower t) v) = q.eval t := hq
    have h3 : ∀ r : k, r ≠ 0 → q.eval r = 0 := fun r hr => by
      rw [← hq, LinearMap.comp_apply, ← mul_apply_eq_comp, ← map_mul]
      refine h2 _ ?_
      have hd := SL2Poly.det_eq g
      rw [h0, zero_mul, zero_sub] at hd
      have h5 : g 0 1 ≠ 0 := fun h => by rw [h, zero_mul, neg_zero] at hd; exact zero_ne_one hd
      rw [mul_fin]; simp [lower, h0, h5, hr]
    have h4 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot _ ((Set.finite_singleton (0 : k)).infinite_compl.mono fun r hr => h3 r hr)
    have h5 := hq 0
    rw [h4, eval_zero, lower_zero, map_one] at h5
    exact h5
  · exact h2 g h0

variable [CharP k p]

/-- The case of a simple submodule. -/
theorem exists_top_of_link {D i : ℕ} {ω : SpecialLinearGroup (Fin 2) k →* Module.End k V} (hx : PolyLE D fun t => ω (upper t)) (hy : PolyLE D fun t => ω (lower t)) {W : Submodule k V}
    (hq : ∀ g v, ω g v - v ∈ W) (hs : ∀ N ≤ W, (∀ g, ∀ v ∈ N, ω g v ∈ N) → N = ⊥ ∨ N = W) (hl : IsLink p i ω W) {v : V} (hvW : v ∉ W)
    (hspan : W ⊔ Submodule.span k {v} = ⊤) (hv : ∀ t, ω (tor t) v = v) (hn : ¬ ∀ g, ω g v = v) :
    ∃ (f : Module.Dual k V) (q : k[X]), (∀ t, f (ω (upper t) v) = q.eval t) ∧ q.coeff ((p - 1) * p ^ i) ≠ 0 := by
  have hinf : Infinite k := IsAlgClosed.instInfinite
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨b, hli, hb, hb1, hb2, -⟩ := hl
  let j₀ : Fin (p - 1) := ⟨p - 2, by omega⟩
  let B : (Fin (p - 1) ⊕ Fin (p - 1)) ⊕ Unit → V := Sum.elim b fun _ => v
  let w : (Fin (p - 1) ⊕ Fin (p - 1)) ⊕ Unit → ℤ := Sum.elim (Sum.elim (fun j => 2 * ((j : ℤ) + 1) * p ^ i) fun j => -(2 * ((j : ℤ) + 1) * p ^ i)) fun _ => 0
  have hBw : ∀ x r, ω (tor r) (B x) = ((r ^ w x : kˣ) : k) • B x := fun x r => by
    rcases x with (j | j) | ⟨⟩
    · exact hb1 r j
    · exact hb2 r j
    · change ω (tor r) v = ((r ^ (0 : ℤ) : kˣ) : k) • v
      rw [hv, zpow_zero, Units.val_one, one_smul]
  have hBs : Submodule.span k (Set.range B) = ⊤ := by
    rw [Set.Sum.elim_range, Submodule.span_union, hb, Set.range_const, hspan]
  have hBi : LinearIndependent k B := by
    refine hli.sum_type (LinearIndependent.of_subsingleton () fun h => hvW (h ▸ W.zero_mem)) ?_
    rw [hb, Set.range_const, Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx'
    by_cases hc : c = 0
    · rw [hc, zero_smul]
    · exact absurd ((W.smul_mem_iff hc).1 hx) hvW
  let bas := Module.Basis.mk hBi hBs.ge
  have hbas : ∀ x, bas x = B x := fun x => Module.Basis.mk_apply _ _ x
  let f : Module.Dual k V := bas.coord (.inl (.inl j₀))
  have hfB : ∀ x, f (B x) = if x = .inl (.inl j₀) then 1 else 0 := fun x => by
    rw [← hbas]
    change bas.repr (bas x) _ = _
    rw [bas.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  set n : ℤ := w (.inl (.inl j₀)) with hnd
  have hf : ∀ r w', f (ω (tor r) w') = ((r ^ n : kˣ) : k) * f w' := fun r w' => by
    have h1 : f ∘ₗ ω (tor r) = ((r ^ n : kˣ) : k) • f := LinearMap.ext_on_range hBs fun x => by
      rw [LinearMap.comp_apply, hBw, map_smul, LinearMap.smul_apply, hfB, smul_eq_mul, smul_eq_mul]
      split_ifs with h
      · rw [h]
      · rw [mul_zero, mul_zero]
    exact LinearMap.congr_fun h1 w'
  have hpi : (0 : ℤ) < (p : ℤ) ^ i := by positivity
  have hn' : n = 2 * (((p - 1) * p ^ i : ℕ) : ℤ) := by
    change 2 * (((p - 2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ i = _
    rw [show ((p - 2 : ℕ) : ℤ) + 1 = ((p - 1 : ℕ) : ℤ) by omega]; push_cast; ring
  have hw : ∀ x, w x ≤ n := fun x => by
    have h1 : ∀ j : Fin (p - 1), 2 * ((j : ℤ) + 1) * (p : ℤ) ^ i ≤ n := fun j => by
      change _ ≤ 2 * (((p - 2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ i
      refine mul_le_mul_of_nonneg_right ?_ hpi.le
      have := j.2; omega
    have h0 : ∀ j : Fin (p - 1), 0 ≤ 2 * ((j : ℤ) + 1) * (p : ℤ) ^ i := fun j => by positivity
    rcases x with (j | j) | ⟨⟩
    · exact h1 j
    · exact le_trans (neg_nonpos.2 (h0 j)) ((h0 j).trans (h1 j))
    · exact (h0 j₀).trans (h1 j₀)
  obtain ⟨q, -, hq'⟩ := hx f v
  refine ⟨f, q, hq', fun hq0 => ?_⟩
  -- otherwise `f` is zero on the orbit of `v`
  have h1 : q = 0 := by
    ext j
    rw [coeff_zero]
    by_contra hj
    have h2 := coeff_of_homog (q := q) (m := n) (ε := 1) (fun r t => by
      rw [← hq', ← hq', ← hf, ← mul_apply_eq_comp, tor_upper, mul_apply_eq_comp, hv]) hj
    rw [hn'] at h2
    exact hj (by rw [show j = (p - 1) * p ^ i by omega]; exact hq0)
  have h2 := eq_zero_of_upper hy hf hBs hw hBw (v := v) fun t => by rw [hq', h1, eval_zero]
  have hfv : f v = 0 := by have := h2 1; rwa [map_one] at this
  let R : Submodule k V := Submodule.span k (Set.range fun g => ω g v - v)
  have hR : R ≤ W := Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact hq g v)
  have hRs : ∀ g, ∀ x ∈ R, ω g x ∈ R := fun g x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      have h3 : ω g (ω h v - v) = (ω (g * h) v - v) - (ω g v - v) := by rw [map_mul, mul_apply_eq_comp, map_sub]; abel
      change ω g (ω h v - v) ∈ R
      rw [h3]
      exact R.sub_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
    | zero => rw [map_zero]; exact R.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact R.add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact R.smul_mem _ hx
  rcases hs R hR hRs with h3 | h3
  · refine hn fun g => sub_eq_zero.1 ((Submodule.mem_bot k).1 (h3 ▸ Submodule.subset_span ⟨g, rfl⟩))
  · have h4 : B (.inl (.inl j₀)) ∈ R := by
      rw [h3, ← hb]; exact Submodule.subset_span ⟨.inl j₀, rfl⟩
    have h5 : ∀ x ∈ R, f x = 0 := fun x hx => by
      have : R ≤ LinearMap.ker f := Submodule.span_le.2 (by
        rintro _ ⟨g, rfl⟩
        change f (ω g v - v) = 0
        rw [map_sub, h2, hfv, sub_zero])
      exact this hx
    have h6 := h5 _ h4
    rw [hfB, ite_eq_left rfl] at h6
    exact one_ne_zero h6

/-- **Extensions of the trivial module.** Let `W` be a submodule and `ω(g) v₀ - v₀ ∈ W` for all `g`. Then `v₀ + W` contains a fixed vector, or for some `i` it contains a vector `v` of
weight zero such that `ω(x(t)) v` has a nonzero coefficient at `t ^ ((p - 1) pⁱ)`. -/
theorem exists_fixed_or_top (h2 : Odd p) {D : ℕ} {ω : SpecialLinearGroup (Fin 2) k →* Module.End k V} (hx : PolyLE D fun t => ω (upper t)) (hy : PolyLE D fun t => ω (lower t))
    {W : Submodule k V} (hW : ∀ g, ∀ v ∈ W, ω g v ∈ W) {v₀ : V} (hq : ∀ g, ω g v₀ - v₀ ∈ W) : (∃ v, v - v₀ ∈ W ∧ ∀ g, ω g v = v) ∨
      ∃ (i : ℕ) (v : V) (f : Module.Dual k V) (q : k[X]), v - v₀ ∈ W ∧ (∀ t, ω (tor t) v = v) ∧ (∀ t, f (ω (upper t) v) = q.eval t) ∧ q.coeff ((p - 1) * p ^ i) ≠ 0 := by
  classical
  have hinf : Infinite k := IsAlgClosed.instInfinite
  -- a minimal extension
  let C : Set (Submodule k V) := {N | N ≤ W ∧ (∀ g, ∀ v ∈ N, ω g v ∈ N) ∧ ∃ v, v - v₀ ∈ W ∧ ∀ g, ω g v - v ∈ N}
  obtain ⟨W', ⟨hW'W, hW', v₁, hv₁, hq₁⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ C) (fun S : Submodule k V => Module.finrank k S)
    ⟨W, le_rfl, hW, v₀, by rw [sub_self]; exact W.zero_mem, hq⟩
  have hmin' : ∀ N, N ≤ W' → (∀ g, ∀ v ∈ N, ω g v ∈ N) → (∃ v, v - v₀ ∈ W ∧ ∀ g, ω g v - v ∈ N) → N = W' := fun N hN hNs hNv =>
    Submodule.eq_of_le_of_finrank_le hN ((le_total _ _).elim id (hmin ⟨hN.trans hW'W, hNs, hNv⟩))
  by_cases h0 : W' = ⊥
  · exact .inl ⟨v₁, hv₁, fun g => sub_eq_zero.1 ((Submodule.mem_bot k).1 (h0 ▸ hq₁ g))⟩
  right
  -- a vector of weight zero
  obtain ⟨-, -, -, -, -, -, -, P, hP⟩ := exists_triple h2 hx hy
  obtain ⟨v, hv1, hv⟩ := exists_weight_lift hP (fun t => hW' (tor t)) 0 (v₀ := v₁) fun t => by rw [zpow_zero, Units.val_one, one_smul]; exact hq₁ _
  have hv : ∀ t, ω (tor t) v = v := fun t => by have := hv t; rwa [zpow_zero, Units.val_one, one_smul] at this
  have hvW : v - v₀ ∈ W := by have := W.add_mem (hW'W hv1) hv₁; rwa [sub_add_sub_cancel] at this
  have hqv : ∀ g, ω g v - v ∈ W' := fun g => by
    have h1 := W'.sub_mem (W'.add_mem (hW' g _ hv1) (hq₁ g)) hv1
    rwa [map_sub, show ω g v - ω g v₁ + (ω g v₁ - v₁) - (v - v₁) = ω g v - v by abel] at h1
  -- a maximal submodule of `W'`
  obtain ⟨N, ⟨hNW, hNs, hNne⟩, hNmax⟩ : ∃ N : Submodule k V, (N ≤ W' ∧ (∀ g, ∀ v ∈ N, ω g v ∈ N) ∧ N ≠ W') ∧
      ∀ N' : Submodule k V, N' ≤ W' → (∀ g, ∀ v ∈ N', ω g v ∈ N') → N ≤ N' → N' = N ∨ N' = W' := by
    let C : Set (Submodule k V) := {N | N ≤ W' ∧ (∀ g, ∀ v ∈ N, ω g v ∈ N) ∧ N ≠ W'}
    obtain ⟨N, hN, h⟩ := (wellFounded_gt (α := Submodule k V)).has_min C ⟨⊥, bot_le, fun g v hv => by rw [(Submodule.mem_bot k).1 hv, map_zero]; exact Submodule.zero_mem _, Ne.symm h0⟩
    refine ⟨N, hN, fun N' h1 h2 h3 => ?_⟩
    by_contra hc
    push Not at hc
    exact h N' ⟨h1, h2, hc.2⟩ (lt_of_le_of_ne h3 (Ne.symm hc.1))
  have hvW' : v ∉ W' := fun hvm => hNne (by
    -- then `0` is a fixed vector of the coset
    have h3 := hmin' N hNW hNs ⟨0, ?_, fun g => by rw [map_zero, sub_zero]; exact N.zero_mem⟩
    · exact h3
    · have := W.sub_mem hvW (hW'W hvm); rwa [sub_sub_cancel_left, ← zero_sub] at this)
  -- the quotient
  let M := W' ⊔ Submodule.span k {v}
  have hWM : W' ≤ M := le_sup_left
  have hvM : v ∈ M := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hM : ∀ {x}, x ∈ M → ∃ s ∈ W', ∃ c : k, x = s + c • v := fun {x} hx => by
    obtain ⟨s, hs, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨s, hs, c, rfl⟩
  have hMq : ∀ g, ∀ x ∈ M, ω g x - x ∈ W' := fun g x hx => by
    obtain ⟨s, hs, c, rfl⟩ := hM hx
    rw [map_add, map_smul, show ω g s + c • ω g v - (s + c • v) = (ω g s - s) + c • (ω g v - v) by module]
    exact W'.add_mem (W'.sub_mem (hW' g s hs) hs) (W'.smul_mem _ (hqv g))
  have hMs : ∀ g, ∀ x ∈ M, ω g x ∈ M := fun g x hx => by have := M.add_mem (hWM (hMq g x hx)) hx; rwa [sub_add_cancel] at this
  let ω₁ := res ω M hMs
  have hx₁ : PolyLE D fun t => ω₁ (upper t) := PolyLE.res hMs hx
  have hy₁ : PolyLE D fun t => ω₁ (lower t) := PolyLE.res hMs hy
  let S : Submodule k M := N.comap M.subtype
  have hS : ∀ g, ∀ v ∈ S, ω₁ g v ∈ S := fun g v hv => hNs g _ hv
  let ω' : SpecialLinearGroup (Fin 2) k →* Module.End k (M ⧸ S) :=
    { toFun := fun g => S.mapQ S (ω₁ g) (hS g)
      map_one' := by ext v; exact congrArg S.mkQ (LinearMap.congr_fun (map_one ω₁) v)
      map_mul' := fun g h => by ext v; exact congrArg S.mkQ (LinearMap.congr_fun (map_mul ω₁ g h) v) }
  have hω' : ∀ g v, ω' g (S.mkQ v) = S.mkQ (ω₁ g v) := fun g v => rfl
  have hpoly : ∀ {s : k → SpecialLinearGroup (Fin 2) k}, PolyLE D (fun t => ω₁ (s t)) → PolyLE D fun t => ω' (s t) := fun {s} h f v => by
    obtain ⟨v, rfl⟩ := S.mkQ_surjective v
    exact h (f ∘ₗ S.mkQ) v
  let W₁ : Submodule k (M ⧸ S) := (W'.comap M.subtype).map S.mkQ
  have hSW : S ≤ W'.comap M.subtype := fun x hx => hNW hx
  have hmem : ∀ x : M, S.mkQ x ∈ W₁ ↔ x.1 ∈ W' := fun x => by
    refine ⟨fun ⟨w, hw, h⟩ => ?_, fun h => Submodule.mem_map_of_mem h⟩
    have h3 : w - x ∈ S := (Submodule.Quotient.eq S).1 h
    have := W'.sub_mem hw (hNW h3)
    change w.1 - (w.1 - x.1) ∈ W' at this
    rwa [sub_sub_cancel] at this
  have hW₁s : ∀ g, ∀ x ∈ W₁, ω' g x ∈ W₁ := by
    rintro g _ ⟨w, hw, rfl⟩; exact (hmem _).2 (hW' g _ hw)
  have hW₁q : ∀ g x, ω' g x - x ∈ W₁ := fun g x => by
    obtain ⟨x, rfl⟩ := S.mkQ_surjective x
    rw [hω', ← map_sub]; exact (hmem _).2 (hMq g x.1 x.2)
  have hsimple : ∀ N₁ ≤ W₁, (∀ g, ∀ v ∈ N₁, ω' g v ∈ N₁) → N₁ = ⊥ ∨ N₁ = W₁ := fun N₁ hN₁ hN₁s => by
    let N' : Submodule k V := (N₁.comap S.mkQ).map M.subtype
    have hN' : ∀ x : M, x.1 ∈ N' ↔ S.mkQ x ∈ N₁ := fun x => by
      constructor
      · rintro ⟨y, hy, hxy⟩; rwa [← Subtype.ext hxy]
      · exact fun h => ⟨x, h, rfl⟩
    have hN'M : ∀ x ∈ N', ∃ h : x ∈ M, S.mkQ ⟨x, h⟩ ∈ N₁ := by rintro _ ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
    rcases hNmax N' (fun x hx => by obtain ⟨h, h3⟩ := hN'M x hx; exact (hmem ⟨x, h⟩).1 (hN₁ h3))
      (fun g x hx => by obtain ⟨h, h3⟩ := hN'M x hx; exact (hN' ⟨_, hMs g x h⟩).2 (hN₁s g _ h3))
      (fun x hx => (hN' ⟨x, hWM (hNW hx)⟩).2 (by
        rw [show S.mkQ ⟨x, hWM (hNW hx)⟩ = 0 from (Submodule.Quotient.mk_eq_zero S).2 hx]; exact N₁.zero_mem)) with h | h
    · left
      refine eq_bot_iff.2 fun y hy => ?_
      obtain ⟨y, rfl⟩ := S.mkQ_surjective y
      have h3 := (hN' y).2 hy
      rw [h] at h3
      exact (Submodule.mem_bot k).2 ((Submodule.Quotient.mk_eq_zero S).2 h3)
    · right
      refine le_antisymm hN₁ fun y hy => ?_
      obtain ⟨y, rfl⟩ := S.mkQ_surjective y
      exact (hN' y).1 (h ▸ (hmem y).1 hy)
  let u : M ⧸ S := S.mkQ ⟨v, hvM⟩
  have hNv : ¬ ∃ v, v - v₀ ∈ W ∧ ∀ g, ω g v - v ∈ N := fun h => hNne (hmin' N hNW hNs h)
  rcases exists_fixed_or_link_poly h2 (hpoly hx₁) (hpoly hy₁) hW₁s hW₁q hsimple u with ⟨y, h3, h4⟩ | ⟨i, hl⟩
  · exfalso
    obtain ⟨y, rfl⟩ := S.mkQ_surjective y
    refine hNv ⟨y.1, ?_, fun g => (Submodule.Quotient.eq S).1 (h4 g)⟩
    rw [← map_sub, hmem] at h3
    have := W.add_mem (hW'W h3) hvW
    change y.1 - v + (v - v₀) ∈ W at this
    rwa [sub_add_sub_cancel] at this
  · obtain ⟨f, q, h3, h4⟩ := exists_top_of_link (v := u) (hpoly hx₁) (hpoly hy₁) hW₁q hsimple hl (fun h => hvW' ((hmem _).1 h)) (by
        refine eq_top_iff.2 fun y _ => ?_
        obtain ⟨y, rfl⟩ := S.mkQ_surjective y
        obtain ⟨s, hs, c, hy⟩ := hM y.2
        have h5 : y = ⟨s, hWM hs⟩ + c • ⟨v, hvM⟩ := Subtype.ext hy
        rw [h5, map_add, map_smul]
        exact Submodule.add_mem_sup ((hmem _).2 hs) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (fun t => by rw [hω']; exact congrArg S.mkQ (Subtype.ext (hv t))) fun h => hNv ⟨v, hvW, fun g => (Submodule.Quotient.eq S).1 (h g)⟩
    obtain ⟨f', hf'⟩ := LinearMap.exists_extend (f ∘ₗ S.mkQ)
    refine ⟨i, v, f', q, hvW, hv, fun t => ?_, h4⟩
    rw [← h3]
    exact LinearMap.congr_fun hf' (ω₁ (upper t) ⟨v, hvM⟩)

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
