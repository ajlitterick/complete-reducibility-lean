/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.ClosedSubsystems

/-!
# The Borel–de Siebenthal theorem

The rational dual space, the dominant chamber and the fundamental alcove, and the theorem that a proper closed subsystem lies in a maximal one, by
discrete minimisation over the alcove.
-/

open Matrix Function Relation

namespace AlgebraicGeometry

namespace GroupScheme

universe u

/-! ### Rational Dual Space, Dominant Chamber, Alcove Minimisation, and Borel–de Siebenthal -/

section BorelDeSiebenthal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
variable {P : RootDatum ι X Y} [P.IsReduced]

/-- The rational dual of the root lattice, `E = Hom_ℤ(ℤΦ, ℚ)`. -/
abbrev RootDualQ (P : RootDatum ι X Y) := P.rootSpan ℤ →ₗ[ℤ] ℚ

/-- Contragredient action of `w : P.weylGroup` on `f : RootDualQ P`: `(w • f)(x) = f(w⁻¹ x)`. -/
noncomputable def weylActDualQ (w : P.weylGroup) (f : RootDualQ P) : RootDualQ P where
  toFun x := f ⟨w⁻¹.1.weightMap x.1,
    (SetLike.ext_iff.mp (rootSpan_map_weyl w⁻¹) _).mp (Submodule.mem_map_of_mem x.2)⟩
  map_add' x y := by
    have hmem : ∀ u : P.rootSpan ℤ, w⁻¹.1.weightMap u.1 ∈ P.rootSpan ℤ := fun u =>
      (SetLike.ext_iff.mp (rootSpan_map_weyl w⁻¹) _).mp (Submodule.mem_map_of_mem u.2)
    have heq : (⟨w⁻¹.1.weightMap (x + y).1, hmem (x + y)⟩ : P.rootSpan ℤ) =
        ⟨w⁻¹.1.weightMap x.1, hmem x⟩ + ⟨w⁻¹.1.weightMap y.1, hmem y⟩ := Subtype.ext (map_add _ _ _)
    exact (congrArg f heq).trans (map_add f _ _)
  map_smul' r x := by
    have hmem : ∀ u : P.rootSpan ℤ, w⁻¹.1.weightMap u.1 ∈ P.rootSpan ℤ := fun u =>
      (SetLike.ext_iff.mp (rootSpan_map_weyl w⁻¹) _).mp (Submodule.mem_map_of_mem u.2)
    have heq : (⟨w⁻¹.1.weightMap (r • x).1, hmem (r • x)⟩ : P.rootSpan ℤ) =
        r • ⟨w⁻¹.1.weightMap x.1, hmem x⟩ := Subtype.ext (map_smul _ _ _)
    exact (congrArg f heq).trans (map_smul f _ _)

omit [Finite ι] [RootPairing.IsReduced P] in
lemma weylActDualQ_apply_root (w : P.weylGroup) (f : RootDualQ P) (α : ι) :
    weylActDualQ w f (P.rootSpanMem ℤ α) = f (P.rootSpanMem ℤ (w⁻¹.1.indexEquiv α)) := by
  change f ⟨w⁻¹.1.weightMap (P.root α), _⟩ = f (P.rootSpanMem ℤ (w⁻¹.1.indexEquiv α))
  congr 1
  exact Subtype.ext (RootPairing.Hom.root_weightMap_apply P P α w⁻¹.1.toHom)

omit [Finite ι] [RootPairing.IsReduced P] in
lemma weylActDualQ_mul (w₁ w₂ : P.weylGroup) (f : RootDualQ P) :
    weylActDualQ (w₁ * w₂) f = weylActDualQ w₁ (weylActDualQ w₂ f) := by
  ext ⟨x, hx⟩
  change f ⟨(w₁ * w₂)⁻¹.1.weightMap x, _⟩ = f ⟨w₂⁻¹.1.weightMap (w₁⁻¹.1.weightMap x), _⟩
  congr 1
  apply Subtype.ext
  change (w₁ * w₂)⁻¹.1.weightMap x = w₂⁻¹.1.weightMap (w₁⁻¹.1.weightMap x)
  rw [_root_.mul_inv_rev]
  rfl

/-- Evaluation of a coroot-lattice element `t ∈ ℤΦ^∨` as a `ℤ`-valued functional in `RootDualQ P`. -/
def evalCorootQ (t : P.corootSpan ℤ) : RootDualQ P where
  toFun x := (P.toLinearMap x.1 t.1 : ℚ)
  map_add' x y := by simp
  map_smul' r x := by simp

omit [Finite ι] [RootPairing.IsReduced P] in
lemma evalCorootQ_coroot (α : ι) (x : P.rootSpan ℤ) :
    evalCorootQ (P.flip.rootSpanMem ℤ α) x = (P.toLinearMap x.1 (P.coroot α) : ℚ) := rfl

omit [Finite ι] [RootPairing.IsReduced P] in
lemma evalCorootQ_coroot_root (α β : ι) :
    evalCorootQ (P.flip.rootSpanMem ℤ α) (P.rootSpanMem ℤ β) = (P.pairing β α : ℚ) := by
  change (P.toLinearMap (P.root β) (P.coroot α) : ℚ) = _
  rw [RootPairing.root_coroot_eq_pairing]

/-- The reflection element `s_α` in `P.weylGroup`. -/
def weylRefl (P : RootDatum ι X Y) (α : ι) : P.weylGroup :=
  ⟨RootPairing.Equiv.reflection P α, Subgroup.subset_closure ⟨α, rfl⟩⟩

omit [Finite ι] [RootPairing.IsReduced P] in
lemma weylRefl_inv (α : ι) : (weylRefl P α)⁻¹ = weylRefl P α :=
  Subtype.ext (RootPairing.Equiv.reflection_inv P α)

-- Keep the published instance arguments explicit, including reducedness in the dual-form lemmas.
lemma weylActDualQ_refl {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    {P : RootDatum ι X Y} [P.IsReduced] (α : ι) (f : RootDualQ P) :
    weylActDualQ (weylRefl P α) f =
      f - f (P.rootSpanMem ℤ α) • evalCorootQ (P.flip.rootSpanMem ℤ α) := by
  ext ⟨x, hx⟩
  change f ⟨(weylRefl P α)⁻¹.1.weightMap x, _⟩ =
    f ⟨x, hx⟩ - f (P.rootSpanMem ℤ α) * (P.toLinearMap x (P.coroot α) : ℚ)
  have hmem : P.reflection α x ∈ P.rootSpan ℤ := by
    rw [RootPairing.reflection_apply]
    exact Submodule.sub_mem _ hx (Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩))
  have hsub : (⟨(weylRefl P α)⁻¹.1.weightMap x, by
      have h1 := rootSpan_map_weyl (weylRefl P α)⁻¹; rw [← h1]; exact Submodule.mem_map_of_mem hx⟩ : P.rootSpan ℤ) =
      ⟨P.reflection α x, hmem⟩ := by
    apply Subtype.ext; rw [weylRefl_inv]; rfl
  have h1 : (⟨P.reflection α x, hmem⟩ : P.rootSpan ℤ) =
      ⟨x, hx⟩ - (P.toLinearMap x (P.coroot α)) • P.rootSpanMem ℤ α := by
    apply Subtype.ext
    change P.reflection α x = x - P.toLinearMap x (P.coroot α) • P.root α
    rw [RootPairing.reflection_apply]; rfl
  rw [hsub, h1, map_sub, map_zsmul, zsmul_eq_mul, mul_comm]

omit [Finite ι] [RootPairing.IsReduced P] in
lemma weylActDualQ_evalCorootQ (w : P.weylGroup) (t : P.corootSpan ℤ) :
    weylActDualQ w (evalCorootQ t) =
      evalCorootQ ⟨w⁻¹.1.coweightMap t.1, by
        have := corootSpan_comap_weyl w⁻¹
        exact (SetLike.ext_iff.mp this t.1).mpr t.2⟩ := by
  ext ⟨x, hx⟩
  change (P.toLinearMap (w⁻¹.1.weightMap x) t.1 : ℚ) =
    (P.toLinearMap x (w⁻¹.1.coweightMap t.1) : ℚ)
  congr 1
  have h := RootPairing.Hom.weight_coweight_transpose_apply P P t.1 w⁻¹.1.toHom
  exact congrArg (fun φ => φ x) h

lemma weylActDualQ_refl_evalCorootQ_self (α : ι) :
    weylActDualQ (weylRefl P α) (evalCorootQ (P.flip.rootSpanMem ℤ α)) =
      -evalCorootQ (P.flip.rootSpanMem ℤ α) := by
  rw [weylActDualQ_refl, evalCorootQ_coroot_root, P.pairing_same]
  ext x
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul,
    Int.cast_ofNat]
  ring

/-- Canonical `W`-invariant positive-definite `ℚ`-bilinear form on `RootDualQ P`:
`dualFormQ f g = ∑ α : ι, f(α) * g(α)`. -/
noncomputable def dualFormQ (f g : RootDualQ P) : ℚ :=
  letI : Fintype ι := Fintype.ofFinite ι
  ∑ α : ι, f (P.rootSpanMem ℤ α) * g (P.rootSpanMem ℤ α)

omit [RootPairing.IsReduced P] in
lemma dualFormQ_symm (f g : RootDualQ P) : dualFormQ f g = dualFormQ g f := by
  simp only [dualFormQ]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [RootPairing.IsReduced P] in
lemma dualFormQ_add_left (f₁ f₂ g : RootDualQ P) :
    dualFormQ (f₁ + f₂) g = dualFormQ f₁ g + dualFormQ f₂ g := by
  simp only [dualFormQ, LinearMap.add_apply, add_mul, Finset.sum_add_distrib]

lemma dualFormQ_add_right {P : RootDatum ι X Y} [P.IsReduced] (f g₁ g₂ : RootDualQ P) :
    dualFormQ f (g₁ + g₂) = dualFormQ f g₁ + dualFormQ f g₂ := by
  rw [dualFormQ_symm, dualFormQ_add_left, dualFormQ_symm, dualFormQ_symm g₂]

omit [RootPairing.IsReduced P] in
lemma dualFormQ_sub_left (f₁ f₂ g : RootDualQ P) :
    dualFormQ (f₁ - f₂) g = dualFormQ f₁ g - dualFormQ f₂ g := by
  simp only [dualFormQ, LinearMap.sub_apply, sub_mul, Finset.sum_sub_distrib]

omit [RootPairing.IsReduced P] in
lemma dualFormQ_neg_right (f g : RootDualQ P) : dualFormQ f (-g) = -dualFormQ f g := by
  simp only [dualFormQ, LinearMap.neg_apply, mul_neg, Finset.sum_neg_distrib]

omit [RootPairing.IsReduced P] in
lemma dualFormQ_smul_left (c : ℚ) (f g : RootDualQ P) :
    dualFormQ (c • f) g = c * dualFormQ f g := by
  simp only [dualFormQ, LinearMap.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma dualFormQ_smul_right {P : RootDatum ι X Y} [P.IsReduced] (c : ℚ) (f g : RootDualQ P) :
    dualFormQ f (c • g) = c * dualFormQ f g := by
  rw [dualFormQ_symm, dualFormQ_smul_left, dualFormQ_symm]

lemma dualFormQ_weyl {P : RootDatum ι X Y} [P.IsReduced] (w : P.weylGroup) (f g : RootDualQ P) :
    dualFormQ (weylActDualQ w f) (weylActDualQ w g) = dualFormQ f g := by
  let : Fintype ι := Fintype.ofFinite ι
  simp only [dualFormQ, weylActDualQ_apply_root]
  exact Equiv.sum_comp w⁻¹.1.indexEquiv fun α => f (P.rootSpanMem ℤ α) * g (P.rootSpanMem ℤ α)

omit [RootPairing.IsReduced P] in
lemma dualFormQ_self_pos_of_ne_zero {f : RootDualQ P} (hf : f ≠ 0) : 0 < dualFormQ f f := by
  let : Fintype ι := Fintype.ofFinite ι
  have hex : ∃ α : ι, f (P.rootSpanMem ℤ α) ≠ 0 := by
    by_contra hall; push Not at hall
    apply hf; ext ⟨x, hx⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨α, rfl⟩; exact hall α
    · exact map_zero f
    · intro u v hu hv ihu ihv
      have : (⟨u + v, Submodule.add_mem _ hu hv⟩ : P.rootSpan ℤ) = ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
      rw [this, map_add, ihu, ihv]; simp
    · intro r u hu ihu
      have : (⟨r • u, Submodule.smul_mem _ r hu⟩ : P.rootSpan ℤ) = r • ⟨u, hu⟩ := rfl
      rw [this, map_smul, ihu]; simp
  obtain ⟨α, hα⟩ := hex
  simp only [dualFormQ]
  exact Finset.sum_pos' (fun β _ => mul_self_nonneg _) ⟨α, Finset.mem_univ _, mul_self_pos.mpr hα⟩

lemma dualFormQ_evalCorootQ_pos {P : RootDatum ι X Y} [P.IsReduced] (α : ι) :
    0 < dualFormQ (evalCorootQ (P.flip.rootSpanMem ℤ α)) (evalCorootQ (P.flip.rootSpanMem ℤ α)) := by
  refine dualFormQ_self_pos_of_ne_zero fun h0 => ?_
  have h := congrArg (fun f : RootDualQ P => f (P.rootSpanMem ℤ α)) h0
  rw [evalCorootQ_coroot_root, P.pairing_same] at h
  norm_num at h

/-- Key reflection-orthogonality identity:
`2 * dualFormQ f (evalCorootQ α^∨) = f(α) * dualFormQ (evalCorootQ α^∨) (evalCorootQ α^∨)`. -/
lemma two_mul_dualFormQ_evalCorootQ (f : RootDualQ P) (α : ι) :
    2 * dualFormQ f (evalCorootQ (P.flip.rootSpanMem ℤ α)) =
      f (P.rootSpanMem ℤ α) *
        dualFormQ (evalCorootQ (P.flip.rootSpanMem ℤ α)) (evalCorootQ (P.flip.rootSpanMem ℤ α)) := by
  let u := evalCorootQ (P.flip.rootSpanMem ℤ α)
  have h1 : dualFormQ f u = dualFormQ (weylActDualQ (weylRefl P α) f) (weylActDualQ (weylRefl P α) u) :=
    (dualFormQ_weyl (weylRefl P α) f u).symm
  rw [weylActDualQ_refl α f, weylActDualQ_refl_evalCorootQ_self α,
    dualFormQ_neg_right, dualFormQ_sub_left, dualFormQ_smul_left] at h1
  linarith

/-- **Dominant-chamber conjugation** (20 lines via `ρ = ∑_{α > 0} α`):
for any base `b` and any `f : RootDualQ P`, there exists `w : P.weylGroup` such that
`0 ≤ (weylActDualQ w f) (α_j)` for every simple root `j : b.support`. -/
theorem exists_weyl_dominant_dualQ (b : P.Base) (f : RootDualQ P) :
    ∃ w : P.weylGroup, ∀ j : b.support, 0 ≤ weylActDualQ w f (P.rootSpanMem ℤ j.1) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let posSet : Finset ι := Finset.univ.filter fun α => b.IsPos α
  let ρ : P.rootSpan ℤ := ∑ α ∈ posSet, P.rootSpanMem ℤ α
  -- `s_j (ρ) = ρ - 2 α_j` for every `j : b.support`.
  have hs_ρ : ∀ j : b.support,
      (⟨(weylRefl P j.1).1.weightMap ρ.1,
        (SetLike.ext_iff.mp (rootSpan_map_weyl (weylRefl P j.1)) _).mp
          (Submodule.mem_map_of_mem ρ.2)⟩ : P.rootSpan ℤ) =
        ρ - (2 : ℤ) • P.rootSpanMem ℤ j.1 := by
    intro j
    apply Subtype.ext
    simp only [Submodule.coe_sub, SetLike.val_smul, Submodule.coe_sum, ρ]
    change P.reflection j.1 (∑ α ∈ posSet, P.root α) = (∑ α ∈ posSet, P.root α) - (2 : ℤ) • P.root j.1
    rw [map_sum]
    have hj_mem : j.1 ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isPos_of_mem_support j.2⟩
    rw [← Finset.add_sum_erase _ _ hj_mem, ← Finset.add_sum_erase _ _ hj_mem]
    have hrest : ∑ α ∈ posSet.erase j.1, P.reflection j.1 (P.root α) =
        ∑ α ∈ posSet.erase j.1, P.root α := by
      refine Finset.sum_bij (fun α _ => P.reflectionPerm j.1 α) ?_ ?_ ?_ ?_
      · intro α hα
        rw [Finset.mem_erase, Finset.mem_filter] at hα ⊢
        refine ⟨fun h => ?_, Finset.mem_univ _, hα.2.2.reflectionPerm j.2 hα.1⟩
        have h1 : α = P.reflectionPerm j.1 j.1 := by
          have := congrArg (P.reflectionPerm j.1) h
          simpa using this
        have hpos_j := b.isPos_of_mem_support j.2
        have hpos_α := hα.2.2
        have hneg_ht : b.height (P.reflectionPerm j.1 j.1) = -b.height j.1 := b.height_reflectionPerm_self j.1
        rw [h1, RootPairing.Base.isPos_iff, hneg_ht] at hpos_α
        rw [RootPairing.Base.isPos_iff] at hpos_j
        omega
      · intro α₁ _ α₂ _ h; exact (P.reflectionPerm j.1).injective h
      · intro α hα
        rw [Finset.mem_erase, Finset.mem_filter] at hα
        refine ⟨P.reflectionPerm j.1 α, ?_, by simp⟩
        rw [Finset.mem_erase, Finset.mem_filter]
        refine ⟨fun h => ?_, Finset.mem_univ _, hα.2.2.reflectionPerm j.2 hα.1⟩
        have h1 : α = P.reflectionPerm j.1 j.1 := by
          have := congrArg (P.reflectionPerm j.1) h
          simpa using this
        have hpos_j := b.isPos_of_mem_support j.2
        have hpos_α := hα.2.2
        have hneg_ht : b.height (P.reflectionPerm j.1 j.1) = -b.height j.1 := b.height_reflectionPerm_self j.1
        rw [h1, RootPairing.Base.isPos_iff, hneg_ht] at hpos_α
        rw [RootPairing.Base.isPos_iff] at hpos_j
        omega
      · intro α _; exact (RootPairing.root_reflectionPerm P j.1 α).symm
    rw [hrest, RootPairing.reflection_apply_self]
    module
  -- Maximise `w ↦ weylActDualQ w f ρ` by factoring through the finite set `Equiv.Perm ι`.
  let valOfPerm : Equiv.Perm ι → ℚ := fun σ => ∑ α ∈ posSet, f (P.rootSpanMem ℤ (σ α))
  have hval_eq : ∀ w : P.weylGroup, weylActDualQ w f ρ = valOfPerm w⁻¹.1.indexEquiv := fun w => by
    simp only [ρ, map_sum, weylActDualQ_apply_root, valOfPerm]
  let imgs : Finset (Equiv.Perm ι) :=
    Finset.univ.filter fun σ : Equiv.Perm ι => ∃ w : P.weylGroup, w⁻¹.1.indexEquiv = σ
  have himgs_ne : imgs.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by rw [inv_one]; rfl⟩⟩⟩
  obtain ⟨σmax, hσ_mem, hσ_max⟩ := Finset.exists_max_image imgs valOfPerm himgs_ne
  obtain ⟨w, hwσ⟩ := (Finset.mem_filter.mp hσ_mem).2
  refine ⟨w, fun j => ?_⟩
  have hle : weylActDualQ (weylRefl P j.1 * w) f ρ ≤ weylActDualQ w f ρ := by
    rw [hval_eq, hval_eq, hwσ]
    exact hσ_max _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨weylRefl P j.1 * w, rfl⟩⟩)
  rw [weylActDualQ_mul] at hle
  have hval : weylActDualQ (weylRefl P j.1) (weylActDualQ w f) ρ =
      weylActDualQ w f ρ - 2 * weylActDualQ w f (P.rootSpanMem ℤ j.1) := by
    have hmem_ρ : (weylRefl P j.1)⁻¹.1.weightMap ρ.1 ∈ P.rootSpan ℤ :=
      (SetLike.ext_iff.mp (rootSpan_map_weyl (weylRefl P j.1)⁻¹) _).mp (Submodule.mem_map_of_mem ρ.2)
    change weylActDualQ w f ⟨(weylRefl P j.1)⁻¹.1.weightMap ρ.1, hmem_ρ⟩ = _
    have h1 : (⟨(weylRefl P j.1)⁻¹.1.weightMap ρ.1, hmem_ρ⟩ : P.rootSpan ℤ) =
        ρ - (2 : ℤ) • P.rootSpanMem ℤ j.1 := by
      convert hs_ρ j using 1
      apply Subtype.ext
      change (weylRefl P j.1)⁻¹.1.weightMap ρ.1 = (weylRefl P j.1).1.weightMap ρ.1
      rw [weylRefl_inv]
    rw [h1, map_sub, map_zsmul, zsmul_eq_mul]
    norm_num
  linarith

/-- If a nonzero `f : RootDualQ P` vanishes on a closed subsystem `Ψ`, then for some `w : P.weylGroup`
and `i : b.support`, `weylImage w Ψ ⊆ {γ | rootCoeff b γ i = 0}`. -/
lemma exists_levi_of_ortho_dualQ (b : P.Base) {Ψ : Set ι} (hΨ : IsClosedSubsystem P Ψ)
    (f : RootDualQ P) (hf_ne : f ≠ 0) (hf_zero : ∀ β ∈ Ψ, f (P.rootSpanMem ℤ β) = 0) :
    ∃ (w : P.weylGroup) (i : b.support), ∀ γ ∈ weylImage w Ψ, rootCoeff b γ i = 0 := by
  obtain ⟨w, hw_dom⟩ := exists_weyl_dominant_dualQ b f
  have hwf_ne : weylActDualQ w f ≠ 0 := by
    intro h0
    apply hf_ne
    have h := congrArg (weylActDualQ w⁻¹) h0
    rw [← weylActDualQ_mul, inv_mul_cancel] at h
    have h1 : weylActDualQ (1 : P.weylGroup) f = f := by
      ext ⟨x, hx⟩
      change f ⟨(1 : P.weylGroup)⁻¹.1.weightMap x, _⟩ = f ⟨x, hx⟩
      congr 1; apply Subtype.ext
      change (1 : P.weylGroup)⁻¹.1.weightMap x = x
      rw [inv_one]; rfl
    have h0' : weylActDualQ w⁻¹ 0 = 0 := by ext x; rfl
    rw [h1, h0'] at h
    exact h
  have hex_pos : ∃ i : b.support, 0 < weylActDualQ w f (P.rootSpanMem ℤ i.1) := by
    by_contra hall; push Not at hall
    have hall0 : ∀ i : b.support, weylActDualQ w f (P.rootSpanMem ℤ i.1) = 0 := fun i =>
      le_antisymm (hall i) (hw_dom i)
    apply hwf_ne
    ext x
    have hsum := b.toWeightBasisInt.sum_repr x
    rw [← hsum, map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [map_zsmul]
      have hj : b.toWeightBasisInt j = P.rootSpanMem ℤ j.1 :=
        Subtype.ext (RootPairing.Base.coe_toWeightBasisInt_apply b j)
      rw [hj, hall0 j, smul_zero]
  obtain ⟨i, hi_pos⟩ := hex_pos
  refine ⟨w, i, fun γ hγ => ?_⟩
  have hpos_case : ∀ u ∈ weylImage w Ψ, b.IsPos u → rootCoeff b u i = 0 := by
    rintro u ⟨β, hβ, rfl⟩ hu_pos
    have hzero : weylActDualQ w f (P.rootSpanMem ℤ (w.1.indexEquiv β)) = 0 := by
      rw [weylActDualQ_apply_root]
      have h1 : w⁻¹.1.indexEquiv (w.1.indexEquiv β) = β := by
        have hinv : (w⁻¹ * w : P.weylGroup) = 1 := inv_mul_cancel w
        exact congrArg (fun g : P.weylGroup => g.1.indexEquiv β) hinv
      rw [h1]
      exact hf_zero β hβ
    have hsum_zero : ∑ j : b.support,
        (rootCoeff b (w.1.indexEquiv β) j : ℚ) * weylActDualQ w f (P.rootSpanMem ℤ j.1) = 0 := by
      have hx : P.rootSpanMem ℤ (w.1.indexEquiv β) =
          ∑ j : b.support, rootCoeff b (w.1.indexEquiv β) j • P.rootSpanMem ℤ j.1 :=
        Subtype.ext (by
          simp only [Submodule.coe_sum, SetLike.val_smul]
          exact root_eq_sum_rootCoeff b (w.1.indexEquiv β))
      rw [hx, map_sum] at hzero
      simpa only [map_zsmul, zsmul_eq_mul] using hzero
    have hterm_nn : ∀ j : b.support,
        0 ≤ (rootCoeff b (w.1.indexEquiv β) j : ℚ) * weylActDualQ w f (P.rootSpanMem ℤ j.1) := fun j =>
      mul_nonneg (by exact_mod_cast rootCoeff_nonneg_of_isPos b hu_pos j) (hw_dom j)
    have hi_term : (rootCoeff b (w.1.indexEquiv β) i : ℚ) * weylActDualQ w f (P.rootSpanMem ℤ i.1) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm_nn j).mp hsum_zero i (Finset.mem_univ i)
    have hcast0 : (rootCoeff b (w.1.indexEquiv β) i : ℚ) = 0 :=
      (mul_eq_zero.mp hi_term).resolve_right (ne_of_gt hi_pos)
    exact Int.cast_eq_zero.mp hcast0
  let := P.indexNeg
  rcases RootPairing.Base.IsPos.or_neg b γ with hpos | hneg
  · exact hpos_case γ hγ hpos
  · have hneg_mem : P.reflectionPerm γ γ ∈ weylImage w Ψ :=
      (hΨ.weylImage w).neg_mem hγ (by rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])
    have h0 := hpos_case (P.reflectionPerm γ γ) hneg_mem hneg
    rw [rootCoeff_neg] at h0
    omega

/-- **Discrete Alcove Minimisation Theorem** (pure `ℚ` + `Nat.find`, zero topology):
For any irreducible `P` (with unique component `C₀` of base `b` and highest root `θ`) and any
`f : RootDualQ P`, there exist `w : P.weylGroup` and `t : P.corootSpan ℤ` such that
`g = weylActDualQ w f + evalCorootQ t` lies in the closed fundamental alcove:
`∀ j : b.support, 0 ≤ g(α_j)` and `g(θ) ≤ 1`. -/
theorem exists_mem_closedAlcove (b : P.Base) [Subsingleton (Component b)] (C₀ : Component b)
    (f : RootDualQ P) :
    ∃ (w : P.weylGroup) (t : P.corootSpan ℤ),
      let g := weylActDualQ w f + evalCorootQ t
      (∀ j : b.support, 0 ≤ g (P.rootSpanMem ℤ j.1)) ∧
      g (P.rootSpanMem ℤ (highestRootOfComp b C₀)) ≤ 1 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let θ := highestRootOfComp b C₀
  have hθ_pos : 0 < b.height θ := isPos_highestRootOfComp b C₀
  -- Define interior alcove point `x₀ : RootDualQ P` with `x₀(α_j) = 1 / (b.height θ + 1)`.
  let H : ℕ := (b.height θ).toNat + 1
  have hH_pos : (0 : ℚ) < (H : ℚ) := Nat.cast_pos.mpr (by omega)
  have hH_eq : (H : ℚ) = (b.height θ : ℚ) + 1 := by
    have : ((b.height θ).toNat : ℤ) = b.height θ := Int.toNat_of_nonneg (le_of_lt hθ_pos)
    dsimp only [H]; push_cast; exact_mod_cast congrArg (· + 1) this
  let x₀ : RootDualQ P :=
    (b.toWeightBasisInt.constr ℤ fun _ : b.support => (1 / (H : ℚ)))
  have hx₀_simple : ∀ j : b.support, x₀ (P.rootSpanMem ℤ j.1) = 1 / (H : ℚ) := fun j => by
    have hj : P.rootSpanMem ℤ j.1 = b.toWeightBasisInt j :=
      Subtype.ext (RootPairing.Base.coe_toWeightBasisInt_apply b j).symm
    rw [hj]
    exact b.toWeightBasisInt.constr_basis ℤ _ j
  have hx₀_θ : x₀ (P.rootSpanMem ℤ θ) = (b.height θ : ℚ) / (H : ℚ) := by
    have hθ_sum : P.rootSpanMem ℤ θ = ∑ j : b.support, rootCoeff b θ j • P.rootSpanMem ℤ j.1 :=
      Subtype.ext (by simp only [Submodule.coe_sum, SetLike.val_smul]; exact root_eq_sum_rootCoeff b θ)
    rw [hθ_sum, map_sum]
    simp only [map_zsmul, zsmul_eq_mul, hx₀_simple, mul_one_div, ← Finset.sum_div]
    congr 1
    rw [height_eq_sum_rootCoeff b θ, Int.cast_sum]
  have hx₀_θ_lt : x₀ (P.rootSpanMem ℤ θ) < 1 := by
    rw [hx₀_θ, div_lt_one hH_pos, hH_eq]; linarith
  -- Common denominator `q` for `f` on `b.support`.
  let q : ℕ := ∏ j : b.support, (f (P.rootSpanMem ℤ j.1)).den
  have hq_pos : 0 < q := Finset.prod_pos fun j _ => (f (P.rootSpanMem ℤ j.1)).pos
  have hf_int : ∀ x : P.rootSpan ℤ, ∃ z : ℤ, (q : ℚ) * f x = (z : ℚ) := by
    intro x
    have hx := b.toWeightBasisInt.sum_repr x
    rw [← hx, map_sum, Finset.mul_sum]
    have hterm : ∀ j : b.support, ∃ z : ℤ,
        (q : ℚ) * f (b.toWeightBasisInt.repr x j • b.toWeightBasisInt j) = (z : ℚ) := by
      intro j
      rw [map_zsmul]
      have hj : b.toWeightBasisInt j = P.rootSpanMem ℤ j.1 :=
        Subtype.ext (RootPairing.Base.coe_toWeightBasisInt_apply b j)
      rw [hj, zsmul_eq_mul]
      have hdvd : (f (P.rootSpanMem ℤ j.1)).den ∣ q := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      generalize f (P.rootSpanMem ℤ j.1) = r at hdvd ⊢
      refine ⟨b.toWeightBasisInt.repr x j * r.num * (q / r.den : ℕ), ?_⟩
      have hmul : (q / r.den : ℕ) * r.den = q := Nat.div_mul_cancel hdvd
      have hmulQ : ((q / r.den : ℕ) : ℚ) * (r.den : ℚ) = (q : ℚ) := by exact_mod_cast hmul
      have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have hden_mul : (r.den : ℚ) * r = (r.num : ℚ) := by
        conv_lhs => rhs; rw [← Rat.num_div_den r]
        exact mul_div_cancel₀ _ hden_ne
      have hqr : (q : ℚ) * r = (r.num : ℚ) * ((q / r.den : ℕ) : ℚ) := by
        calc (q : ℚ) * r = ((q / r.den : ℕ) : ℚ) * ((r.den : ℚ) * r) := by rw [← hmulQ]; ring
          _ = ((q / r.den : ℕ) : ℚ) * (r.num : ℚ) := by rw [hden_mul]
          _ = (r.num : ℚ) * ((q / r.den : ℕ) : ℚ) := by ring
      rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast]
      calc (q : ℚ) * ((b.toWeightBasisInt.repr x j : ℚ) * r)
          = (b.toWeightBasisInt.repr x j : ℚ) * ((q : ℚ) * r) := by ring
        _ = (b.toWeightBasisInt.repr x j : ℚ) * ((r.num : ℚ) * ((q / r.den : ℕ) : ℚ)) := by rw [hqr]
        _ = _ := by ring
    choose zs hzs using hterm
    refine ⟨∑ j : b.support, zs j, ?_⟩
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ => hzs j
  -- So for every `g = w • f + evalCorootQ t`, `D * (g - x₀)` is `ℤ`-valued on `P.rootSpan ℤ`,
  -- where `D := q * H > 0`, hence `D^2 * dualFormQ (g - x₀) (g - x₀)` is a natural number.
  let D : ℕ := q * H
  have hD_pos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr (Nat.mul_pos hq_pos (by omega))
  have hD_int : ∀ (w : P.weylGroup) (t : P.corootSpan ℤ) (α : ι),
      ∃ z : ℤ, (D : ℚ) * ((weylActDualQ w f + evalCorootQ t - x₀) (P.rootSpanMem ℤ α)) = (z : ℚ) := by
    intro w t α
    obtain ⟨zf, hzf⟩ := hf_int (P.rootSpanMem ℤ (w⁻¹.1.indexEquiv α))
    have hx₀_α : (H : ℚ) * x₀ (P.rootSpanMem ℤ α) = (b.height α : ℚ) := by
      have hα_sum : P.rootSpanMem ℤ α = ∑ j : b.support, rootCoeff b α j • P.rootSpanMem ℤ j.1 :=
        Subtype.ext (by simp only [Submodule.coe_sum, SetLike.val_smul]; exact root_eq_sum_rootCoeff b α)
      rw [hα_sum, map_sum, Finset.mul_sum]
      simp only [map_zsmul, zsmul_eq_mul, hx₀_simple]
      have hH_ne : (H : ℚ) ≠ 0 := ne_of_gt hH_pos
      have hcongr : ∑ j : b.support, (H : ℚ) * ((rootCoeff b α j : ℚ) * (1 / (H : ℚ))) =
          ∑ j : b.support, (rootCoeff b α j : ℚ) := by
        refine Finset.sum_congr rfl fun j _ => by field_simp [hH_ne]
      rw [hcongr, height_eq_sum_rootCoeff b α, Int.cast_sum]
    refine ⟨(H : ℤ) * zf + (D : ℤ) * P.toLinearMap (P.root α) t.1 - (q : ℤ) * b.height α, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.add_apply, weylActDualQ_apply_root]
    change (D : ℚ) * (f (P.rootSpanMem ℤ (w⁻¹.1.indexEquiv α)) +
      (P.toLinearMap (P.root α) t.1 : ℚ) - x₀ (P.rootSpanMem ℤ α)) = _
    have hD_cast : (D : ℚ) = (q : ℚ) * (H : ℚ) := by simp [D]
    push_cast
    calc (D : ℚ) * (f (P.rootSpanMem ℤ (w⁻¹.1.indexEquiv α)) +
          (P.toLinearMap (P.root α) t.1 : ℚ) - x₀ (P.rootSpanMem ℤ α))
        = (H : ℚ) * ((q : ℚ) * f (P.rootSpanMem ℤ (w⁻¹.1.indexEquiv α))) +
          (D : ℚ) * (P.toLinearMap (P.root α) t.1 : ℚ) -
          (q : ℚ) * ((H : ℚ) * x₀ (P.rootSpanMem ℤ α)) := by rw [hD_cast]; ring
      _ = (H : ℚ) * (zf : ℚ) + (D : ℚ) * (P.toLinearMap (P.root α) t.1 : ℚ) -
          (q : ℚ) * (b.height α : ℚ) := by rw [hzf, hx₀_α]
  have hnorm_nat : ∀ (w : P.weylGroup) (t : P.corootSpan ℤ),
      ∃ N : ℕ, (D : ℚ) ^ 2 * dualFormQ (weylActDualQ w f + evalCorootQ t - x₀)
        (weylActDualQ w f + evalCorootQ t - x₀) = (N : ℚ) := by
    intro w t
    choose zs hzs using fun α : ι => hD_int w t α
    refine ⟨∑ α : ι, (zs α).natAbs ^ 2, ?_⟩
    simp only [dualFormQ, Finset.mul_sum, Nat.cast_sum, Nat.cast_pow]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hsq : ((zs α).natAbs : ℚ) ^ 2 = (zs α : ℚ) ^ 2 := by
      have hsqZ : ((zs α).natAbs : ℤ) ^ 2 = zs α ^ 2 := Int.natAbs_sq (zs α)
      calc ((zs α).natAbs : ℚ) ^ 2
          = ((((zs α).natAbs : ℤ) ^ 2 : ℤ) : ℚ) := by rw [Int.cast_pow, Int.cast_natCast]
        _ = ((zs α ^ 2 : ℤ) : ℚ) := by rw [hsqZ]
        _ = (zs α : ℚ) ^ 2 := by rw [Int.cast_pow]
    rw [hsq, ← hzs α]; ring
  -- Minimise `N : ℕ` via `Nat.find`.
  let Pred : ℕ → Prop := fun N =>
    ∃ (w : P.weylGroup) (t : P.corootSpan ℤ),
      (D : ℚ) ^ 2 * dualFormQ (weylActDualQ w f + evalCorootQ t - x₀)
        (weylActDualQ w f + evalCorootQ t - x₀) = (N : ℚ)
  have hex_Pred : ∃ N, Pred N := by
    obtain ⟨N, hN⟩ := hnorm_nat 1 0
    exact ⟨N, 1, 0, hN⟩
  let Nmin := Nat.find hex_Pred
  obtain ⟨w, t, hwt_min⟩ := Nat.find_spec hex_Pred
  let g := weylActDualQ w f + evalCorootQ t
  have hmin : ∀ (w' : P.weylGroup) (t' : P.corootSpan ℤ),
      dualFormQ (g - x₀) (g - x₀) ≤
        dualFormQ (weylActDualQ w' f + evalCorootQ t' - x₀)
          (weylActDualQ w' f + evalCorootQ t' - x₀) := by
    intro w' t'
    obtain ⟨N', hN'⟩ := hnorm_nat w' t'
    have hleN : Nmin ≤ N' := Nat.find_min' hex_Pred ⟨w', t', hN'⟩
    have hleQ : (Nmin : ℚ) ≤ (N' : ℚ) := Nat.cast_le.mpr hleN
    rw [← hwt_min, ← hN'] at hleQ
    exact le_of_mul_le_mul_left hleQ (pow_pos hD_pos 2)
  refine ⟨w, t, fun j => ?_, ?_⟩
  · -- Simple wall `0 ≤ g(α_j)`: compare `g` with `s_j • g`.
    let w' := weylRefl P j.1 * w
    let t' : P.corootSpan ℤ := ⟨(weylRefl P j.1)⁻¹.1.coweightMap t.1, by
      have := corootSpan_comap_weyl (weylRefl P j.1)⁻¹
      exact (SetLike.ext_iff.mp this t.1).mpr t.2⟩
    have hg' : weylActDualQ w' f + evalCorootQ t' = weylActDualQ (weylRefl P j.1) g := by
      simp only [w', t', g, weylActDualQ_mul]
      ext x
      simp only [LinearMap.add_apply, weylActDualQ, evalCorootQ, LinearMap.coe_mk, AddHom.coe_mk]
      have htr := RootPairing.Hom.weight_coweight_transpose_apply P P t.1 (weylRefl P j.1)⁻¹.1.toHom
      have htx : P.toLinearMap ((weylRefl P j.1)⁻¹.1.weightMap x.1) t.1 =
          P.toLinearMap x.1 ((weylRefl P j.1)⁻¹.1.coweightMap t.1) :=
        congrArg (fun φ => φ x.1) htr
      rw [htx]
    have hle := hmin w' t'
    rw [hg'] at hle
    let u := evalCorootQ (P.flip.rootSpanMem ℤ j.1)
    have hdiff : dualFormQ (weylActDualQ (weylRefl P j.1) g - x₀)
          (weylActDualQ (weylRefl P j.1) g - x₀) -
        dualFormQ (g - x₀) (g - x₀) =
        g (P.rootSpanMem ℤ j.1) * x₀ (P.rootSpanMem ℤ j.1) * dualFormQ u u := by
      have hself : dualFormQ (weylActDualQ (weylRefl P j.1) g) (weylActDualQ (weylRefl P j.1) g) =
          dualFormQ g g := dualFormQ_weyl (weylRefl P j.1) g g
      have hexp1 : ∀ a b : RootDualQ P,
          dualFormQ (a - b) (a - b) = dualFormQ a a - 2 * dualFormQ a b + dualFormQ b b := fun a b => by
        rw [sub_eq_add_neg, dualFormQ_add_left, dualFormQ_add_right, dualFormQ_add_right,
          dualFormQ_neg_right, dualFormQ_symm (-b) a, dualFormQ_neg_right,
          dualFormQ_neg_right, dualFormQ_symm (-b) b, dualFormQ_neg_right]
        ring
      rw [hexp1, hexp1, hself, weylActDualQ_refl j.1 g, dualFormQ_sub_left, dualFormQ_smul_left]
      have h2 : 2 * dualFormQ x₀ u = x₀ (P.rootSpanMem ℤ j.1) * dualFormQ u u :=
        two_mul_dualFormQ_evalCorootQ x₀ j.1
      change dualFormQ g g - 2 * (dualFormQ g x₀ - g (P.rootSpanMem ℤ j.1) * dualFormQ u x₀) +
        dualFormQ x₀ x₀ - (dualFormQ g g - 2 * dualFormQ g x₀ + dualFormQ x₀ x₀) = _
      rw [dualFormQ_symm u x₀]
      calc dualFormQ g g - 2 * (dualFormQ g x₀ - g (P.rootSpanMem ℤ j.1) * dualFormQ x₀ u) +
            dualFormQ x₀ x₀ - (dualFormQ g g - 2 * dualFormQ g x₀ + dualFormQ x₀ x₀)
          = g (P.rootSpanMem ℤ j.1) * (2 * dualFormQ x₀ u) := by ring
        _ = g (P.rootSpanMem ℤ j.1) * (x₀ (P.rootSpanMem ℤ j.1) * dualFormQ u u) := by rw [h2]
        _ = _ := by ring
    have hnn : 0 ≤ g (P.rootSpanMem ℤ j.1) * x₀ (P.rootSpanMem ℤ j.1) * dualFormQ u u := by linarith
    have hx₀_pos : 0 < x₀ (P.rootSpanMem ℤ j.1) := by rw [hx₀_simple j]; exact one_div_pos.mpr hH_pos
    have hu_pos : 0 < dualFormQ u u := dualFormQ_evalCorootQ_pos j.1
    have hmul_pos : 0 < x₀ (P.rootSpanMem ℤ j.1) * dualFormQ u u := mul_pos hx₀_pos hu_pos
    change 0 ≤ g (P.rootSpanMem ℤ j.1)
    nlinarith
  · -- Affine wall `g(θ) ≤ 1`: compare `g` with `s_θ • g + evalCorootQ θ^∨`.
    let w' := weylRefl P θ * w
    let t' : P.corootSpan ℤ :=
      ⟨(weylRefl P θ)⁻¹.1.coweightMap t.1, by
        have := corootSpan_comap_weyl (weylRefl P θ)⁻¹
        exact (SetLike.ext_iff.mp this t.1).mpr t.2⟩ + ⟨P.coroot θ, Submodule.subset_span ⟨θ, rfl⟩⟩
    let u := evalCorootQ (P.flip.rootSpanMem ℤ θ)
    have hg' : weylActDualQ w' f + evalCorootQ t' = g + (1 - g (P.rootSpanMem ℤ θ)) • u := by
      have hstep : weylActDualQ w' f + evalCorootQ t' = weylActDualQ (weylRefl P θ) g + u := by
        simp only [w', t', g, u, weylActDualQ_mul]
        ext x
        simp only [LinearMap.add_apply, weylActDualQ, evalCorootQ, LinearMap.coe_mk, AddHom.coe_mk,
          Submodule.coe_add, map_add, Int.cast_add]
        have htr := RootPairing.Hom.weight_coweight_transpose_apply P P t.1 (weylRefl P θ)⁻¹.1.toHom
        have htx : P.toLinearMap ((weylRefl P θ)⁻¹.1.weightMap x.1) t.1 =
            P.toLinearMap x.1 ((weylRefl P θ)⁻¹.1.coweightMap t.1) :=
          congrArg (fun φ => φ x.1) htr
        rw [htx]
        change _ + (_ + (P.toLinearMap x.1 (P.coroot θ) : ℚ)) = _ + _ + (P.toLinearMap x.1 (P.coroot θ) : ℚ)
        ring
      rw [hstep, weylActDualQ_refl θ g]
      ext x
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, u]
      ring
    have hle := hmin w' t'
    rw [hg'] at hle
    let y := g - x₀
    let c := 1 - g (P.rootSpanMem ℤ θ)
    have hdiff : dualFormQ (g + c • u - x₀) (g + c • u - x₀) - dualFormQ y y =
        c * (1 - x₀ (P.rootSpanMem ℤ θ)) * dualFormQ u u := by
      have hre : g + c • u - x₀ = y + c • u := by dsimp [y]; abel
      rw [hre]
      simp only [dualFormQ_add_left, dualFormQ_add_right, dualFormQ_smul_left, dualFormQ_smul_right,
        dualFormQ_symm u y]
      have h2 : 2 * dualFormQ y u = y (P.rootSpanMem ℤ θ) * dualFormQ u u :=
        two_mul_dualFormQ_evalCorootQ y θ
      have hyθ : y (P.rootSpanMem ℤ θ) = g (P.rootSpanMem ℤ θ) - x₀ (P.rootSpanMem ℤ θ) := rfl
      rw [hyθ] at h2
      calc dualFormQ y y + c * dualFormQ y u + c * (dualFormQ y u + c * dualFormQ u u) - dualFormQ y y
          = c * (2 * dualFormQ y u + c * dualFormQ u u) := by ring
        _ = c * ((g (P.rootSpanMem ℤ θ) - x₀ (P.rootSpanMem ℤ θ)) * dualFormQ u u +
              (1 - g (P.rootSpanMem ℤ θ)) * dualFormQ u u) := by rw [h2]
        _ = _ := by ring
    have hnn : 0 ≤ c * (1 - x₀ (P.rootSpanMem ℤ θ)) * dualFormQ u u := by linarith
    have hu_pos : 0 < dualFormQ u u := dualFormQ_evalCorootQ_pos θ
    have h1x_pos : 0 < 1 - x₀ (P.rootSpanMem ℤ θ) := by linarith
    have hmul_pos : 0 < (1 - x₀ (P.rootSpanMem ℤ θ)) * dualFormQ u u := mul_pos h1x_pos hu_pos
    have hc_nn : 0 ≤ c := by nlinarith
    dsimp only [c] at hc_nn
    change g (P.rootSpanMem ℤ θ) ≤ 1
    linarith

/-- **Borel–de Siebenthal Containment Theorem** for an irreducible finite reduced `RootDatum P`:
Every proper closed subsystem `Ψ ⊊ ι` is `W`-conjugate into EITHER:
- a standard Levi subsystem `{γ | rootCoeff b γ i = 0}` for some `i : b.support`, OR
- a maximal-rank Borel–de Siebenthal subsystem `{γ | c_i ∣ rootCoeff b γ i}` for some
  `i : b.support` with `2 ≤ c_i := rootCoeff b (highestRootOfComp b C₀) i`. -/
theorem borel_de_siebenthal_containment (b : P.Base) [Subsingleton (Component b)] (C₀ : Component b)
    {Ψ : Set ι} (hΨ : IsClosedSubsystem P Ψ) (hproper : Ψ ≠ Set.univ) :
    ∃ (w : P.weylGroup) (i : b.support),
      (∀ γ ∈ weylImage w Ψ, rootCoeff b γ i = 0) ∨
      (2 ≤ rootCoeff b (highestRootOfComp b C₀) i ∧
        ∀ γ ∈ weylImage w Ψ, rootCoeff b (highestRootOfComp b C₀) i ∣ rootCoeff b γ i) := by
  classical
  let θ := highestRootOfComp b C₀
  let N : Submodule ℤ (P.rootSpan ℤ) := (subsystemRootSpan P Ψ).comap (P.rootSpan ℤ).subtype
  have hN_lt : N < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hproper
    apply eq_univ_of_closed_of_rootSpan_eq hΨ
    refine le_antisymm (subsystemRootSpan_le_rootSpan P Ψ) fun x hx => ?_
    have : (⟨x, hx⟩ : P.rootSpan ℤ) ∈ N := by rw [htop]; trivial
    exact this
  let Q := P.rootSpan ℤ ⧸ N
  have hQ_nontriv : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr (ne_of_lt hN_lt)
  -- Dichotomy: either `Q` has a non-torsion element (rank drop → nonzero `f ⊥ Ψ`),
  -- or `Q` is finite nontrivial (prime quotient `ℤΦ →+ ZMod q` vanishing on `Ψ`).
  by_cases htor : ∀ x : P.rootSpan ℤ, ∃ n : ℕ, 0 < n ∧ n • x ∈ N
  · -- Case 2: `Q` is finite nontrivial.
    choose ns hns_pos hns_mem using fun j : b.support => htor (b.toWeightBasisInt j)
    let D : ℕ := ∏ j : b.support, ns j
    have hD_pos : 0 < D := Finset.prod_pos fun j _ => hns_pos j
    have hD_ann : ∀ x : P.rootSpan ℤ, D • x ∈ N := by
      intro x
      rw [← b.toWeightBasisInt.sum_repr x, Finset.smul_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [smul_comm]
      have hdvd : ns j ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      obtain ⟨m, hm⟩ := hdvd
      rw [hm, mul_nsmul, ← natCast_zsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ (m : ℤ) (hns_mem j))
    -- So `Q` is a quotient of `(b.support → ZMod D)`, hence finite.
    have hQ_fin : Finite Q := by
      have : NeZero D := ⟨ne_of_gt hD_pos⟩
      let π : (b.support → ZMod D) → Q := fun v =>
        Submodule.Quotient.mk (∑ j : b.support, ((v j).val : ℤ) • b.toWeightBasisInt j)
      refine Finite.of_surjective π fun q => ?_
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
      refine ⟨fun j => (b.toWeightBasisInt.repr x j : ZMod D), ?_⟩
      dsimp only [π]
      apply (Submodule.Quotient.eq N).mpr
      have hsub : (∑ j : b.support, (((b.toWeightBasisInt.repr x j : ZMod D).val : ℤ) •
            b.toWeightBasisInt j)) - x =
          ∑ j : b.support, ((((b.toWeightBasisInt.repr x j : ZMod D).val : ℤ) -
            b.toWeightBasisInt.repr x j) • b.toWeightBasisInt j) := by
        calc (∑ j : b.support, (((b.toWeightBasisInt.repr x j : ZMod D).val : ℤ) •
              b.toWeightBasisInt j)) - x
            = (∑ j : b.support, (((b.toWeightBasisInt.repr x j : ZMod D).val : ℤ) •
                b.toWeightBasisInt j)) -
              ∑ j : b.support, b.toWeightBasisInt.repr x j • b.toWeightBasisInt j := by
                rw [b.toWeightBasisInt.sum_repr x]
          _ = _ := by rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by rw [sub_smul]
      rw [hsub]
      refine Submodule.sum_mem _ fun j _ => ?_
      have hdvd : (D : ℤ) ∣ (((b.toWeightBasisInt.repr x j : ZMod D).val : ℤ) -
          b.toWeightBasisInt.repr x j) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp
      obtain ⟨m, hm⟩ := hdvd
      rw [hm, mul_comm, mul_smul, natCast_zsmul]
      exact Submodule.smul_mem _ m (hD_ann _)
    -- Pick a prime `p` dividing `Nat.card Q` (since `Nontrivial Q`, `1 < Nat.card Q`).
    have hcard_gt1 : 1 < Nat.card Q := Finite.one_lt_card
    let p := (Nat.card Q).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ Nat.card Q := Nat.minFac_dvd _
    -- `Q ⧸ p•Q` is nontrivial (otherwise `x ↦ p • x` on finite `Q` is bijective, contradicting Cauchy).
    let pQ : Submodule ℤ Q := LinearMap.range (LinearMap.lsmul ℤ Q (p : ℤ))
    have hpQ_lt : pQ < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      have hsurj : Function.Surjective (fun q : Q => p • q) := by
        intro q
        have hmem : q ∈ pQ := by rw [htop]; trivial
        obtain ⟨q', hq'⟩ := hmem
        exact ⟨q', by simpa [natCast_zsmul] using hq'⟩
      have hinj : Function.Injective (fun q : Q => p • q) := Finite.injective_iff_surjective.mpr hsurj
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨q, hq_ord⟩ := exists_prime_addOrderOf_dvd_card' (G := Q) p hp_dvd
      have hpq : p • q = 0 := by rw [← hq_ord]; exact addOrderOf_nsmul_eq_zero q
      have hq0 : q = 0 := hinj (by dsimp only; rw [hpq, smul_zero])
      rw [hq0, addOrderOf_zero] at hq_ord
      exact hp.ne_one hq_ord.symm
    let V := Q ⧸ pQ
    have hV_nontriv : Nontrivial V := Submodule.Quotient.nontrivial_iff.mpr (ne_of_lt hpQ_lt)
    -- Give `V` a `ZMod p`-module structure (since `p • v = 0` for all `v : V`).
    have hpV : ∀ v : V, p • v = 0 := fun v => by
      obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective pQ v
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ← natCast_zsmul]
      exact ⟨q, rfl⟩
    have hmodV : ∀ (v : V) (a b : ℕ), a % p = b % p → a • v = b • v := fun v a b hab => by
      have ha : a • v = (a % p) • v := by
        conv_lhs => rw [← Nat.div_add_mod a p]
        rw [add_nsmul, mul_comm p, mul_nsmul, hpV, zero_add]
      have hb : b • v = (b % p) • v := by
        conv_lhs => rw [← Nat.div_add_mod b p]
        rw [add_nsmul, mul_comm p, mul_nsmul, hpV, zero_add]
      rw [ha, hb, hab]
    have : Fact p.Prime := ⟨hp⟩
    let : Module (ZMod p) V :=
      { smul := fun r v => r.val • v
        one_smul := fun v => by change (1 : ZMod p).val • v = v; simp [ZMod.val_one]
        mul_smul := fun r s v => by
          change (r * s).val • v = r.val • (s.val • v)
          rw [← mul_nsmul, mul_comm s.val r.val]
          exact hmodV v (r * s).val (r.val * s.val) (by rw [ZMod.val_mul, Nat.mod_mod])
        smul_zero := fun r => smul_zero r.val
        smul_add := fun r v₁ v₂ => smul_add r.val v₁ v₂
        add_smul := fun r s v => by
          change (r + s).val • v = r.val • v + s.val • v
          rw [← add_nsmul]
          exact hmodV v (r + s).val (r.val + s.val) (by rw [ZMod.val_add, Nat.mod_mod])
        zero_smul := fun v => by change (0 : ZMod p).val • v = 0; simp }
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    obtain ⟨φV, hφV⟩ := Module.Projective.exists_dual_ne_zero (ZMod p) hv₀
    -- Compose `P.rootSpan ℤ → Q → V → ZMod p`.
    let ψ : P.rootSpan ℤ →+ ZMod p :=
      φV.toAddMonoidHom.comp
        ((Submodule.mkQ pQ).toAddMonoidHom.comp (Submodule.mkQ N).toAddMonoidHom)
    have hψ_zero : ∀ x ∈ N, ψ x = 0 := fun x hx => by
      simp [ψ, (Submodule.Quotient.mk_eq_zero N).mpr hx]
    have hψ_ne : ∃ j : b.support, ψ (b.toWeightBasisInt j) ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ∀ x : P.rootSpan ℤ, ψ x = 0 := fun x => by
        rw [← b.toWeightBasisInt.sum_repr x, map_sum]
        exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul, hall j, smul_zero]
      obtain ⟨q₀, hq₀⟩ := Submodule.Quotient.mk_surjective pQ v₀
      obtain ⟨x₀, hx₀⟩ := Submodule.Quotient.mk_surjective N q₀
      apply hφV
      rw [← hq₀, ← hx₀]
      exact h0 x₀
    -- Build `f : RootDualQ P` by `f(α_j) = (ψ(α_j).val : ℚ) / p`.
    let f : RootDualQ P :=
      b.toWeightBasisInt.constr ℤ fun j : b.support => ((ψ (b.toWeightBasisInt j)).val : ℚ) / (p : ℚ)
    have hf_mod : ∀ x : P.rootSpan ℤ,
        ((∑ j : b.support, b.toWeightBasisInt.repr x j * (ψ (b.toWeightBasisInt j)).val : ℤ) : ZMod p) =
          ψ x := fun x => by
      conv_rhs => rw [← b.toWeightBasisInt.sum_repr x, map_sum]
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, map_zsmul,
        zsmul_eq_mul]
    have hf_val : ∀ x : P.rootSpan ℤ,
        f x = ((∑ j : b.support, b.toWeightBasisInt.repr x j * (ψ (b.toWeightBasisInt j)).val : ℤ) : ℚ) /
          (p : ℚ) := fun x => by
      conv_lhs => rw [← b.toWeightBasisInt.sum_repr x, map_sum]
      simp only [map_zsmul, zsmul_eq_mul, f, Module.Basis.constr_basis, Int.cast_sum, Int.cast_mul,
        Int.cast_natCast, Finset.sum_div, mul_div_assoc]
    have hf_int_iff : ∀ x : P.rootSpan ℤ, (∃ z : ℤ, f x = (z : ℚ)) ↔ ψ x = 0 := fun x => by
      rw [hf_val x, ← hf_mod x, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      constructor
      · rintro ⟨z, hz⟩
        refine ⟨z, ?_⟩
        apply Int.cast_injective (α := ℚ)
        push_cast
        have := (div_eq_iff hp_ne).mp hz
        push_cast at this
        linarith
      · rintro ⟨z, hz⟩
        refine ⟨z, ?_⟩
        rw [hz, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hp_ne]
    -- Move `f` into the closed fundamental alcove.
    obtain ⟨w, t, hg_nn, hg_θ⟩ := exists_mem_closedAlcove b C₀ f
    let g := weylActDualQ w f + evalCorootQ t
    have hg_int_Ψ : ∀ γ ∈ weylImage w Ψ, ∃ z : ℤ, g (P.rootSpanMem ℤ γ) = (z : ℚ) := by
      rintro _ ⟨β, hβ, rfl⟩
      have hβ_int : ∃ z : ℤ, f (P.rootSpanMem ℤ β) = (z : ℚ) :=
        (hf_int_iff _).mpr (hψ_zero _ (Submodule.subset_span ⟨β, hβ, rfl⟩))
      obtain ⟨z, hz⟩ := hβ_int
      refine ⟨z + P.toLinearMap (P.root (w.1.indexEquiv β)) t.1, ?_⟩
      simp only [g, LinearMap.add_apply, weylActDualQ_apply_root]
      have h1 : w⁻¹.1.indexEquiv (w.1.indexEquiv β) = β :=
        congrArg (fun u : P.weylGroup => u.1.indexEquiv β) (inv_mul_cancel w)
      rw [h1, hz]; push_cast; rfl
    have hg_not_all_int : ¬ ∀ j : b.support, ∃ z : ℤ, g (P.rootSpanMem ℤ j.1) = (z : ℚ) := by
      intro hall
      have hwf_all_int : ∀ x : P.rootSpan ℤ, ∃ z : ℤ, weylActDualQ w f x = (z : ℚ) := by
        intro x
        rw [← b.toWeightBasisInt.sum_repr x, map_sum]
        choose zj hzj using fun j : b.support => hall j
        refine ⟨∑ j : b.support, b.toWeightBasisInt.repr x j *
          (zj j - P.toLinearMap (P.root j.1) t.1), ?_⟩
        rw [Int.cast_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : b.toWeightBasisInt j = P.rootSpanMem ℤ j.1 :=
          Subtype.ext (RootPairing.Base.coe_toWeightBasisInt_apply b j)
        rw [hj, map_zsmul, zsmul_eq_mul]
        have hgj := hzj j
        simp only [g, LinearMap.add_apply, evalCorootQ, LinearMap.coe_mk, AddHom.coe_mk] at hgj
        have hsub : weylActDualQ w f (P.rootSpanMem ℤ j.1) =
            (zj j : ℚ) - (P.toLinearMap (P.root j.1) t.1 : ℚ) := by linarith
        rw [hsub]; push_cast; ring
      obtain ⟨j₀, hj₀⟩ := hψ_ne
      apply hj₀
      rw [← hf_int_iff]
      have hx_mem : w.1.weightMap (b.toWeightBasisInt j₀).1 ∈ P.rootSpan ℤ :=
        (SetLike.ext_iff.mp (rootSpan_map_weyl w) _).mp (Submodule.mem_map_of_mem (b.toWeightBasisInt j₀).2)
      obtain ⟨z, hz⟩ := hwf_all_int ⟨w.1.weightMap (b.toWeightBasisInt j₀).1, hx_mem⟩
      refine ⟨z, ?_⟩
      rw [← hz]
      change f (b.toWeightBasisInt j₀) = f ⟨w⁻¹.1.weightMap (w.1.weightMap (b.toWeightBasisInt j₀).1), _⟩
      congr 1; apply Subtype.ext
      have h1 : (w⁻¹ * w : P.weylGroup) = 1 := inv_mul_cancel w
      exact (congrArg (fun u : P.weylGroup => u.1.weightMap (b.toWeightBasisInt j₀).1) h1).symm
    -- Now analyze the support `S = {j : b.support | 0 < g(α_j)}`.
    let S : Finset b.support := Finset.univ.filter fun j => 0 < g (P.rootSpanMem ℤ j.1)
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hg_not_all_int
      intro j
      refine ⟨0, ?_⟩
      have hnot : j ∉ S := by rw [hempty]; exact Finset.notMem_empty _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact_mod_cast le_antisymm hnot (hg_nn j)
    -- Every positive root `γ` has `0 ≤ g(γ) ≤ g(θ)`.
    have hg_expand : ∀ α : ι, g (P.rootSpanMem ℤ α) =
        ∑ j : b.support, (rootCoeff b α j : ℚ) * g (P.rootSpanMem ℤ j.1) := fun α => by
      have hα : P.rootSpanMem ℤ α = ∑ j : b.support, rootCoeff b α j • P.rootSpanMem ℤ j.1 :=
        Subtype.ext (by simp only [Submodule.coe_sum, SetLike.val_smul]; exact root_eq_sum_rootCoeff b α)
      rw [hα, map_sum]
      simp only [map_zsmul, zsmul_eq_mul]
    have hg_le_θ : ∀ α : ι, g (P.rootSpanMem ℤ α) ≤ g (P.rootSpanMem ℤ θ) := fun α => by
      rw [hg_expand α, hg_expand θ]
      refine Finset.sum_le_sum fun j _ => ?_
      have hαC : α ∈ compRoots b C₀ := Subsingleton.elim _ _
      exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (rootCoeff_le_highestRootOfComp b hαC j)) (hg_nn j)
    have hg_nn_pos : ∀ α : ι, b.IsPos α → 0 ≤ g (P.rootSpanMem ℤ α) := fun α hα => by
      rw [hg_expand α]
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (by exact_mod_cast rootCoeff_nonneg_of_isPos b hα j) (hg_nn j)
    by_cases hlt1 : g (P.rootSpanMem ℤ θ) < 1
    · -- Subcase (a): `g(θ) < 1` → every `γ ∈ w(Ψ)` has `g(γ) = 0`, so `rootCoeff b γ i = 0` for any `i ∈ S`.
      obtain ⟨i, hiS⟩ := hSne
      have hi_pos : 0 < g (P.rootSpanMem ℤ i.1) := (Finset.mem_filter.mp hiS).2
      refine ⟨w, i, Or.inl fun γ hγ => ?_⟩
      have hpos_case : ∀ u ∈ weylImage w Ψ, b.IsPos u → rootCoeff b u i = 0 := fun u hu hu_pos => by
        obtain ⟨z, hz⟩ := hg_int_Ψ u hu
        have h0 : (0 : ℚ) ≤ (z : ℚ) := hz ▸ hg_nn_pos u hu_pos
        have h1 : (z : ℚ) < 1 := lt_of_le_of_lt (hz ▸ hg_le_θ u) hlt1
        have hz0 : z = 0 := by
          have h0' : (0 : ℤ) ≤ z := by exact_mod_cast h0
          have h1' : z < 1 := Int.cast_lt.mp (by exact_mod_cast h1)
          omega
        rw [hz0, Int.cast_zero, hg_expand u] at hz
        have hterm0 : (rootCoeff b u i : ℚ) * g (P.rootSpanMem ℤ i.1) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
            mul_nonneg (by exact_mod_cast rootCoeff_nonneg_of_isPos b hu_pos j) (hg_nn j)).mp
            hz i (Finset.mem_univ i)
        exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_right (ne_of_gt hi_pos))
      let := P.indexNeg
      rcases RootPairing.Base.IsPos.or_neg b γ with hpos | hneg
      · exact hpos_case γ hγ hpos
      · have h0 := hpos_case (P.reflectionPerm γ γ) ((hΨ.weylImage w).neg_mem hγ (by
          rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])) hneg
        rw [rootCoeff_neg] at h0; omega
    · -- `g(θ) = 1`.
      have hgθ_eq1 : g (P.rootSpanMem ℤ θ) = 1 := le_antisymm hg_θ (not_lt.mp hlt1)
      by_cases hcardS : 1 < S.card
      · -- Subcase (b): `|S| ≥ 2` → construct nonzero `h : RootDualQ P` orthogonal to `weylImage w Ψ`.
        obtain ⟨i₁, hi₁, i₂, hi₂, hne12⟩ := Finset.one_lt_card.mp hcardS
        have hi₁_pos : 0 < g (P.rootSpanMem ℤ i₁.1) := (Finset.mem_filter.mp hi₁).2
        have hi₂_pos : 0 < g (P.rootSpanMem ℤ i₂.1) := (Finset.mem_filter.mp hi₂).2
        let h : RootDualQ P := b.toWeightBasisInt.constr ℤ fun j : b.support =>
          if j = i₁ then (rootCoeff b θ i₂ : ℚ)
          else if j = i₂ then -(rootCoeff b θ i₁ : ℚ)
          else 0
        have hh_ne : h ≠ 0 := by
          intro h0
          have h1 := congrArg (fun φ : RootDualQ P => φ (b.toWeightBasisInt i₁)) h0
          simp only [h, Module.Basis.constr_basis, ↓reduceIte, LinearMap.zero_apply] at h1
          have hpos2 : 0 < rootCoeff b θ i₂ :=
            rootCoeff_pos_of_dominant b (highestRootOfComp_mem b C₀) (isPos_highestRootOfComp b C₀)
              (pairing_highestRootOfComp_nonneg b C₀) ⟨i₂, Subsingleton.elim _ _⟩
          have h0' : rootCoeff b θ i₂ = 0 := Int.cast_eq_zero.mp h1
          omega
        have hh_zero : ∀ γ ∈ weylImage w Ψ, h (P.rootSpanMem ℤ γ) = 0 := by
          have hpos_case : ∀ u ∈ weylImage w Ψ, b.IsPos u → h (P.rootSpanMem ℤ u) = 0 := by
            intro u hu hu_pos
            have hu_exp : h (P.rootSpanMem ℤ u) =
                (rootCoeff b u i₁ : ℚ) * (rootCoeff b θ i₂ : ℚ) -
                (rootCoeff b u i₂ : ℚ) * (rootCoeff b θ i₁ : ℚ) := by
              have hsum : P.rootSpanMem ℤ u = ∑ j : b.support, rootCoeff b u j • b.toWeightBasisInt j :=
                Subtype.ext (by
                  simp only [Submodule.coe_sum, SetLike.val_smul, RootPairing.Base.coe_toWeightBasisInt_apply]
                  exact root_eq_sum_rootCoeff b u)
              rw [hsum, map_sum]
              simp only [map_zsmul, zsmul_eq_mul, h, Module.Basis.constr_basis]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
              have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ _⟩
              rw [← Finset.add_sum_erase _ _ hi₂_mem]
              have hrest : ∑ j ∈ (Finset.univ.erase i₁).erase i₂,
                  (rootCoeff b u j : ℚ) *
                    (if j = i₁ then (rootCoeff b θ i₂ : ℚ) else if j = i₂ then -(rootCoeff b θ i₁ : ℚ) else 0) = 0 :=
                Finset.sum_eq_zero fun j hj => by
                  have hj2 : j ≠ i₂ := (Finset.mem_erase.mp hj).1
                  have hj1 : j ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                  simp [hj1, hj2]
              rw [hrest, add_zero]
              simp [hne12.symm]; ring
            rw [hu_exp]
            obtain ⟨z, hz⟩ := hg_int_Ψ u hu
            have h0 : (0 : ℤ) ≤ z := by exact_mod_cast (hz ▸ hg_nn_pos u hu_pos)
            have h1 : z ≤ 1 := Int.cast_le.mp (by exact_mod_cast (hz ▸ hgθ_eq1 ▸ hg_le_θ u))
            have hcases : z = 0 ∨ z = 1 := by omega
            rcases hcases with rfl | rfl
            · rw [Int.cast_zero, hg_expand u] at hz
              have hterm : ∀ j : b.support,
                  (rootCoeff b u j : ℚ) * g (P.rootSpanMem ℤ j.1) = 0 := fun j =>
                (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
                  mul_nonneg (by exact_mod_cast rootCoeff_nonneg_of_isPos b hu_pos l) (hg_nn l)).mp
                  hz j (Finset.mem_univ j)
              have hc1 : (rootCoeff b u i₁ : ℚ) = 0 :=
                (mul_eq_zero.mp (hterm i₁)).resolve_right (ne_of_gt hi₁_pos)
              have hc2 : (rootCoeff b u i₂ : ℚ) = 0 :=
                (mul_eq_zero.mp (hterm i₂)).resolve_right (ne_of_gt hi₂_pos)
              rw [hc1, hc2]; ring
            · have hdiff : ∑ j : b.support,
                  ((rootCoeff b θ j - rootCoeff b u j : ℤ) : ℚ) * g (P.rootSpanMem ℤ j.1) = 0 := by
                have hsub : g (P.rootSpanMem ℤ θ) - g (P.rootSpanMem ℤ u) = 0 := by
                  rw [hgθ_eq1, hz, Int.cast_one, sub_self]
                rw [hg_expand θ, hg_expand u, ← Finset.sum_sub_distrib] at hsub
                simpa only [← sub_mul, Int.cast_sub] using hsub
              have hnn_d : ∀ j : b.support,
                  0 ≤ ((rootCoeff b θ j - rootCoeff b u j : ℤ) : ℚ) * g (P.rootSpanMem ℤ j.1) := fun j => by
                have hle : rootCoeff b u j ≤ rootCoeff b θ j :=
                  rootCoeff_le_highestRootOfComp b (Subsingleton.elim _ _ : u ∈ compRoots b C₀) j
                exact mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ rootCoeff b θ j - rootCoeff b u j)) (hg_nn j)
              have hd1 : ((rootCoeff b θ i₁ - rootCoeff b u i₁ : ℤ) : ℚ) = 0 :=
                (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun l _ => hnn_d l).mp
                  hdiff i₁ (Finset.mem_univ _))).resolve_right (ne_of_gt hi₁_pos)
              have hd2 : ((rootCoeff b θ i₂ - rootCoeff b u i₂ : ℤ) : ℚ) = 0 :=
                (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun l _ => hnn_d l).mp
                  hdiff i₂ (Finset.mem_univ _))).resolve_right (ne_of_gt hi₂_pos)
              have heq1 : (rootCoeff b u i₁ : ℚ) = (rootCoeff b θ i₁ : ℚ) := by
                push_cast at hd1; linarith
              have heq2 : (rootCoeff b u i₂ : ℚ) = (rootCoeff b θ i₂ : ℚ) := by
                push_cast at hd2; linarith
              rw [heq1, heq2]; ring
          intro γ hγ
          let := P.indexNeg
          rcases RootPairing.Base.IsPos.or_neg b γ with hpos | hneg
          · exact hpos_case γ hγ hpos
          · have h0 := hpos_case (P.reflectionPerm γ γ) ((hΨ.weylImage w).neg_mem hγ (by
              rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])) hneg
            have hneg_mem : P.rootSpanMem ℤ (P.reflectionPerm γ γ) = -P.rootSpanMem ℤ γ :=
              Subtype.ext (by
                change P.root (P.reflectionPerm γ γ) = -P.root γ
                rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])
            rw [hneg_mem, map_neg, neg_eq_zero] at h0
            exact h0
        obtain ⟨w', i, hlevi⟩ := exists_levi_of_ortho_dualQ b (hΨ.weylImage w) h hh_ne hh_zero
        refine ⟨w' * w, i, Or.inl fun γ hγ => ?_⟩
        rw [weylImage_mul] at hγ
        exact hlevi γ hγ
      · -- Subcase (c): `|S| = 1`, `S = {i}`.
        have hcard1 : S.card = 1 := le_antisymm (not_lt.mp hcardS) (Finset.card_pos.mpr hSne)
        obtain ⟨i, hiS⟩ := Finset.card_eq_one.mp hcard1
        have hgj0 : ∀ j : b.support, j ≠ i → g (P.rootSpanMem ℤ j.1) = 0 := fun j hji => by
          have hnot : j ∉ S := by rw [hiS]; simp [hji]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          exact le_antisymm hnot (hg_nn j)
        have hg_only_i : ∀ α : ι,
            g (P.rootSpanMem ℤ α) = (rootCoeff b α i : ℚ) * g (P.rootSpanMem ℤ i.1) := fun α => by
          rw [hg_expand α, Finset.sum_eq_single i]
          · intro j _ hji; rw [hgj0 j hji, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hci_pos : 0 < rootCoeff b θ i :=
          rootCoeff_pos_of_dominant b (highestRootOfComp_mem b C₀) (isPos_highestRootOfComp b C₀)
            (pairing_highestRootOfComp_nonneg b C₀) ⟨i, Subsingleton.elim _ _⟩
        have hgi_eq : g (P.rootSpanMem ℤ i.1) = 1 / (rootCoeff b θ i : ℚ) := by
          have h1 := hg_only_i θ
          rw [hgθ_eq1] at h1
          have hne : (rootCoeff b θ i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hci_pos)
          field_simp [hne]; linarith
        have hci_ge2 : 2 ≤ rootCoeff b θ i := by
          by_contra hlt
          have hci1 : rootCoeff b θ i = 1 := by omega
          apply hg_not_all_int
          intro j
          by_cases hji : j = i
          · subst hji; refine ⟨1, ?_⟩; rw [hgi_eq, hci1]; norm_num
          · exact ⟨0, by rw [hgj0 j hji]; norm_num⟩
        refine ⟨w, i, Or.inr ⟨hci_ge2, fun γ hγ => ?_⟩⟩
        obtain ⟨z, hz⟩ := hg_int_Ψ γ hγ
        rw [hg_only_i γ, hgi_eq, mul_one_div] at hz
        have hne : (rootCoeff b θ i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hci_pos)
        have hmul : (rootCoeff b γ i : ℚ) = (z : ℚ) * (rootCoeff b θ i : ℚ) :=
          (div_eq_iff hne).mp hz
        refine ⟨z, ?_⟩
        apply Int.cast_injective (α := ℚ)
        push_cast; linarith
  · -- Case 1: `Q` has a non-torsion element → nonzero `f : RootDualQ P` vanishing on `Ψ`.
    push Not at htor
    obtain ⟨x₀, hx₀⟩ := htor
    -- Map `P.rootSpan ℤ` into `b.support → ℚ` via `b.toWeightBasisInt.repr`.
    let ιQ : P.rootSpan ℤ →ₗ[ℤ] (b.support → ℚ) :=
      { toFun := fun x j => (b.toWeightBasisInt.repr x j : ℚ)
        map_add' := fun x y => by ext j; simp
        map_smul' := fun r x => by ext j; simp }
    let U : Submodule ℚ (b.support → ℚ) := Submodule.span ℚ (ιQ '' (N : Set (P.rootSpan ℤ)))
    have hx₀_not_mem : ιQ x₀ ∉ U := by
      intro hmem
      rw [Submodule.mem_span_image_iff_exists_fun] at hmem
      obtain ⟨s, hs, c, hc⟩ := hmem
      -- Clear denominators of `c : s → ℚ`.
      let D : ℕ := ∏ u : s, (c u).den
      have hD_pos : 0 < D := Finset.prod_pos fun u _ => (c u).pos
      have hmul : ∀ u : s, ∃ z : ℤ, (D : ℚ) * c u = (z : ℚ) := fun u => by
        have hdvd : (c u).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ u)
        generalize c u = r at hdvd ⊢
        refine ⟨r.num * (D / r.den : ℕ), ?_⟩
        have hm : (D / r.den : ℕ) * r.den = D := Nat.div_mul_cancel hdvd
        have hmQ : ((D / r.den : ℕ) : ℚ) * (r.den : ℚ) = (D : ℚ) := by exact_mod_cast hm
        have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
        have hden_mul : (r.den : ℚ) * r = (r.num : ℚ) := by
          conv_lhs => rhs; rw [← Rat.num_div_den r]
          exact mul_div_cancel₀ _ hden_ne
        rw [Int.cast_mul, Int.cast_natCast]
        calc (D : ℚ) * r = ((D / r.den : ℕ) : ℚ) * ((r.den : ℚ) * r) := by rw [← hmQ]; ring
          _ = ((D / r.den : ℕ) : ℚ) * (r.num : ℚ) := by rw [hden_mul]
          _ = (r.num : ℚ) * ((D / r.den : ℕ) : ℚ) := by ring
      choose zs hzs using hmul
      have heq_D : D • x₀ = ∑ u : s, zs u • u.1 := by
        apply b.toWeightBasisInt.repr.injective
        ext j
        apply Int.cast_injective (α := ℚ)
        have hcj := congrFun hc j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ιQ, LinearMap.coe_mk,
          AddHom.coe_mk] at hcj
        simp only [map_nsmul, nsmul_eq_mul, Int.cast_mul,
          Int.cast_natCast, map_sum, map_zsmul, _root_.sum_apply, smul_apply,
          smul_eq_mul, Int.cast_sum]
        rw [← hcj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← mul_assoc, hzs u]
      have hmem_N : D • x₀ ∈ N := by
        rw [heq_D]
        exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (hs u.2)
      exact hx₀ D hD_pos hmem_N
    -- Since `ιQ x₀ ∉ U`, `U < ⊤` in `(b.support → ℚ)`, so there is a nonzero `ℚ`-linear functional
    -- vanishing on `U`.
    let v₀ : (b.support → ℚ) ⧸ U := Submodule.Quotient.mk (ιQ x₀)
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      exact hx₀_not_mem ((Submodule.Quotient.mk_eq_zero U).mp h0)
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ hv₀_ne
    let f : RootDualQ P :=
      (φ.comp (Submodule.mkQ U)).restrictScalars ℤ ∘ₗ ιQ
    have hf_ne : f ≠ 0 := fun h0 => hφ (by
      have := congrArg (fun g : RootDualQ P => g x₀) h0
      exact this)
    have hf_zero : ∀ β ∈ Ψ, f (P.rootSpanMem ℤ β) = 0 := fun β hβ => by
      have hmemN : P.rootSpanMem ℤ β ∈ N := Submodule.subset_span ⟨β, hβ, rfl⟩
      have hmemU : ιQ (P.rootSpanMem ℤ β) ∈ U := Submodule.subset_span ⟨P.rootSpanMem ℤ β, hmemN, rfl⟩
      change φ (Submodule.Quotient.mk (ιQ (P.rootSpanMem ℤ β))) = 0
      rw [(Submodule.Quotient.mk_eq_zero U).mpr hmemU, map_zero]
    obtain ⟨w, i, hlevi⟩ := exists_levi_of_ortho_dualQ b hΨ f hf_ne hf_zero
    exact ⟨w, i, Or.inl hlevi⟩

end BorelDeSiebenthal

end GroupScheme

end AlgebraicGeometry
