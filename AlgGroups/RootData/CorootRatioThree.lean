import AlgGroups.RootData.RootLength
import Mathlib.LinearAlgebra.RootSystem.Finite.G2
import Mathlib.RingTheory.Localization.Module

/-!
# Coroot length ratio `3` forces rank at most `2`

Setting of `RootPairing.exists_nat_form_coroot_eq_mul_of_minimal`: `P` is a finite reduced root
pairing over `ℤ`, its coroots are mapped into a `ℚ`-vector space `V` by `φ`, the roots act on `V`
by `ρ`, and `Q` is a symmetric bilinear form on `V` invariant under the reflections of the coroots.
`V` is irreducible: no proper non-zero subspace is stable under the coreflections
`v ↦ v - ρ_i(v) φ(i^∨)`.

* `RootPairing.exists_span_eq_top_of_form_coroot_eq_three_mul`: if two coroots have squared
  lengths `ℓ` and `3 ℓ` with `ℓ > 0`, then `V` is spanned by two vectors.  (A non-orthogonal pair
  of such coroots spans an embedded `𝔤₂` (`RootPairing.EmbeddedG2` for `P.flip`); every other
  coroot is orthogonal to it, so the `ℚ`-span of that pair is stable, hence is `V`.)
* `finrank_addMonoidHom_int_le_finrank_rat`: `rank_ℤ (X →+ ℤ) ≤ dim_ℚ (X →+ ℚ)` when the latter is
  finite-dimensional and `X →+ ℤ` is finite free.

So in an irreducible reduced root system of rank at least `3`, no two coroots have length ratio `3`.
-/

open Module Set

namespace RootPairing

variable {ι M N V : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] [AddCommGroup V]
  [Module ℚ V] (P : RootPairing ι ℤ M N) [P.IsCrystallographic] [P.IsReduced]
  [Module.IsTorsionFree ℤ M] [Module.IsTorsionFree ℤ N]

omit [Module.IsTorsionFree ℤ N] in
/-- The `ℚ`-span of the image of a `ℤ`-span under an additive map. -/
private lemma map_mem_span_rat (φ : N →+ V) {s : Set N} {x : N} (hx : x ∈ Submodule.span ℤ s) :
    φ x ∈ Submodule.span ℚ (φ '' s) := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => simpa using Submodule.add_mem _ ha hb
  | smul n a _ ha =>
    rw [map_zsmul]
    exact Submodule.smul_of_tower_mem _ n ha

omit [P.IsCrystallographic] [P.IsReduced] [Module.IsTorsionFree ℤ M] [Module.IsTorsionFree ℤ N] in
/-- An embedded `𝔤₂` among the coroots spans `V`, if `V` is irreducible. -/
private lemma span_eq_top_of_embeddedG2 [E : P.flip.EmbeddedG2] (φ : N →+ V)
    (ρ : ι → V →ₗ[ℚ] ℚ) (hρ : ∀ i y, ρ i (φ y) = (P.toLinearMap (P.root i) y : ℚ))
    (hirr : ∀ W : Submodule ℚ V, (∀ i, ∀ v ∈ W, v - ρ i v • φ (P.coroot i) ∈ W) → W ≠ ⊥ → W = ⊤)
    (hne : φ (P.coroot (EmbeddedG2.short P.flip)) ≠ 0) :
    Submodule.span ℚ {φ (P.coroot (EmbeddedG2.long P.flip)),
      φ (P.coroot (EmbeddedG2.short P.flip))} = ⊤ := by
  set l := EmbeddedG2.long P.flip
  set s := EmbeddedG2.short P.flip
  set W := Submodule.span ℚ {φ (P.coroot l), φ (P.coroot s)} with hW
  refine hirr W (fun i v hv => ?_) ?_
  · by_cases hi : P.flip.root i ∈ EmbeddedG2.allRoots P.flip
    · have hmem := map_mem_span_rat φ (EmbeddedG2.mem_span_of_mem_allRoots P.flip hi)
      have himg : φ '' {EmbeddedG2.longRoot P.flip, EmbeddedG2.shortRoot P.flip} =
          {φ (P.coroot l), φ (P.coroot s)} := by
        rw [Set.image_insert_eq, Set.image_singleton]; rfl
      rw [himg] at hmem
      exact W.sub_mem hv (W.smul_mem _ hmem)
    · obtain ⟨h1, h2⟩ := EmbeddedG2.isOrthogonal_short_and_long P.flip hi
      have hker : W ≤ LinearMap.ker (ρ i) := by
        refine Submodule.span_le.mpr ?_
        rintro _ (rfl | rfl)
        · change ρ i (φ (P.coroot l)) = 0
          rw [hρ, root_coroot_eq_pairing]
          have := h2.2
          rw [pairing_flip] at this
          exact_mod_cast this
        · change ρ i (φ (P.coroot s)) = 0
          rw [hρ, root_coroot_eq_pairing]
          have := h1.2
          rw [pairing_flip] at this
          exact_mod_cast this
      have h0 : ρ i v = 0 := hker hv
      rw [h0, zero_smul, sub_zero]
      exact hv
  · intro h0
    have : φ (P.coroot s) ∈ W := Submodule.subset_span (by simp)
    rw [h0, Submodule.mem_bot] at this
    exact hne this

/-- **Coroot length ratio `3` forces dimension at most `2`.** If two coroots `β^∨, η^∨` have
`Q(η^∨, η^∨) = 3 Q(β^∨, β^∨) > 0`, then `V` is spanned by two vectors. -/
theorem exists_span_eq_top_of_form_coroot_eq_three_mul (φ : N →+ V) (ρ : ι → V →ₗ[ℚ] ℚ)
    (hρ : ∀ i y, ρ i (φ y) = (P.toLinearMap (P.root i) y : ℚ))
    (Q : LinearMap.BilinForm ℚ V) (hQ : Q.IsSymm)
    (hinv : ∀ i j l, Q (φ (P.coroot (P.reflectionPerm i j))) (φ (P.coroot (P.reflectionPerm i l))) =
      Q (φ (P.coroot j)) (φ (P.coroot l)))
    (hirr : ∀ W : Submodule ℚ V, (∀ i, ∀ v ∈ W, v - ρ i v • φ (P.coroot i) ∈ W) → W ≠ ⊥ → W = ⊤)
    (β η : ι) (hβ : 0 < Q (φ (P.coroot β)) (φ (P.coroot β)))
    (h3 : Q (φ (P.coroot η)) (φ (P.coroot η)) = 3 * Q (φ (P.coroot β)) (φ (P.coroot β))) :
    ∃ a b : V, Submodule.span ℚ {a, b} = ⊤ := by
  set c : ι → V := fun i => φ (P.coroot i) with hc
  set ℓ : ι → ℚ := fun i => Q (c i) (c i) with hℓ
  have rel := P.two_mul_form_coroot_eq_pairing_mul φ Q hinv
  have hsymm : ∀ x y, Q x y = Q y x := fun x y => by simpa using hQ.eq x y
  -- a coroot of the same length as `β^∨` not orthogonal to `η^∨`
  obtain ⟨j, hjℓ, hj⟩ : ∃ j, ℓ j = ℓ β ∧ Q (c η) (c j) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    let W := Submodule.span ℚ {v | ∃ j, ℓ j = ℓ β ∧ v = c j}
    have hstab : ∀ i, ∀ v ∈ W, v - ρ i v • c i ∈ W := by
      intro i v hv
      let f : V →ₗ[ℚ] V := LinearMap.id - (ρ i).smulRight (c i)
      have hle : W ≤ W.comap f := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨l, hl, rfl⟩
        have hf : f (c l) = c (P.reflectionPerm i l) := by
          simp only [f, hc, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply, hρ,
            root_coroot_eq_pairing]
          rw [coroot_reflectionPerm, coreflection_apply_coroot, map_sub, map_zsmul,
            Int.cast_smul_eq_zsmul]
        change f (c l) ∈ W
        rw [hf]
        refine Submodule.subset_span ⟨_, ?_, rfl⟩
        rw [← hl]
        exact hinv i l l
      exact hle hv
    have hW : W = ⊤ := by
      refine hirr W hstab ?_
      intro h0
      have hmem : c β ∈ W := Submodule.subset_span ⟨β, rfl, rfl⟩
      rw [h0, Submodule.mem_bot] at hmem
      have : ℓ β = 0 := by simp [hℓ, hmem]
      exact absurd this (ne_of_gt hβ)
    have hker : W ≤ LinearMap.ker (Q (c η)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨l, hl, rfl⟩
      exact hcon l hl
    rw [hW] at hker
    have h0 : ℓ η = 0 := hker Submodule.mem_top
    change ℓ η = 3 * ℓ β at h3
    linarith
  have h1 := rel j η
  have h2 := rel η j
  change 2 * Q (c η) (c j) = _ * ℓ j at h1
  change 2 * Q (c j) (c η) = _ * ℓ η at h2
  change ℓ η = 3 * ℓ β at h3
  rw [hsymm (c j), h1, hjℓ, h3] at h2
  have hp0 : (P.pairing j η : ℚ) ≠ 0 := by
    intro h; rw [h, zero_mul] at h1; exact hj (by linarith)
  have hmem := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed j η
  have e1 : P.pairingIn ℤ j η = P.pairing j η := by simpa using P.algebraMap_pairingIn ℤ j η
  have e2 : P.pairingIn ℤ η j = P.pairing η j := by simpa using P.algebraMap_pairingIn ℤ η j
  have hβ' : ℓ β ≠ 0 := ne_of_gt hβ
  -- `⟨j, η^∨⟩ = 3 ⟨η, j^∨⟩`, so `⟨j, η^∨⟩ = ± 3`
  have h33 : (P.pairing j η : ℚ) = 3 * P.pairing η j := by
    have := mul_right_cancel₀ hβ' (show (P.pairing j η : ℚ) * ℓ β = (3 * P.pairing η j) * ℓ β by
      linarith)
    exact this
  have hint : P.pairing j η = 3 * P.pairing η j := by exact_mod_cast h33
  rw [e1, e2] at hmem
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hmem
  have hcase : P.flip.pairingIn ℤ η j = -3 ∨ P.flip.pairingIn ℤ η j = 3 := by
    have ef : P.flip.pairingIn ℤ η j = P.pairing j η := by
      have := P.flip.algebraMap_pairingIn ℤ η j
      simp only [eq_intCast, Int.cast_id, pairing_flip] at this
      exact this
    rw [ef]
    have hp0' : P.pairing j η ≠ 0 := by exact_mod_cast hp0
    rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ |
        ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rw [ha, hb] at hint <;> rw [ha] at hp0' ⊢ <;> omega
  have hcj : c j ≠ 0 := by
    intro h0
    have : ℓ j = 0 := by simp [hℓ, h0]
    rw [hjℓ] at this
    exact hβ' this
  rcases hcase with h | h
  · let E : P.flip.EmbeddedG2 :=
      { long := η, short := j, pairingIn_long_short := h }
    exact ⟨_, _, P.span_eq_top_of_embeddedG2 φ ρ hρ hirr hcj⟩
  · let E : P.flip.EmbeddedG2 := EmbeddedG2.ofPairingInThree P.flip η j h
    exact ⟨_, _, P.span_eq_top_of_embeddedG2 φ ρ hρ hirr hcj⟩

end RootPairing

/-- `rank_ℤ (X →+ ℤ) ≤ dim_ℚ (X →+ ℚ)`, via `y ↦ (y : X →+ ℚ)`. -/
theorem finrank_addMonoidHom_int_le_finrank_rat (X : Type*) [AddCommGroup X]
    [Module.Finite ℤ (X →+ ℤ)] [Module.Free ℤ (X →+ ℤ)] [Module.Finite ℚ (X →+ ℚ)] :
    finrank ℤ (X →+ ℤ) ≤ finrank ℚ (X →+ ℚ) := by
  let ι : (X →+ ℤ) →ₗ[ℤ] (X →+ ℚ) :=
    { toFun := fun y => (Int.castAddHom ℚ).comp y
      map_add' := fun a b => by ext; simp
      map_smul' := fun n a => by ext; simp }
  have hinj : Function.Injective ι := by
    intro a b h
    ext x
    have := congrArg (fun f : X →+ ℚ => f x) h
    simpa [ι] using this
  let b := Module.Free.chooseBasis ℤ (X →+ ℤ)
  have hli : LinearIndependent ℤ (ι ∘ b) :=
    b.linearIndependent.map' ι (LinearMap.ker_eq_bot.mpr hinj)
  have hliQ : LinearIndependent ℚ (ι ∘ b) := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hli
  rw [finrank_eq_card_chooseBasisIndex]
  exact hliQ.fintype_card_le_finrank

/-- If `X →+ ℚ` is spanned by two vectors then `rank_ℤ (X →+ ℤ) ≤ 2`. -/
theorem finrank_addMonoidHom_int_le_two_of_span_eq_top (X : Type*) [AddCommGroup X]
    [Module.Finite ℤ (X →+ ℤ)] [Module.Free ℤ (X →+ ℤ)] {a b : X →+ ℚ}
    (h : Submodule.span ℚ {a, b} = ⊤) : finrank ℤ (X →+ ℤ) ≤ 2 := by
  classical
  have : Module.Finite ℚ (X →+ ℚ) := ⟨h ▸ Submodule.fg_span (Set.toFinite {a, b})⟩
  refine (finrank_addMonoidHom_int_le_finrank_rat X).trans ?_
  rw [← finrank_top ℚ (X →+ ℚ), ← h]
  refine (finrank_span_le_card ({a, b} : Set (X →+ ℚ))).trans ?_
  rw [Set.toFinset_insert, Set.toFinset_singleton]
  exact Finset.card_le_two
