/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Classical.Linear
import ReductiveReps.HighestWeight.Premet
import ReductiveReps.SL2.PolynomialReps
import ReductiveReps.Weights.RankOneSmall

/-!
# Small modules for `SL₂` with an invariant form

Let `k` be algebraically closed of characteristic `p > 0`.

* `SL2Form.rankOne`: `SL₂` satisfies the hypothesis `RankOne` of `ReductiveReps.Weights.RankOneSmall`.
* `SL2Form.isSemisimple_of_form`: **a rational `SL₂`-module of dimension less than `2 p` with a nondegenerate reflexive invariant form is semisimple.**
* `SL2Form.isSemisimple_of_finrank_le`: a rational `SL₂`-module of dimension at most `p` is semisimple.
* `SL2Form.isSemisimple_comp_of_form`: the restriction of a module for `G` along a homomorphism `SL₂ → G`.
* `SL2Form.isSemisimpleFor_of_form`: the same for homomorphisms `SL₂(k) → GL(V)` which are polynomial on the root subgroups.

The proofs apply `RankOne.isSemisimple_of_form` and `RankOne.allSS`. These are for reduced coordinate rings, so we use that the scheme `SL₂`, defined by `det = 1`, and the closed
subgroup scheme defined by all functions which vanish on `SL₂(k)` have the same points.
-/

universe u v

open AlgebraicGeometry AlgebraicGeometry.GroupScheme

namespace SL2Form

variable {k : Type u} [Field k] [IsAlgClosed k]

variable (k) in
/-- **`SL₂` has rank one**: the roots are `±α`, and a character orthogonal to `α^∨` is zero. -/
theorem rankOne : ∃ α, RankOne (isReductive_sl k 2) (isMaxTorusIdeal_slTorus k 1) α := by
  have hs := isLinearSplit_sl k 1
  let χ := wtChi hs.closure_eq _ hs.le_wtTorusIdeal
  have hmem : ∀ β, β ∈ rootSet _ (isMaxTorusIdeal_slTorus k 1).isTorus ↔ ∃ i j, i ≠ j ∧ β = χ i - χ j := hs.mem_rootSet_iff
  have hα : χ 0 - χ 1 ∈ rootSet _ (isMaxTorusIdeal_slTorus k 1).isTorus := (hmem _).2 ⟨0, 1, by decide, rfl⟩
  have hor : ∀ β ∈ rootSet _ (isMaxTorusIdeal_slTorus k 1).isTorus, β = χ 0 - χ 1 ∨ β = -(χ 0 - χ 1) := fun β hβ => by
    obtain ⟨i, j, hij, rfl⟩ := (hmem β).1 hβ
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Or.inl rfl
    · exact Or.inr (neg_sub _ _).symm
    · exact absurd rfl hij
  refine ⟨_, hα, hor, fun μ hμ => (isSimplyConnected_sl k 1).isSemisimpleGroup μ fun i => ?_⟩
  have key : ∀ β ∈ rootSet _ (isMaxTorusIdeal_slTorus k 1).isTorus, (weylRootDatum _ (isReductive_sl k 2) (isMaxTorusIdeal_slTorus k 1)).coroot β μ = 0 := fun β hβ => by
    rcases hor β hβ with rfl | rfl
    · exact hμ
    · rw [coroot_neg_apply hα, hμ, neg_zero]
  exact key i.1 i.2

variable (k) in
/-- The homomorphism from the reduced group `SL₂` to the scheme `SL₂`. -/
noncomputable def redHom : SLHopf k (Fin 2) →ₐc[k] GLHopf k (Fin 2) ⧸ slGroupIdeal k (Fin 2) :=
  quotLiftBialgHom (slIdeal k (Fin 2)) (Bialgebra.Quotient.mkBialgHom (R := k) (slGroupIdeal k (Fin 2)))
    fun _ ha => Ideal.Quotient.eq_zero_iff_mem.2 (slIdeal_le_slGroupIdeal k _ ha)

omit [IsAlgClosed k] in
/-- `redHom` is surjective on points. -/
theorem redHom_surjective : Function.Surjective (kPointsPullHom (redHom k)) := fun x => by
  let y := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) (slIdeal k (Fin 2))) x
  obtain ⟨g, hg⟩ : ∃ g, y = GLHopf.glPoint g := ⟨_, (glPoint_pointsEquiv y).symm⟩
  have h1 : g ∈ slGroup k (Fin 2) := mem_slGroup_of_kills k le_rfl g (hg ▸ killsIdeal_kPointsPullHom_mk _ x)
  obtain ⟨z, hz⟩ := exists_kPointsPullHom_mk_eq (k := k) (slGroupIdeal k (Fin 2)) (g := y)
    (hg ▸ killsIdeal_matrixGroupIdeal_of_mem h1)
  exact ⟨z, kPointsPullHom_mk_injective _ hz⟩

section
variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] {V : Type v} [AddCommGroup V] [Module k V]

omit [IsAlgClosed k] in
/-- The restriction of a rational representation along a homomorphism is rational. -/
theorem isRational_comp {ρ : Representation k (WithConv (A →ₐ[k] k)) V} (hρ : IsRational ρ) (φ : A →ₐc[k] B) : IsRational (ρ.comp (kPointsPullHom φ)) := fun f v => by
  obtain ⟨a, ha⟩ := hρ f v
  exact ⟨φ a, fun g => ha _⟩

end

section Main
variable (p : ℕ) [Fact p.Prime] [CharP k p] {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {R : Representation k (WithConv (SLHopf k (Fin 2) →ₐ[k] k)) V}

omit [IsAlgClosed k] [FiniteDimensional k V] in
/-- A representation is semisimple if it is semisimple for the reduced group. -/
theorem isSemisimple_of_red (h : Representation.IsSemisimpleRepresentation (R.comp (kPointsPullHom (redHom k)))) : R.IsSemisimpleRepresentation :=
  h.of_same_operators (fun g => ⟨_, rfl⟩) fun g => by
    obtain ⟨x, rfl⟩ := redHom_surjective g
    exact ⟨x, rfl⟩

/-- **A rational `SL₂`-module of dimension less than `2 p` with a nondegenerate reflexive invariant form is semisimple.** -/
theorem isSemisimple_of_form (hR : IsRational R) {f : LinearMap.BilinForm k V} (hinv : ∀ g v w, f (R g v) (R g w) = f v w) (hnd : f.Nondegenerate) (hr : f.IsRefl)
    (hd : Module.finrank k V < 2 * p) : R.IsSemisimpleRepresentation := by
  obtain ⟨α, hα⟩ := rankOne k
  exact isSemisimple_of_red (hα.isSemisimple_of_form p (isRational_comp hR (redHom k)) (fun g => hinv _) hnd hr hd)

/-- **A rational `SL₂`-module of dimension at most `p` is semisimple.** -/
theorem isSemisimple_of_finrank_le (hR : IsRational R) (hd : Module.finrank k V ≤ p) : R.IsSemisimpleRepresentation := by
  obtain ⟨α, hα⟩ := rankOne k
  exact isSemisimple_of_red (hα.allSS p V _ (isRational_comp hR (redHom k)) (Nat.lt_succ_of_le hd))

/-- Let `SL₂ → G` be a homomorphism, with comorphism `φ`, and let `ρ` be a rational representation of `G` of dimension less than `2 p` with a nondegenerate reflexive form which is
invariant under `SL₂`. Then the restriction of `ρ` to `SL₂` is semisimple. -/
theorem isSemisimple_comp_of_form {A : Type u} [CommRing A] [HopfAlgebra k A] (φ : A →ₐc[k] SLHopf k (Fin 2)) {ρ : Representation k (WithConv (A →ₐ[k] k)) V} (hρ : IsRational ρ)
    {f : LinearMap.BilinForm k V} (hinv : ∀ g v w, f (ρ (kPointsPullHom φ g) v) (ρ (kPointsPullHom φ g) w) = f v w) (hnd : f.Nondegenerate) (hr : f.IsRefl)
    (hd : Module.finrank k V < 2 * p) : Representation.IsSemisimpleRepresentation (ρ.comp (kPointsPullHom φ)) :=
  isSemisimple_of_form p (isRational_comp hρ φ) hinv hnd hr hd

open Matrix SL2Poly in
open SL2Restricted.IsRestricted (upper) in
/-- The theorem for a homomorphism `SL₂(k) → GL(V)` which is polynomial on the root subgroups. -/
theorem isSemisimpleFor_of_form {ω : SpecialLinearGroup (Fin 2) k →* Module.End k V} {D : ℕ} (hx : PolyLE D fun t => ω (upper t)) (hy : PolyLE D fun t => ω (lower t))
    {f : LinearMap.BilinForm k V} (hinv : ∀ g v w, f (ω g v) (ω g w) = f v w) (hnd : f.Nondegenerate) (hr : f.IsRefl) (hd : Module.finrank k V < 2 * p) :
    ReductiveReps.IsSemisimpleFor (Set.range ω) := fun N hN => by
  have h := isSemisimple_of_form p (isRational hx hy) (fun g => hinv _) hnd hr hd
  obtain ⟨N', hN'⟩ := h.exists_isCompl ⟨N, fun g v hv => hN _ ⟨_, rfl⟩ v hv⟩
  refine ⟨N'.toSubmodule, ?_, ?_⟩
  · rintro _ ⟨g, rfl⟩ v hv
    have := N'.apply_mem_toSubmodule ((SLHopf.pointsEquiv k k (Fin 2)).symm g) hv
    rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at this
  · rw [isCompl_iff, disjoint_iff, codisjoint_iff] at hN' ⊢
    exact ⟨congrArg Subrepresentation.toSubmodule hN'.1, congrArg Subrepresentation.toSubmodule hN'.2⟩

end Main

end SL2Form
