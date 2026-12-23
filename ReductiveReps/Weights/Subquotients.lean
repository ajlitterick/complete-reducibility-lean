/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Weights.TopWeight
import ReductiveReps.Weights.Intervals

/-!
# Subquotients of a rational representation

Let `ρ` be a rational representation of a connected reductive group on `V`, and let `L = Subrepresentation ρ` be its lattice of submodules. For `X ≤ Y` in
`L` the module `Y / X` is semisimple if and only if the interval `[X, Y]` is complemented (`LatticeIntervals.Compl`).

* `mult μ X`: the dimension of the `μ`-weight space of `X`; `mult_sup_add_mult_inf`, `exists_mult_lt`.
* `Subquot X Y`: the module `Y / X`; `finrank_subquot`, `finrank_wt_subquot`, `compl_of_isSemisimple`.
* `exists_mult_eq_add_one`: a simple subquotient has a weight of multiplicity one.
* `compl_of_mult`: an extension of two simple subquotients with the same weight multiplicities splits.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct LatticeIntervals

namespace AlgebraicGeometry
namespace GroupScheme

section Lattice

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] {ρ : Representation k G V}

instance : IsModularLattice (Subrepresentation ρ) := ⟨fun {X} Y {Z} h => by
  have h1 : X.toSubmodule ≤ Z.toSubmodule := h
  have h2 := IsModularLattice.sup_inf_le_assoc_of_le Y.toSubmodule h1
  exact h2⟩

theorem finrank_strictMono [FiniteDimensional k V] : StrictMono fun X : Subrepresentation ρ => Module.finrank k X.toSubmodule := fun X Y h =>
  Submodule.finrank_lt_finrank_of_lt (show X.toSubmodule < Y.toSubmodule from
    lt_of_le_of_ne h.le fun h0 => h.ne (Subrepresentation.toSubmodule_injective h0))

instance [FiniteDimensional k V] : WellFoundedLT (Subrepresentation ρ) := finrank_strictMono.wellFoundedLT

instance [FiniteDimensional k V] : WellFoundedGT (Subrepresentation ρ) :=
  StrictMono.wellFoundedGT (β := Submodule k V) (f := fun X => X.toSubmodule) fun _ _ h =>
    lt_of_le_of_ne h.le fun h0 => h.ne (Subrepresentation.toSubmodule_injective h0)

theorem finrank_sup_add_finrank_inf [FiniteDimensional k V] (X Y : Subrepresentation ρ) :
    Module.finrank k (X ⊔ Y).toSubmodule + Module.finrank k (X ⊓ Y).toSubmodule = Module.finrank k X.toSubmodule + Module.finrank k Y.toSubmodule :=
  Submodule.finrank_sup_add_finrank_inf_eq _ _

/-- The module `Y / X`. -/
abbrev Subquot (X Y : Subrepresentation ρ) : Type _ := Y.toSubmodule ⧸ X.toSubmodule.comap Y.toSubmodule.subtype

/-- The action on `Y / X`. -/
abbrev subquotRep (X Y : Subrepresentation ρ) : Representation k G (Subquot X Y) :=
  (ρ.subrepresentation Y.toSubmodule fun g _ hw => Y.apply_mem_toSubmodule g hw).quotient (X.toSubmodule.comap Y.toSubmodule.subtype)
    fun g _ hw => X.apply_mem_toSubmodule g hw

theorem finrank_subquot [FiniteDimensional k V] {X Y : Subrepresentation ρ} (h : X ≤ Y) :
    Module.finrank k (Subquot X Y) + Module.finrank k X.toSubmodule = Module.finrank k Y.toSubmodule := by
  rw [← Submodule.finrank_quotient_add_finrank (X.toSubmodule.comap Y.toSubmodule.subtype), (Submodule.comapSubtypeEquivOfLe h).finrank_eq]

/-- The submodule of `V` which corresponds to a submodule of `Y / X`. -/
def pullSub (X Y : Subrepresentation ρ) (N : Submodule k (Subquot X Y)) (hN : ∀ g, ∀ w ∈ N, subquotRep X Y g w ∈ N) : Subrepresentation ρ :=
  ⟨(N.comap (Submodule.mkQ _)).map Y.toSubmodule.subtype, by
    rintro g _ ⟨v, hv, rfl⟩
    exact ⟨⟨ρ g v, Y.apply_mem_toSubmodule g v.2⟩, hN g _ hv, rfl⟩⟩

/-- The submodule of `Y / X` which corresponds to a submodule of `V`. -/
def pushSub (X Y N : Subrepresentation ρ) : Submodule k (Subquot X Y) := (N.toSubmodule.comap Y.toSubmodule.subtype).map (Submodule.mkQ _)

theorem pushSub_stable (X Y N : Subrepresentation ρ) (g : G) (w : Subquot X Y) (hw : w ∈ pushSub X Y N) : subquotRep X Y g w ∈ pushSub X Y N := by
  obtain ⟨v, hv, rfl⟩ := hw
  exact ⟨⟨ρ g v, Y.apply_mem_toSubmodule g v.2⟩, N.apply_mem_toSubmodule g hv, rfl⟩

theorem pullSub_pushSub {X Y N : Subrepresentation ρ} (h1 : X ≤ N) (h2 : N ≤ Y) : pullSub X Y (pushSub X Y N) (pushSub_stable X Y N) = N := by
  refine le_antisymm ?_ fun v hv => ⟨⟨v, h2 hv⟩, ⟨⟨v, h2 hv⟩, hv, rfl⟩, rfl⟩
  rintro _ ⟨v, ⟨w, hw, hvw⟩, rfl⟩
  have h3 : w - v ∈ X.toSubmodule.comap Y.toSubmodule.subtype := (Submodule.Quotient.eq _).1 hvw
  have h4 : (v : V) = w - (w - v : Y.toSubmodule) := by simp
  change (v : V) ∈ N.toSubmodule
  rw [h4]
  exact Submodule.sub_mem _ hw (h1 h3)

theorem mem_pullSub {X Y : Subrepresentation ρ} {N : Submodule k (Subquot X Y)} {hN} {v : V} :
    v ∈ pullSub X Y N hN ↔ ∃ h : v ∈ Y.toSubmodule, Submodule.Quotient.mk ⟨v, h⟩ ∈ N :=
  ⟨fun ⟨w, hw, h⟩ => by subst h; exact ⟨w.2, hw⟩, fun ⟨h, h'⟩ => ⟨⟨v, h⟩, h', rfl⟩⟩

theorem le_pullSub {X Y : Subrepresentation ρ} (h : X ≤ Y) (N : Submodule k (Subquot X Y)) (hN) : X ≤ pullSub X Y N hN := fun v hv =>
  mem_pullSub.2 ⟨h hv, by
    have : (Submodule.Quotient.mk ⟨v, h hv⟩ : Subquot X Y) = 0 := (Submodule.Quotient.mk_eq_zero _).2 hv
    rw [this]; exact N.zero_mem⟩

theorem pullSub_le {X Y : Subrepresentation ρ} (N : Submodule k (Subquot X Y)) (hN) : pullSub X Y N hN ≤ Y := fun _ hv => (mem_pullSub.1 hv).1

theorem mk_subquot_eq_zero {X Y : Subrepresentation ρ} {v : Y.toSubmodule} : (Submodule.Quotient.mk v : Subquot X Y) = 0 ↔ (v : V) ∈ X.toSubmodule :=
  Submodule.Quotient.mk_eq_zero _

theorem pullSub_bot {X Y : Subrepresentation ρ} (h : X ≤ Y) (hN) : pullSub X Y ⊥ hN = X :=
  le_antisymm (fun v hv => by
    obtain ⟨h1, h2⟩ := mem_pullSub.1 hv
    exact mk_subquot_eq_zero.1 ((Submodule.mem_bot k).1 h2)) (le_pullSub h _ _)

theorem pullSub_top {X Y : Subrepresentation ρ} (hN) : pullSub X Y ⊤ hN = Y :=
  le_antisymm (pullSub_le _ _) fun _ hv => mem_pullSub.2 ⟨hv, trivial⟩

theorem pullSub_injective {X Y : Subrepresentation ρ} {N N' : Submodule k (Subquot X Y)} {hN hN'} (h : pullSub X Y N hN = pullSub X Y N' hN') : N = N' := by
  ext v
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  have h1 : (v : V) ∈ pullSub X Y N hN ↔ (v : V) ∈ pullSub X Y N' hN' := by rw [h]
  rw [mem_pullSub, mem_pullSub] at h1
  exact ⟨fun h2 => (h1.1 ⟨v.2, h2⟩).2, fun h2 => (h1.2 ⟨v.2, h2⟩).2⟩

/-- A complement in `Y / X` gives a complement in the interval `[X, Y]`. -/
theorem exists_compl_of_isCompl {X Y N : Subrepresentation ρ} (h1 : X ≤ N) (h2 : N ≤ Y) {N' : Submodule k (Subquot X Y)}
    (hN' : ∀ g, ∀ w ∈ N', subquotRep X Y g w ∈ N') (h : IsCompl (pushSub X Y N) N') : ∃ N' : Subrepresentation ρ, N ⊓ N' = X ∧ N ⊔ N' = Y := by
  refine ⟨pullSub X Y N' hN', le_antisymm (fun v hv => ?_) (le_inf h1 (le_pullSub (h1.trans h2) _ _)), le_antisymm (sup_le h2 (pullSub_le _ _)) fun v hv => ?_⟩
  · obtain ⟨h3, h4⟩ := mem_pullSub.1 (show v ∈ pullSub X Y N' hN' from hv.2)
    have h5 : (Submodule.Quotient.mk ⟨v, h3⟩ : Subquot X Y) ∈ pushSub X Y N ⊓ N' := ⟨⟨⟨v, h3⟩, hv.1, rfl⟩, h4⟩
    rw [h.inf_eq_bot, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at h5
    exact h5
  · have h5 : (Submodule.Quotient.mk ⟨v, hv⟩ : Subquot X Y) ∈ pushSub X Y N ⊔ N' := by rw [h.sup_eq_top]; trivial
    obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, hab⟩ := Submodule.mem_sup.1 h5
    have h6 : (v : V) = a + (v - a) := by abel
    change v ∈ N.toSubmodule ⊔ (pullSub X Y N' hN').toSubmodule
    rw [h6]
    refine Submodule.add_mem_sup ha (mem_pullSub.2 ⟨Y.toSubmodule.sub_mem hv a.2, ?_⟩)
    have h7 : (Submodule.Quotient.mk ⟨v - a, Y.toSubmodule.sub_mem hv a.2⟩ : Subquot X Y) = b := by
      have h8 : (Submodule.Quotient.mk ⟨v - a, Y.toSubmodule.sub_mem hv a.2⟩ : Subquot X Y) = Submodule.Quotient.mk ⟨v, hv⟩ - Submodule.mkQ _ a := rfl
      rw [h8, ← hab]; abel
    rwa [h7]

/-- If `Y / X` is semisimple then the interval `[X, Y]` is complemented. -/
theorem compl_of_isSemisimple {X Y : Subrepresentation ρ} (h : (subquotRep X Y).IsSemisimpleRepresentation) : Compl X Y := fun N h1 h2 => by
  obtain ⟨T, hT⟩ := h.exists_isCompl (⟨pushSub X Y N, fun g w hw => pushSub_stable X Y N g w hw⟩ : Subrepresentation (subquotRep X Y))
  exact exists_compl_of_isCompl h1 h2 (N' := T.toSubmodule) (fun g w hw => T.apply_mem_toSubmodule g hw)
    ⟨disjoint_iff.2 (congrArg Subrepresentation.toSubmodule hT.inf_eq_bot), codisjoint_iff.2 (congrArg Subrepresentation.toSubmodule hT.sup_eq_top)⟩

theorem isSemisimple_of_compl (h : Compl (⊥ : Subrepresentation ρ) ⊤) : ρ.IsSemisimpleRepresentation :=
  ⟨fun N => by
    obtain ⟨N', h1, h2⟩ := h N bot_le le_top
    exact ⟨N', IsCompl.of_eq h1 h2⟩⟩

theorem simple_subquot {X Y : Subrepresentation ρ} (h : X ⋖ Y) (N : Submodule k (Subquot X Y)) (hN : ∀ g, ∀ w ∈ N, subquotRep X Y g w ∈ N) :
    N = ⊥ ∨ N = ⊤ := by
  rcases h.eq_or_eq (le_pullSub h.le N hN) (pullSub_le N hN) with h1 | h1
  · exact .inl (pullSub_injective (hN' := fun g w hw => by rw [Submodule.mem_bot] at hw ⊢; rw [hw, map_zero]) (h1.trans (pullSub_bot h.le _).symm))
  · exact .inr (pullSub_injective (hN' := fun _ _ _ => trivial) (h1.trans (pullSub_top _).symm))

end Lattice

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
  {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

/-- The dimension of the `μ`-weight space of `X`. -/
noncomputable def mult (μ : CharLattice k I) (X : Subrepresentation ρ) : ℕ := Module.finrank k ↥(X.toSubmodule ⊓ wt I ρ μ)

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
theorem isRational_subquot (hρ : IsRational ρ) (X Y : Subrepresentation ρ) : IsRational (subquotRep X Y) := (hρ.sub _ _).quot _ _

include hT in
/-- A submodule is stable under the projections to the weight spaces. -/
theorem wtProj_mem [FiniteDimensional k V] (hρ : IsRational ρ) {μ : CharLattice k I} {π : V →ₗ[k] V} (hπ1 : ∀ v ∈ wt I ρ μ, π v = v)
    (hπ2 : ∀ ν ≠ μ, ∀ v ∈ wt I ρ ν, π v = 0) (X : Subrepresentation ρ) {v : V} (hv : v ∈ X.toSubmodule) : π v ∈ X.toSubmodule := by
  have h1 := iSup_wt_eq_top hT.isTorus (hρ.sub X.toSubmodule fun g _ hw => X.apply_mem_toSubmodule g hw)
  have h2 : (⟨v, hv⟩ : X.toSubmodule) ∈ ⨆ ν, wt I (ρ.subrepresentation X.toSubmodule fun g _ hw => X.apply_mem_toSubmodule g hw) ν := by rw [h1]; trivial
  suffices h : ∀ w : X.toSubmodule, w ∈ ⨆ ν, wt I (ρ.subrepresentation X.toSubmodule fun g _ hw => X.apply_mem_toSubmodule g hw) ν → π w ∈ X.toSubmodule from h _ h2
  intro w hw
  induction hw using Submodule.iSup_induction' with
  | mem ν w hw =>
    have h3 : (w : V) ∈ wt I ρ ν := fun t ht => congrArg Subtype.val (hw t ht)
    by_cases h : ν = μ
    · subst h; rw [hπ1 _ h3]; exact w.2
    · rw [hπ2 _ h _ h3]; exact X.toSubmodule.zero_mem
  | zero => simp
  | add a b _ _ ha hb => rw [Submodule.coe_add, map_add]; exact X.toSubmodule.add_mem ha hb

include hT in
theorem mult_sup_add_mult_inf [FiniteDimensional k V] (hρ : IsRational ρ) (μ : CharLattice k I) (X Y : Subrepresentation ρ) :
    mult μ (X ⊔ Y) + mult μ (X ⊓ Y) = mult μ X + mult μ Y := by
  obtain ⟨π, h1, h2, h3⟩ := exists_wtProj hT hρ μ
  have h4 : (X ⊔ Y).toSubmodule ⊓ wt I ρ μ = X.toSubmodule ⊓ wt I ρ μ ⊔ Y.toSubmodule ⊓ wt I ρ μ := by
    refine le_antisymm ?_ (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
    rintro v ⟨hv, hv'⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [← h2 _ hv', map_add]
    exact Submodule.add_mem_sup ⟨wtProj_mem hT hρ h2 h3 X ha, h1 a⟩ ⟨wtProj_mem hT hρ h2 h3 Y hb, h1 b⟩
  have h5 : (X ⊓ Y).toSubmodule ⊓ wt I ρ μ = (X.toSubmodule ⊓ wt I ρ μ) ⊓ (Y.toSubmodule ⊓ wt I ρ μ) := inf_inf_distrib_right _ _ _
  rw [mult, mult, h4, h5]
  exact Submodule.finrank_sup_add_finrank_inf_eq _ _

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
theorem mult_mono [FiniteDimensional k V] (μ : CharLattice k I) {X Y : Subrepresentation ρ} (h : X ≤ Y) : mult μ X ≤ mult μ Y :=
  Submodule.finrank_mono (inf_le_inf_right _ h)

include hT in
theorem exists_mult_lt [FiniteDimensional k V] (hρ : IsRational ρ) {X Y : Subrepresentation ρ} (h : X < Y) : ∃ μ : CharLattice k I, mult μ X < mult μ Y := by
  by_contra! h1
  refine h.not_ge fun v hv => ?_
  have h3 := iSup_wt_eq_top hT.isTorus (hρ.sub Y.toSubmodule fun g _ hw => Y.apply_mem_toSubmodule g hw)
  have h2 : (⟨v, hv⟩ : Y.toSubmodule) ∈ ⨆ ν, wt I (ρ.subrepresentation Y.toSubmodule fun g _ hw => Y.apply_mem_toSubmodule g hw) ν := by rw [h3]; trivial
  suffices h : ∀ w : Y.toSubmodule, w ∈ ⨆ ν, wt I (ρ.subrepresentation Y.toSubmodule fun g _ hw => Y.apply_mem_toSubmodule g hw) ν → (w : V) ∈ X.toSubmodule from h _ h2
  intro w hw
  induction hw using Submodule.iSup_induction' with
  | mem ν w hw =>
    have h3 : (w : V) ∈ Y.toSubmodule ⊓ wt I ρ ν := ⟨w.2, fun t ht => congrArg Subtype.val (hw t ht)⟩
    rw [← Submodule.eq_of_le_of_finrank_le (inf_le_inf_right (wt I ρ ν) (show X.toSubmodule ≤ Y.toSubmodule from h.le)) (h1 ν)] at h3
    exact h3.1
  | zero => exact X.toSubmodule.zero_mem
  | add a b _ _ ha hb => exact X.toSubmodule.add_mem ha hb

/-- The weight spaces of `Y / X`. -/
theorem finrank_wt_subquot [FiniteDimensional k V] (hT : IsMaxTorusIdeal k A I) (hρ : IsRational ρ) {X Y : Subrepresentation ρ} (h : X ≤ Y) (μ : CharLattice k I) :
    Module.finrank k (wt I (subquotRep X Y) μ) + mult μ X = mult μ Y := by
  obtain ⟨π, h1, h2, h3⟩ := exists_wtProj hT hρ μ
  let f : ↥(Y.toSubmodule ⊓ wt I ρ μ) →ₗ[k] wt I (subquotRep X Y) μ :=
    ((Submodule.mkQ (X.toSubmodule.comap Y.toSubmodule.subtype)) ∘ₗ Submodule.inclusion inf_le_left).codRestrict _ fun v t ht => by
      have h4 := v.2.2 t ht
      have h5 : (⟨ρ t v, Y.apply_mem_toSubmodule t v.2.1⟩ : Y.toSubmodule) = torusPtChar I t ht (Multiplicative.ofAdd μ) • ⟨v, v.2.1⟩ := Subtype.ext h4
      exact congrArg (Submodule.mkQ (X.toSubmodule.comap Y.toSubmodule.subtype)) h5
  have hf : Function.Surjective f := by
    rintro ⟨w, hw⟩
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    let v' : Y.toSubmodule := ⟨π v, wtProj_mem hT hρ h2 h3 Y v.2⟩
    refine ⟨⟨π v, v'.2, h1 _⟩, Subtype.ext ?_⟩
    -- `v - π v` has components of weights other than `μ` only
    obtain ⟨π', h1', h2', h3'⟩ := exists_wtProj hT (isRational_subquot hρ X Y) μ
    have key : ∀ v : Y.toSubmodule, (Submodule.Quotient.mk ⟨π v, wtProj_mem hT hρ h2 h3 Y v.2⟩ : Subquot X Y) = π' (Submodule.Quotient.mk v) := by
      intro v
      have h6 : v ∈ ⨆ ν, wt I (ρ.subrepresentation Y.toSubmodule fun g _ hw => Y.apply_mem_toSubmodule g hw) ν := by
        rw [iSup_wt_eq_top hT.isTorus (hρ.sub Y.toSubmodule fun g _ hw => Y.apply_mem_toSubmodule g hw)]; trivial
      induction h6 using Submodule.iSup_induction' with
      | mem ν v hv =>
        have h7 : (v : V) ∈ wt I ρ ν := fun t ht => congrArg Subtype.val (hv t ht)
        have h8 : (Submodule.Quotient.mk v : Subquot X Y) ∈ wt I (subquotRep X Y) ν := fun t ht => congrArg (Submodule.mkQ (X.toSubmodule.comap Y.toSubmodule.subtype)) (hv t ht)
        by_cases hν : ν = μ
        · subst hν
          rw [h2' _ h8]; congr 1; exact Subtype.ext (h2 _ h7)
        · rw [h3' _ hν _ h8, Submodule.Quotient.mk_eq_zero]
          change π v ∈ X.toSubmodule
          rw [h3 _ hν _ h7]; exact X.toSubmodule.zero_mem
      | zero =>
        rw [Submodule.Quotient.mk_zero, map_zero, Submodule.Quotient.mk_eq_zero]
        change π (0 : V) ∈ X.toSubmodule
        rw [map_zero]; exact X.toSubmodule.zero_mem
      | add a b _ _ ha hb =>
        rw [Submodule.Quotient.mk_add, map_add, ← ha, ← hb, ← Submodule.Quotient.mk_add]
        congr 1; exact Subtype.ext (map_add π _ _)
    exact (key v).trans (h2' _ hw)
  have h4 := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.2 hf, finrank_top] at h4
  have h5 : (LinearMap.ker f).map (Submodule.subtype _) = X.toSubmodule ⊓ wt I ρ μ := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨mk_subquot_eq_zero.1 (congrArg Subtype.val (LinearMap.mem_ker.1 hw)), w.2.2⟩
    · rintro ⟨hv, hv'⟩
      exact ⟨⟨v, h hv, hv'⟩, LinearMap.mem_ker.2 (Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 hv)), rfl⟩
  have h6 : Module.finrank k (LinearMap.ker f) = mult μ X := by
    rw [mult, ← h5]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _))
  rw [← h6]; exact h4

include hred in
/-- Two simple subquotients `Y / X` and `Z / Y` with the same highest weight: the extension `Z / X` splits. -/
theorem compl_of_top [FiniteDimensional k V] (hρ : IsRational ρ) {y : CocharLattice k I} (hy : IsRegularCochar I hT.isTorus y) {X Y Z : Subrepresentation ρ}
    (hXY : X ⋖ Y) (hYZ : Y ⋖ Z) {μ : CharLattice k I} (h1 : mult μ X < mult μ Y) (h2 : mult μ Y < mult μ Z)
    (h3 : ∀ ν, mult ν X < mult ν Z → ν ≠ μ → y ν < y μ) : Compl X Z := by
  have hXZ := hXY.le.trans hYZ.le
  have hw : ∀ ν, wt I (subquotRep X Z) ν ≠ ⊥ ↔ mult ν X < mult ν Z := fun ν => by
    have := finrank_wt_subquot hT hρ hXZ ν
    rw [Ne, ← Submodule.finrank_eq_zero (R := k)]; omega
  have htop : IsTop (subquotRep X Z) y μ := ⟨(hw μ).2 (h1.trans h2), fun ν hν hne => h3 ν ((hw ν).1 hν) hne⟩
  have hpull : ∀ (N : Submodule k (Subquot X Z)) (hN), pullSub X Z N hN = Y → N = pushSub X Z Y := fun N hN h =>
    pullSub_injective (hN' := pushSub_stable X Z Y) (h.trans (pullSub_pushSub hXY.le hYZ.le).symm)
  have hne1 : pushSub X Z Y ⊓ wt I (subquotRep X Z) μ ≠ ⊥ := by
    -- a vector of weight `μ` in `Y` and not in `X`
    obtain ⟨v, hv, hv'⟩ : ∃ v ∈ Y.toSubmodule ⊓ wt I ρ μ, v ∉ X.toSubmodule := by
      by_contra! h
      exact h1.not_ge (Submodule.finrank_mono fun v hv => ⟨h v hv, hv.2⟩)
    refine (Submodule.ne_bot_iff _).2 ⟨Submodule.Quotient.mk ⟨v, hYZ.le hv.1⟩, ⟨⟨⟨v, hYZ.le hv.1⟩, hv.1, rfl⟩, fun t ht => ?_⟩, fun h => hv' (mk_subquot_eq_zero.1 h)⟩
    exact congrArg (Submodule.mkQ (X.toSubmodule.comap Z.toSubmodule.subtype)) (Subtype.ext (hv.2 t ht) :
      (⟨ρ t v, Z.apply_mem_toSubmodule t (hYZ.le hv.1)⟩ : Z.toSubmodule) = torusPtChar I t ht (Multiplicative.ofAdd μ) • ⟨v, hYZ.le hv.1⟩)
  have hne2 : ¬ wt I (subquotRep X Z) μ ≤ pushSub X Z Y := by
    obtain ⟨v, hv, hv'⟩ : ∃ v ∈ Z.toSubmodule ⊓ wt I ρ μ, v ∉ Y.toSubmodule := by
      by_contra! h
      exact h2.not_ge (Submodule.finrank_mono fun v hv => ⟨h v hv, hv.2⟩)
    intro hle
    have h4 : (Submodule.Quotient.mk ⟨v, hv.1⟩ : Subquot X Z) ∈ pushSub X Z Y := hle fun t ht =>
      congrArg (Submodule.mkQ (X.toSubmodule.comap Z.toSubmodule.subtype)) (Subtype.ext (hv.2 t ht) :
        (⟨ρ t v, Z.apply_mem_toSubmodule t hv.1⟩ : Z.toSubmodule) = torusPtChar I t ht (Multiplicative.ofAdd μ) • ⟨v, hv.1⟩)
    have h5 : v ∈ pullSub X Z (pushSub X Z Y) (pushSub_stable X Z Y) := mem_pullSub.2 ⟨hv.1, h4⟩
    rw [pullSub_pushSub hXY.le hYZ.le] at h5
    exact hv' h5
  obtain ⟨N, hN, hc⟩ := exists_isCompl_of_isTop hred hT (isRational_subquot hρ X Z) hy htop (S := pushSub X Z Y) (fun N hN hle => by
      have h4 : pullSub X Z N hN ≤ Y := by
        rw [← pullSub_pushSub hXY.le hYZ.le]
        exact fun v hv => mem_pullSub.2 ⟨(mem_pullSub.1 hv).1, hle (mem_pullSub.1 hv).2⟩
      rcases hXY.eq_or_eq (le_pullSub hXZ N hN) h4 with h5 | h5
      · exact .inl (pullSub_injective (hN' := fun g w hw => by rw [Submodule.mem_bot] at hw ⊢; rw [hw, map_zero]) (h5.trans (pullSub_bot hXZ _).symm))
      · exact .inr (hpull N hN h5)) (pushSub_stable X Z Y) (fun N hN hle => by
      have h4 : Y ≤ pullSub X Z N hN := by
        rw [← pullSub_pushSub hXY.le hYZ.le]
        exact fun v hv => mem_pullSub.2 ⟨(mem_pullSub.1 hv).1, hle (mem_pullSub.1 hv).2⟩
      rcases hYZ.eq_or_eq h4 (pullSub_le N hN) with h5 | h5
      · exact .inl (hpull N hN h5)
      · exact .inr (pullSub_injective (hN' := fun _ _ _ => trivial) (h5.trans (pullSub_top _).symm))) hne1 hne2
  obtain ⟨N', h4, h5⟩ := exists_compl_of_isCompl hXY.le hYZ.le hN hc
  have h6 : X ⋖ N' := by
    rw [← h4]
    refine inf_covBy_of_covBy_sup_left ?_
    rw [h5]; exact hYZ
  rw [← h5]
  exact (compl_of_covBy hXY).sup hXY.le h6.le (compl_of_covBy h6)

include hT in
/-- The highest weight of `Y / X`. -/
theorem exists_top_of_lt [FiniteDimensional k V] (hρ : IsRational ρ) {y : CocharLattice k I} (hy : Separates hT ρ y) {X Y : Subrepresentation ρ} (h : X < Y) :
    ∃ μ : CharLattice k I, mult μ X < mult μ Y ∧ ∀ ν, mult ν X < mult ν Y → ν ≠ μ → y ν < y μ := by
  have hsub : {μ : CharLattice k I | mult μ X < mult μ Y} ⊆ {μ | wt I ρ μ ≠ ⊥} := fun μ hμ h0 => by
    have h1 : mult μ Y ≤ 0 := by
      rw [mult, h0, inf_bot_eq, finrank_bot]
    exact absurd (lt_of_lt_of_le hμ h1) (Nat.not_lt_zero _)
  obtain ⟨μ, hμ, hmax⟩ := ((finite_weights hT ρ).subset hsub).exists_maximalFor (fun μ => y μ) _ (exists_mult_lt hT hρ h)
  refine ⟨μ, hμ, fun ν hν hne => lt_of_le_of_ne ?_ fun h => hne (hy.2 ν μ (hsub hν) (hsub hμ) h)⟩
  by_contra h
  exact h (hmax hν (not_le.1 h).le)

include hred hT in
/-- An extension of simple subquotients with the same weight multiplicities splits. -/
theorem compl_of_mult [FiniteDimensional k V] (hρ : IsRational ρ) {X Y Z : Subrepresentation ρ} (hXY : X ⋖ Y) (hYZ : Y ⋖ Z)
    (h : ∀ μ : CharLattice k I, mult μ Z + mult μ X = 2 * mult μ Y) : Compl X Z := by
  obtain ⟨y, hy⟩ := exists_separates hT ρ
  obtain ⟨μ, h1, h2⟩ := exists_top_of_lt hT hρ hy hXY.lt
  exact compl_of_top hred hT hρ hy.1 hXY hYZ h1 (by have := h μ; omega) fun ν hν hne => h2 ν (by have := h ν; omega) hne

include hred hT in
/-- A simple subquotient has a weight of multiplicity one. -/
theorem exists_mult_eq_add_one [FiniteDimensional k V] (hρ : IsRational ρ) {X Y : Subrepresentation ρ} (hXY : X ⋖ Y) :
    ∃ μ : CharLattice k I, mult μ Y = mult μ X + 1 := by
  obtain ⟨y, hy⟩ := exists_separates hT ρ
  obtain ⟨μ, h1, h2⟩ := exists_top_of_lt hT hρ hy hXY.lt
  have hw : ∀ ν, wt I (subquotRep X Y) ν ≠ ⊥ ↔ mult ν X < mult ν Y := fun ν => by
    have := finrank_wt_subquot hT hρ hXY.le ν
    rw [Ne, ← Submodule.finrank_eq_zero (R := k)]; omega
  have h3 := finrank_wt_eq_one_of_isTop hred hT (isRational_subquot hρ X Y) (simple_subquot hXY) hy.1 (μ := μ)
    ⟨(hw μ).2 h1, fun ν hν hne => h2 ν ((hw ν).1 hν) hne⟩
  have h4 := finrank_wt_subquot hT hρ hXY.le μ
  exact ⟨μ, by omega⟩

end GroupScheme
end AlgebraicGeometry
