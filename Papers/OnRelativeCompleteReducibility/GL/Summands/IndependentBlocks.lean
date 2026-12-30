import Papers.OnRelativeCompleteReducibility.GL.Summands.BlockProjection
import Papers.OnRelativeCompleteReducibility.GL.Summands.CentralFactor

/-! # Independent acting factors on a direct sum -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] [IsAlgClosed k] {d : ℕ}
  {F D : Set (Submodule k (Fin d → k))} {U W : Submodule k (Fin d → k)}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}
  {H P Q : Subgroup (Pt k (Fin d))}

variable {c a : Cocharacter k (Spec[k] (GLHopf k (Fin d)))}
  {ρ σ : kˣ → Pt k (Fin d)} {x y : Pt k (Fin d)} {Z : Submodule k (Fin d → k)}

variable {α : Type*} {V : α → Submodule k (Fin d → k)}
  {L : α → ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}

open Submodule

/-- All summands other than i. -/
def others (V : α → Submodule k (Fin d → k)) (i : α) := ⨆ j, ⨆ (_ : j ≠ i), V j

omit [IsAlgClosed k] in
lemma le_others {i j : α} (h : j ≠ i) : V j ≤ others V i :=
  le_iSup_of_le j (le_iSup_of_le h le_rfl)

omit [IsAlgClosed k] in
lemma compl_others [DecidableEq α] (hv : DirectSum.IsInternal V) (i : α) :
    IsCompl (V i) (others V i) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hv
  obtain ⟨h, he⟩ := hv
  refine ⟨h i, codisjoint_iff.mpr (top_unique (he.ge.trans (iSup_le ?_)))⟩
  intro j
  by_cases hji : j = i
  · subst j; exact le_sup_left
  exact (le_others hji).trans le_sup_right

omit [IsAlgClosed k] in
lemma Stable.others_mem (hh : Stable H (Set.range V)) {x : Pt k (Fin d)} (hx : x ∈ H)
    (i : α) : ∀ v ∈ others V i, act x v ∈ others V i := by
  suffices others V i ≤ (others V i).comap (act x).toLinearMap from fun _ hv => this hv
  exact iSup_le fun j => iSup_le fun hj v hv =>
    le_others hj (hh _ (Set.mem_range_self j) x hx v hv)

omit [IsAlgClosed k] in
lemma BlockAction.preserves (h : BlockAction U Z x) : ∀ v ∈ U, act x v ∈ U := by
  intro v hv
  simpa only [sub_add_cancel] using U.add_mem (h.2 v) hv

/-- The pointwise product condition. Each Lᵢ is supported on its block,
lies in K, and supplies the i-th component of every element of K. -/
structure IndependentBlocks (K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d))))
    (L : α → ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d))))
    (V : α → Submodule k (Fin d → k)) : Prop where
  supported : ∀ i x, x ∈ (L i).pointsSubgroup (baseSpec k) → BlockAction (V i) (others V i) x
  sub : ∀ i, (L i).pointsSubgroup (baseSpec k) ≤ K.pointsSubgroup (baseSpec k)
  component : ∀ i x, x ∈ K.pointsSubgroup (baseSpec k) →
    ∃ y ∈ (L i).pointsSubgroup (baseSpec k), ∀ v ∈ V i, act y v = act x v

namespace IndependentBlocks

variable (h : IndependentBlocks K L V)
include h

omit [IsAlgClosed k] in
lemma stable : Stable (K.pointsSubgroup (baseSpec k)) (Set.range V) := by
  rintro _ ⟨i, rfl⟩ x hx v hv
  obtain ⟨y, hy, he⟩ := h.component i x hx
  rw [← he _ hv]
  exact (h.supported i _ hy).preserves v hv

omit [IsAlgClosed k] in
lemma restricts (i : α) (hx : x ∈ K.pointsSubgroup (baseSpec k)) :
    ∃ y ∈ (L i).pointsSubgroup (baseSpec k), RestrictsBlock (V i) (others V i) x y := by
  obtain ⟨y, hy, he⟩ := h.component i x hx
  exact ⟨y, hy, h.stable _ (Set.mem_range_self i) _ hx, h.stable.others_mem hx i, he,
    (h.supported _ _ hy).1⟩

variable [DecidableEq α] (hv : DirectSum.IsInternal V)
include hv

lemma project (i : α) (b : Cocharacter k K.carrier) :
    ∃ a : Cocharacter k (L i).carrier, ∀ t, RestrictsBlock (V i) (others V i)
      (atUnit (K.cocharacter k b) t) (atUnit ((L i).cocharacter k a) t) := by
  choose f hf he using fun t => h.restricts i (mapMulEquiv_cocharEval_mem K b t)
  obtain ⟨a, ha⟩ := RestrictsBlock.project_cocharacter (c := K.cocharacter k b) (σ := f)
    (compl_others hv i) he
  obtain ⟨a', ha'⟩ := (L i).exists_cocharacter_of_eval_mem a fun t =>
    show atUnit a t ∈ _ by rw [ha]; exact hf t
  exact ⟨a', by rw [ha', ha]; exact he⟩

lemma relativeCR_factor (hr : IsRelativelyGCompletelyReducible k _ K H) (i : α) :
    IsRelativelyGCompletelyReducible k _ (L i) H := by
  apply hr.central_factor (glHopf_isReductive k d) (h.sub i)
  intro u hu
  obtain ⟨v, hv', he⟩ := h.restricts i hu
  refine ⟨v, hv', Subgroup.mem_centralizer_iff.mpr fun x hx => ?_⟩
  have hb := h.supported i _ hx
  have hi := h.stable.others_mem ((K.pointsSubgroup _).inv_mem hu) i
  have hu' (z) (hz : z ∈ V i) : act (u⁻¹ * v) z = z := by
    rw [map_mul, mul_apply_eq_comp, he.agree z hz, ← mul_apply_eq_comp, ← map_mul,
      inv_mul_cancel, map_one, one_apply_eq_self]
  apply act.injective
  apply LinearEquiv.ext
  intro w
  obtain ⟨a, ha, b, hb', rfl⟩ := split_vector (compl_others hv i) w
  have hm : act (u⁻¹ * v) b ∈ others V i := by
    rw [map_mul, mul_apply_eq_comp, he.fix b hb']
    exact hi _ hb'
  rw [map_add, map_add, map_mul act x, map_mul act _ x]
  simp only [mul_apply_eq_comp, hu' _ ha, hu' _ (hb.preserves a ha), hb.1 _ hb', hb.1 _ hm]

end IndependentBlocks
end AlgebraicGeometry.GroupScheme.«GL»
