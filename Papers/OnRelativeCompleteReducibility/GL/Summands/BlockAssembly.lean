import Papers.OnRelativeCompleteReducibility.GL.Summands.IndependentBlocks

/-! # Assembling point actions and parabolic membership on direct sums -/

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

variable [DecidableEq α] (hv : DirectSum.IsInternal V)
include hv

omit [IsAlgClosed k] in
lemma active_blocks : ∃ s : Finset α, ∀ i ∉ s, V i = ⊥ := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hv
  have hf := Submodule.finite_ne_bot_of_iSupIndep hv.1
  exact ⟨hf.toFinset, fun i hi => by simpa using hi⟩

omit [IsAlgClosed k] in
lemma sum_blockProjections (s : Finset α) (hs : ∀ i ∉ s, V i = ⊥) (v : Fin d → k) :
    ∑ i ∈ s, (V i).projection (others V i) (compl_others hv i) v = v := by
  have hm : v ∈ ⨆ i, V i := hv.submodule_iSup_eq_top.symm ▸ mem_top
  refine Submodule.iSup_induction V hm (motive := fun w =>
    ∑ i ∈ s, (V i).projection (others V i) (compl_others hv i) w = w) ?_ (by simp) ?_
  · intro i w hw
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single_of_mem i hi, projection_apply_of_mem_left _ hw]
      intro j _ hj
      exact projection_apply_of_mem_right _ (le_others hj.symm hw)
    · rw [hs i hi, mem_bot] at hw
      simp [hw]
  · intro u w hu hw
    simp only [map_add, Finset.sum_add_distrib, hu, hw]

omit [IsAlgClosed k] in
lemma IndependentBlocks.assemble (h : IndependentBlocks K L V)
    (f : α → Pt k (Fin d)) (hf : ∀ i, f i ∈ (L i).pointsSubgroup (baseSpec k)) :
    ∃ u ∈ K.pointsSubgroup (baseSpec k), ∀ i, ∀ v ∈ V i, act u v = act (f i) v := by
  obtain ⟨s, hs⟩ := active_blocks hv
  have aux (r : Finset α) : ∃ u ∈ K.pointsSubgroup (baseSpec k),
      ∀ i, ∀ v ∈ V i, act u v = if i ∈ r then act (f i) v else v := by
    induction r using Finset.induction_on with
    | empty => exact ⟨1, (K.pointsSubgroup _).one_mem, by simp⟩
    | @insert i r hi ih =>
      obtain ⟨u, hu, he⟩ := ih
      refine ⟨f i * u, (K.pointsSubgroup _).mul_mem (h.sub i (hf i)) hu, ?_⟩
      intro j v hv'
      rw [map_mul, mul_apply_eq_comp, he _ v hv']
      simp only [Finset.mem_insert]
      by_cases heq : j = i
      · subst j; simp [hi]
      · have hm : act (f j) v ∈ V j := (h.supported _ _ (hf j)).preserves v hv'
        have hb := (h.supported _ _ (hf i)).1
        simp only [heq, false_or]
        split
        · exact hb _ (le_others heq hm)
        · exact hb _ (le_others heq hv')
  obtain ⟨u, hu, he⟩ := aux s
  refine ⟨u, hu, fun i v hv' => ?_⟩
  by_cases hi : i ∈ s
  · rw [he _ _ hv', ite_eq_left hi]
  · rw [hs i hi, mem_bot] at hv'
    simp [hv']

variable {b : α → Cocharacter k (Spec[k] (GLHopf k (Fin d)))}
  {f : α → Pt k (Fin d)}

/-- If the projected actions admit limits, so does the combined point.
This only needs agreement on each summand, leaving the other components
of the point witnesses unrestricted. -/
lemma parabolic_of_blocks
    (hc : ∀ i t, RestrictsBlock (V i) (others V i) (atUnit c t) (atUnit (b i) t))
    (hx : ∀ i, ∀ v ∈ V i, act x v ∈ V i)
    (he : ∀ i, ∀ v ∈ V i, act x v = act (f i) v)
    (hf : ∀ i, f i ∈ dynamicParabolic k _ (b i)) :
    x ∈ dynamicParabolic k _ c := by
  apply mem_parabolic_iff_weightTail.mpr
  intro m v hvm
  obtain ⟨s, hs⟩ := active_blocks hv
  rw [← sum_blockProjections hv s hs v, map_sum]
  apply sum_mem
  intro i _
  have hi := compl_others hv i
  let p := (V i).projection (others V i) hi
  have hm : p v ∈ V i := projection_apply_mem hi v
  have h1 : p v ∈ weightTail (atUnit (b i)) m :=
    map_weightTail p (fun t => (hc i t).intertwine hi) m hvm
  have h2 := mem_parabolic_iff_weightTail.mp (hf i) m _ h1
  rw [← he i _ hm] at h2
  have h3 : p (act x (p v)) ∈ weightTail (atUnit c) m :=
    map_weightTail p (fun t => (hc i t).intertwine' hi) m h2
  change act x (p v) ∈ _
  rwa [show p (act x (p v)) = act x (p v) from
    projection_apply_of_mem_left hi (hx i _ hm)] at h3

lemma levi_of_blocks
    (hc : ∀ i t, RestrictsBlock (V i) (others V i) (atUnit c t) (atUnit (b i) t))
    (hx : ∀ i, ∀ v ∈ V i, act x v ∈ V i)
    (he : ∀ i, ∀ v ∈ V i, act x v = act (f i) v)
    (hf : ∀ i, f i ∈ dynamicLevi k _ (b i)) :
    x ∈ dynamicLevi k _ c := by
  rw [dynamicLevi_eq_centralizer, Subgroup.mem_centralizer_iff]
  rintro _ ⟨t, rfl⟩
  apply act.injective
  apply LinearEquiv.ext
  intro v
  have hm : v ∈ ⨆ i, V i := hv.submodule_iSup_eq_top.symm ▸ mem_top
  refine Submodule.iSup_induction V hm (motive := fun w =>
    act (atUnit c t * x) w = act (x * atUnit c t) w) ?_ (by simp) (fun u w hu hw => by rw [map_add, map_add, hu, hw])
  intro i w hw
  have hh := hf i
  rw [dynamicLevi_eq_centralizer, Subgroup.mem_centralizer_iff] at hh
  have ht := hh _ ⟨t, rfl⟩
  change atUnit (b i) t * f i = f i * atUnit (b i) t at ht
  change act (atUnit c t * x) w = act (x * atUnit c t) w
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ← (hc i t).agree _ (hx i w hw),
    he i w hw, he i _ ((hc i t).keep w hw), ← (hc i t).agree _ hw, ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, ← map_mul, ht, map_mul]

end AlgebraicGeometry.GroupScheme.«GL»
