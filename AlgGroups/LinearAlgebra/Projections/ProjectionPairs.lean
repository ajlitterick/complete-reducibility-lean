import AlgGroups.LinearAlgebra.Projections.ProjectionFit

/-! # Compatible projections from any class closed under complementary products -/

namespace Submodule

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {F D E B : Set (Submodule R V)} {f g : V →ₗ[R] V}
    {U W Y Z : Submodule R V}
    {C : Set (Module.End R V)}

/-- Existence of a retraction from V onto U in the class C. -/
def RetractsIn (U : Submodule R V) (C : Set (Module.End R V)) : Prop :=
  ∃ W, ∃ h : IsCompl U W, U.projection W h ∈ C

theorem retractsIn_iff_idempotent :
    U.RetractsIn C ↔ ∃ e ∈ C, IsIdempotentElem e ∧ LinearMap.range e = U := by
  constructor
  · rintro ⟨W,h,he⟩
    exact ⟨_,he,isIdempotentElem_projection h,range_projection h⟩
  rintro ⟨e,he,hi,rfl⟩
  refine ⟨_,LinearMap.IsIdempotentElem.isCompl hi,?_⟩
  rwa [← LinearMap.IsIdempotentElem.eq_projection hi]

/-- No closure under addition is needed. Prescribe compatible projections
on any subchain. The other projections can be chosen independently. -/
theorem compatible_projections (hf : F.Finite) (hc : IsChain (· ≤ ·) F)
    (hm : ∀ {a b}, a ∈ C → b ∈ C → a * b ∈ C) (hs : ∀ {a}, a ∈ C → 1 - a ∈ C)
    (hp : ∀ U ∈ F, U.RetractsIn C) (hd : D ⊆ F)
    {g : Submodule R V → Submodule R V} (hg : AntitoneOn g D)
    (he : ∀ U ∈ D, ∃ h : IsCompl U (g U), U.projection (g U) h ∈ C) :
    ∃ f : Submodule R V → Submodule R V, Antitone f ∧
      (∀ U ∈ F, ∃ h : IsCompl U (f U), U.projection (f U) h ∈ C) ∧ Set.EqOn f g D := by
  refine hf.antitone_pairs_extending hc (r := fun U W : Submodule R V =>
    ∃ h : IsCompl U W, U.projection W h ∈ C) (fun h => h.choose) ?_ ?_ hp hd hg he
  · rintro U W Y Z ⟨h,hp⟩ ⟨h',hq⟩ hl
    exact ⟨h.fit h' hl,by rw [projection_fit h h' hl]; exact hm hp hq⟩
  · rintro U W Y Z ⟨h,hp⟩ ⟨h',hq⟩ hl
    have h'' : IsCompl U ((W ⊔ Y) ⊓ Z) := (h.dual.fit h'.dual hl).ofDual
    refine ⟨h'',?_⟩
    rw [projection_eq_id_sub_projection h''.symm,projection_fit_dual h h' hl,
      projection_eq_id_sub_projection h',projection_eq_id_sub_projection h]
    exact hs (hm (hs hq) (hs hp))

lemma projection_commute_iff (h : IsCompl U W) (a : Module.End R V) :
    a * U.projection W h = U.projection W h * a ↔
      (∀ x ∈ U, a x ∈ U) ∧ (∀ x ∈ W, a x ∈ W) := by
  simp only [LinearMap.ext_iff,mul_apply_eq_comp]
  constructor
  · intro he
    constructor
    · intro x hx
      rw [← projection_eq_self_iff h,← he,projection_apply_of_mem_left h hx]
    intro x hx
    rw [← projection_apply_eq_zero_iff h,← he,projection_apply_of_mem_right h hx,map_zero]
  rintro ⟨hu,hw⟩ x
  have he := (projection_apply_eq_zero_iff h).mpr (hw _ (sub_projection_mem h x))
  rwa [map_sub,map_sub,projection_apply_of_mem_left h (hu _ (projection_apply_mem h x)),
    sub_eq_zero,eq_comm] at he

lemma projection_preserves_iff (h : IsCompl U W) :
    (∀ x ∈ Y, U.projection W h x ∈ Y) ↔ (Y ⊓ U) ⊔ (Y ⊓ W) = Y := by
  refine ⟨fun hp => le_antisymm (sup_le inf_le_left inf_le_left) ?_,?_⟩
  · intro x hx
    exact mem_sup.mpr ⟨_,⟨hp x hx,projection_apply_mem h x⟩,
      _,⟨Y.sub_mem hx (hp x hx),sub_projection_mem h x⟩,add_sub_cancel _ _⟩
  intro he x hx
  rw [← he] at hx
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp hx
  rw [map_add,projection_apply_of_mem_left h hy.2,projection_apply_of_mem_right h hz.2,add_zero]
  exact hy.1

end Submodule
