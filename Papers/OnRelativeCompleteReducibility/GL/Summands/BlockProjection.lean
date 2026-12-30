import Papers.OnRelativeCompleteReducibility.GL.Summands.WeightFiltration

/-! # Restricting a cocharacter to one invariant summand -/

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

open Submodule

/-- The second point is obtained by retaining the action on U and
replacing the action on the complementary Z by the identity. -/
structure RestrictsBlock (U Z : Submodule k (Fin d → k)) (x y : Pt k (Fin d)) : Prop where
  keep : ∀ v ∈ U, act x v ∈ U
  rest : ∀ v ∈ Z, act x v ∈ Z
  agree : ∀ v ∈ U, act y v = act x v
  fix : ∀ v ∈ Z, act y v = v

omit [IsAlgClosed k] in
lemma split_vector (hc : IsCompl U Z) (v : Fin d → k) :
    ∃ u ∈ U, ∃ z ∈ Z, u + z = v :=
  mem_sup.mp (show v ∈ U ⊔ Z by rw [hc.sup_eq_top]; exact mem_top)

namespace RestrictsBlock

omit [IsAlgClosed k] in
lemma intertwine (h : RestrictsBlock U Z x y) (hc : IsCompl U Z) (v : Fin d → k) :
    U.projection Z hc (act x v) = act y (U.projection Z hc v) := by
  obtain ⟨u, hu, z, hz, rfl⟩ := split_vector hc v
  rw [map_add, map_add, projection_apply_of_mem_left hc (h.keep u hu),
    projection_apply_of_mem_right hc (h.rest z hz), add_zero, map_add,
    projection_apply_of_mem_left hc hu, projection_apply_of_mem_right hc hz, add_zero,
    h.agree u hu]

omit [IsAlgClosed k] in
lemma intertwine' (h : RestrictsBlock U Z x y) (hc : IsCompl U Z) (v : Fin d → k) :
    U.projection Z hc (act y v) = act x (U.projection Z hc v) := by
  obtain ⟨u, hu, z, hz, rfl⟩ := split_vector hc v
  rw [map_add, h.agree u hu, h.fix z hz, map_add, projection_apply_of_mem_left hc (h.keep u hu),
    projection_apply_of_mem_right hc hz, add_zero, map_add, projection_apply_of_mem_left hc hu,
    projection_apply_of_mem_right hc hz, add_zero]

omit [IsAlgClosed k] in
lemma away (h : RestrictsBlock U Z x y) (hc : IsCompl U Z) (v : Fin d → k) :
    Z.projection U hc.symm (act y v) = Z.projection U hc.symm v := by
  obtain ⟨z, hz, u, hu, rfl⟩ := split_vector hc.symm v
  rw [map_add, h.agree u hu, h.fix z hz, map_add, projection_apply_of_mem_right hc.symm
    (h.keep u hu), map_add, projection_apply_of_mem_right hc.symm hu]

omit [IsAlgClosed k] in
lemma inv (h : RestrictsBlock U Z x y)
    (hu : ∀ v ∈ U, act x⁻¹ v ∈ U) (hz : ∀ v ∈ Z, act x⁻¹ v ∈ Z) :
    RestrictsBlock U Z x⁻¹ y⁻¹ := by
  refine ⟨hu, hz, fun v hv => (act y).injective ?_, fun v hv => (act y).injective ?_⟩
  · rw [h.agree _ (hu v hv)]
    simp only [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  · rw [h.fix v hv]
    simp only [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

omit [IsAlgClosed k] in
/-- Projection to one block preserves representability by a cocharacter.
No regularity or group law is assumed of the projected point functions. -/
lemma powerSpanning (hc : IsCompl U Z) (h : ∀ t, RestrictsBlock U Z (ρ t) (σ t))
    (hr : PowerSpanning ρ) : PowerSpanning σ := by
  let W := span k {v | ∃ m, PowerVector σ m v}
  have hu : U ≤ W := by
    have h1 : span k {v | ∃ m, PowerVector ρ m v} ≤ W.comap (U.projection Z hc) := by
      apply span_le.mpr
      rintro v ⟨m, hm⟩
      exact subset_span (show U.projection Z hc v ∈ {v | ∃ m, PowerVector σ m v} from
        ⟨m, hm.map _ (fun t => (h t).intertwine hc)⟩)
    intro v hv
    have : U.projection Z hc v ∈ W := h1 (hr (mem_top (x := v)))
    rwa [projection_apply_of_mem_left hc hv] at this
  have hz : Z ≤ W := by
    intro v hv
    refine subset_span ⟨0, fun t => ?_⟩
    rw [(h t).fix _ hv, zpow_zero, one_smul]
  exact hc.sup_eq_top.ge.trans (sup_le hu hz)

lemma project_cocharacter (hc : IsCompl U Z)
    (h : ∀ t, RestrictsBlock U Z (atUnit c t) (σ t)) :
    ∃ a : Cocharacter k (Spec[k] (GLHopf k (Fin d))), atUnit a = σ :=
  (powerSpanning hc h (powerSpanning_atUnit c)).realize

lemma parabolic (hc : IsCompl U Z)
    (h : ∀ t, RestrictsBlock U Z (atUnit c t) (atUnit a t))
    (hx : x ∈ dynamicParabolic k _ c) (hu : ∀ v ∈ U, act x v ∈ U)
    (hz : ∀ v ∈ Z, act x v ∈ Z) :
    x ∈ dynamicParabolic k _ a := by
  rw [mem_parabolic_iff_weightTail] at hx ⊢
  intro m v hv
  have h1 : U.projection Z hc v ∈ weightTail (atUnit c) m :=
    map_weightTail _ (fun t => (h t).intertwine' hc) m hv
  have h2 : U.projection Z hc (act x (U.projection Z hc v)) ∈ weightTail (atUnit a) m :=
    map_weightTail _ (fun t => (h t).intertwine hc) m (hx m _ h1)
  have h3 : act x (Z.projection U hc.symm v) ∈ weightTail (atUnit a) m := by
    refine map_weightTail (ρ := atUnit a) (σ := atUnit a)
      ((act x).toLinearMap.comp (Z.projection U hc.symm)) ?_ m hv
    intro t w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, (h t).away hc,
      (h t).fix _ (hz _ (projection_apply_mem hc.symm w))]
  rw [projection_apply_of_mem_left hc (hu _ (projection_apply_mem hc v))] at h2
  simpa only [← map_add, projection_add_projection_eq_self] using
    (weightTail (atUnit a) m).add_mem h2 h3

end RestrictsBlock
end AlgebraicGeometry.GroupScheme.«GL»
