/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Clifford
import ReductiveReps.Projection

/-!
# Semisimplicity and scalars

* `Representation.IsSemisimpleRepresentation.of_same_operators`: semisimplicity depends only on the set of operators.
* `Representation.IsSemisimpleRepresentation.of_injective`: a representation which embeds in a semisimple one is
  semisimple.
* `Representation.isSemisimpleRepresentation_of_scalars`: let `D ≤ G`, let `V` be a sum of `G`-invariant subspaces
  `E i`, and suppose that on each `E i` every element of `G` acts as a scalar times an element of `D`. If `V` is
  semisimple for `D` then it is semisimple for `G`.
-/

namespace Representation

variable {k G G' V V' : Type*} [Field k] [Group G] [Group G'] [AddCommGroup V] [Module k V]
  [AddCommGroup V'] [Module k V']

/-- Semisimplicity depends only on the set of operators. -/
theorem IsSemisimpleRepresentation.of_same_operators {ρ : Representation k G V} {ρ' : Representation k G' V}
    (h : ρ.IsSemisimpleRepresentation) (h1 : ∀ g, ∃ g', ρ' g' = ρ g) (h2 : ∀ g', ∃ g, ρ g = ρ' g') :
    ρ'.IsSemisimpleRepresentation := by
  refine isSemisimpleRepresentation_of_exists_projection fun E hE => ?_
  obtain ⟨π, a, b, c⟩ := h.exists_projection E fun g v hv => by
    obtain ⟨g', hg'⟩ := h1 g
    rw [← hg']; exact hE g' v hv
  refine ⟨π, a, b, fun g' v => ?_⟩
  obtain ⟨g, hg⟩ := h2 g'
  rw [← hg]; exact c g v

/-- A representation which embeds in a semisimple one is semisimple. -/
theorem IsSemisimpleRepresentation.of_injective {ρ : Representation k G V} {τ : Representation k G V'}
    (h : ρ.IsSemisimpleRepresentation) (e : V' →ₗ[k] V) (he : Function.Injective e)
    (heq : ∀ g v, ρ g (e v) = e (τ g v)) : τ.IsSemisimpleRepresentation := by
  refine isSemisimpleRepresentation_of_exists_projection fun E hE => ?_
  obtain ⟨π, a, b, c⟩ := h.exists_projection (E.map e) (by
    rintro g _ ⟨v, hv, rfl⟩
    exact ⟨τ g v, hE g v hv, (heq g v).symm⟩)
  obtain ⟨r, hr⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 he)
  have hr' : ∀ v, r (e v) = v := fun v => LinearMap.congr_fun hr v
  have key : ∀ v, e (r (π (e v))) = π (e v) := fun v => by
    obtain ⟨w, -, hw⟩ := a (e v)
    rw [← hw, hr']
  refine ⟨r ∘ₗ π ∘ₗ e, fun v => ?_, fun v hv => ?_, fun g v => he ?_⟩
  · obtain ⟨w, hw, hw'⟩ := a (e v)
    change r (π (e v)) ∈ E
    rw [← hw', hr']; exact hw
  · change r (π (e v)) = v
    rw [b _ ⟨v, hv, rfl⟩, hr']
  · change e (r (π (e (τ g v)))) = e (τ g (r (π (e v))))
    rw [key, ← heq, ← heq, key, c]

/-- Let `V` be a sum of `G`-invariant subspaces `E i` such that on each `E i` every element of `G` acts as a scalar
times an element of `D`. If `V` is semisimple for `D`, it is semisimple for `G`. -/
theorem isSemisimpleRepresentation_of_scalars [FiniteDimensional k V] {ρ : Representation k G V} {D : Subgroup G}
    (hD : (ρ.restrict D).IsSemisimpleRepresentation) {ι : Type*} (E : ι → Submodule k V)
    (hE : ∀ i g, ∀ v ∈ E i, ρ g v ∈ E i) (htop : ⨆ i, E i = ⊤)
    (hs : ∀ i g, ∃ c : k, ∃ d ∈ D, ∀ v ∈ E i, ρ g v = c • ρ d v) : ρ.IsSemisimpleRepresentation := by
  refine ⟨fun U => ?_⟩
  -- a maximal invariant subspace `F` which meets `U` trivially
  let 𝒮 : Set (Submodule k V) := {F | (∀ g, ∀ v ∈ F, ρ g v ∈ F) ∧ Disjoint U.toSubmodule F}
  obtain ⟨F, ⟨hF1, hF2⟩, hmax⟩ := WellFounded.has_min
    (wellFounded_gt : WellFounded ((· > ·) : Submodule k V → Submodule k V → Prop)) 𝒮
    ⟨⊥, fun g v hv => by rw [(Submodule.mem_bot k).1 hv, map_zero]; exact zero_mem _, disjoint_bot_right⟩
  have hsup : ∀ g, ∀ v ∈ U.toSubmodule ⊔ F, ρ g v ∈ U.toSubmodule ⊔ F := by
    intro g v hv
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    exact Submodule.add_mem_sup (U.apply_mem_toSubmodule g ha) (hF1 g b hb)
  have hall : ∀ i, E i ≤ U.toSubmodule ⊔ F := by
    intro i v hv
    obtain ⟨π, h1, h2, h3⟩ := hD.exists_projection (E i ⊓ (U.toSubmodule ⊔ F))
      fun d w hw => ⟨hE i d w hw.1, hsup d w hw.2⟩
    let C : Submodule k V := E i ⊓ LinearMap.ker π
    have hC : ∀ g, ∀ w ∈ C, ρ g w ∈ C := by
      intro g w hw
      refine ⟨hE i g w hw.1, ?_⟩
      obtain ⟨c, d, hd, hcd⟩ := hs i g
      change π (ρ g w) = 0
      rw [hcd w hw.1, map_smul]
      have := h3 ⟨d, hd⟩ w
      change π (ρ d w) = ρ d (π w) at this
      rw [this, LinearMap.mem_ker.1 hw.2, map_zero, smul_zero]
    have hdis : Disjoint (U.toSubmodule ⊔ F) C := by
      rw [Submodule.disjoint_def]
      intro w hw hwC
      rw [← h2 w ⟨hwC.1, hw⟩, LinearMap.mem_ker.1 hwC.2]
    have hFC : F ⊔ C ∈ 𝒮 := by
      refine ⟨fun g w hw => ?_, hF2.disjoint_sup_right_of_disjoint_sup_left hdis⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
      rw [map_add]
      exact Submodule.add_mem_sup (hF1 g a ha) (hC g b hb)
    have hCF : C ≤ F := by
      by_contra hne
      exact hmax _ hFC (lt_of_le_of_ne le_sup_left fun h => hne (h ▸ le_sup_right))
    have hv' : v - π v ∈ C := by
      refine ⟨sub_mem hv (h1 v).1, ?_⟩
      change π (v - π v) = 0
      rw [map_sub, h2 _ (h1 v), sub_self]
    have := add_mem ((le_sup_right : F ≤ U.toSubmodule ⊔ F) (hCF hv')) (h1 v).2
    rwa [sub_add_cancel] at this
  refine ⟨⟨F, fun g v hv => hF1 g v hv⟩, ?_⟩
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor <;> apply Subrepresentation.toSubmodule_injective
  · exact hF2.eq_bot
  · exact eq_top_iff.2 (htop ▸ iSup_le hall)

end Representation
