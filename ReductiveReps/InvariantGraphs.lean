import AlgGroups.LinearAlgebra.Classical.OppositeScaling
import ReductiveReps.Weights.Equivariant

/-! # Invariant subspaces in a sum of two simple modules -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

variable {ρ : Representation k Γ W} {σ : Representation k Γ X}

lemma stable_vertical (ρ : Representation k Γ W) (σ : Representation k Γ X) :
    Stable (ρ.prod σ) (vertical k W X) := by
  intro g x hx
  change ρ g x.1 = 0
  rw [mem_vertical.mp hx, map_zero]

lemma stable_graph {f : W →ₗ[k] X} :
    Stable (ρ.prod σ) f.graph ↔ ∀ g x, f (ρ g x) = σ g (f x) := by
  constructor
  · intro h g x
    exact (h g (x, f x) rfl : σ g (f x) = f (ρ g x)).symm
  · intro h g z hz
    change σ g z.2 = f (ρ g z.1)
    rw [h, (LinearMap.mem_graph_iff f z).mp hz]

/-- The vertical line test for a stable proper nonzero submodule. -/
lemma vertical_or_graph (hr : NoSub ρ) (hs : NoSub σ)
    {U : Submodule k (W × X)} (hU : Stable (ρ.prod σ) U)
    (hne : U ≠ ⊥) (ht : U ≠ ⊤) :
    U = vertical k W X ∨ ∃ f : W →ₗ[k] X, U = f.graph ∧ ∀ g x, f (ρ g x) = σ g (f x) := by
  have him := hr (U.map (LinearMap.fst k W X)) (by
    rintro g _ ⟨z, hz, rfl⟩
    exact ⟨_, hU g z hz, rfl⟩)
  have hv := hs (U.comap (LinearMap.inr k W X)) (by
    intro g x hx
    change (0, σ g x) ∈ U
    rw [← (ρ g).map_zero]
    exact hU g (0, x) hx)
  rcases him with hm|hm
  · have hle : U ≤ vertical k W X := by
      intro x hx
      have hx' : x.1 ∈ U.map (LinearMap.fst k W X) := ⟨x, hx, rfl⟩
      rw [hm] at hx'
      exact hx'
    rcases hv with hv|hv
    · exfalso
      apply hne
      apply eq_bot_iff.mpr
      rintro ⟨x, y⟩ hxy
      have hx : x = 0 := hle hxy
      subst x
      have hy : y ∈ U.comap (LinearMap.inr k W X) := hxy
      rw [hv] at hy
      exact Prod.ext rfl hy
    · left
      refine le_antisymm hle ?_
      rintro ⟨x, y⟩ hx
      change x = 0 at hx
      subst x
      change y ∈ U.comap (LinearMap.inr k W X)
      rw [hv]
      exact mem_top
  · have surj : Function.Surjective (Prod.fst ∘ U.subtype) := by
      intro x
      obtain ⟨z, hz, hzx⟩ := (Submodule.mem_map.mp (show x ∈ U.map (LinearMap.fst k W X)
        by rw [hm]; exact mem_top))
      exact ⟨⟨z, hz⟩, hzx⟩
    rcases hv with hv|hv
    · have inj : Function.Injective (Prod.fst ∘ U.subtype) := by
        rintro ⟨⟨x,y⟩, hxy⟩ ⟨⟨x', y'⟩, hxy'⟩ hx
        change x = x' at hx
        subst x'
        have hy : y - y' ∈ U.comap (LinearMap.inr k W X) := by
          change (0, y - y') ∈ U
          simpa only [Prod.mk_sub_mk, sub_self] using U.sub_mem hxy hxy'
        rw [hv] at hy
        exact Subtype.ext (Prod.ext rfl (sub_eq_zero.mp hy))
      obtain ⟨f, hf⟩ := Submodule.exists_eq_graph (G := U) ⟨inj, surj⟩
      right
      exact ⟨f, hf, stable_graph.mp (hf ▸ hU)⟩
    · exfalso
      apply ht
      apply top_unique
      rintro ⟨x, y⟩ _
      obtain ⟨⟨⟨a, b⟩, hab⟩, hx⟩ := surj x
      change a = x at hx
      subst a
      have h : (0, y - b) ∈ U := by
        change y - b ∈ U.comap (LinearMap.inr k W X)
        rw [hv]
        exact mem_top
      simpa using U.add_mem h hab

lemma bijective_of_intertwine (hr : NoSub ρ) (hs : NoSub σ)
    {f : W →ₗ[k] X} (he : ∀ g x, f (ρ g x) = σ g (f x)) (hf : f ≠ 0) :
    Function.Bijective f := by
  refine ⟨LinearMap.ker_eq_bot.mp ?_, LinearMap.range_eq_top.mp ?_⟩
  · refine (hr _ ?_).resolve_right (fun h => hf (LinearMap.ker_eq_top.mp h))
    intro g x hx
    rw [LinearMap.mem_ker, he, LinearMap.mem_ker.mp hx, map_zero]
  · refine (hs _ ?_).resolve_left (fun h => hf (LinearMap.range_eq_bot.mp h))
    rintro g _ ⟨x, rfl⟩
    exact ⟨_, he g x⟩

lemma scalar_of_intertwine [FiniteDimensional k W] [IsAlgClosed k] (hr : NoSub ρ)
    {f : W →ₗ[k] W} (he : ∀ g x, f (ρ g x) = ρ g (f x)) :
    ∃ c : k, f = c • LinearMap.id := by
  apply exists_scalar hr
  intro g
  have h : ρ g * f = f * ρ g := LinearMap.ext fun x => (he g x).symm
  rw [h, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

lemma stable_slope (ρ : Representation k Γ W) (a : k) :
    Stable (ρ.prod ρ) (slope W a) := by
  apply stable_graph.mpr
  intro g x
  exact (map_smul (ρ g) a x).symm

lemma vertical_or_slope [FiniteDimensional k W] [IsAlgClosed k] (hr : NoSub ρ)
    {U : Submodule k (W × W)} (hU : Stable (ρ.prod ρ) U) (hne : U ≠ ⊥) (ht : U ≠ ⊤) :
    U = vertical k W W ∨ ∃ a : k, U = slope W a := by
  rcases vertical_or_graph hr hr hU hne ht with h|⟨f, hf, he⟩
  · exact Or.inl h
  · obtain ⟨a, rfl⟩ := scalar_of_intertwine hr he
    exact Or.inr ⟨a, hf⟩

end

end AlgebraicGeometry.GroupScheme.ClassicalGroups
