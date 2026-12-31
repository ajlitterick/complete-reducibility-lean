import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Absolute

/-! # Intrinsic parabolics of a classical group and invariant flags -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

open CategoryTheory WithConv
open scoped MonoidalCategory MonObj

variable [IsAlgClosed k] {d : ℕ}

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation:max "ev" Z:max => Spec.mapMulEquiv (R := k) (S := Z) (T := k)
local notation "L" => GLHopf k (Fin d)

variable (D : ClassicalForm k W) (e : W ≃ₗ[k] (Fin d → k))
local notation "I" => classicalIdeal D e
local notation "R" => classicalRing D e

/-- The inclusion of the point group into the ambient GL. -/
def incl : Points (Spec[k] R) (baseSpec k) →* «GL».Pt k (Fin d) :=
  (ev L).toMonoidHom.comp ((inc I).comp (ev R).symm.toMonoidHom)

lemma incl_inside (H : Subgroup (W ≃ₗ[k] W)) (hh : H ≤ classical D e) :
    (inside D e H).map (incl D e) = (points e H).map (ev L).toMonoidHom := by
  have hle : points e H ≤ V I :=
    (show points e H ≤ points e (classical D e) from fun _ h => hh h).trans
      (points_classical D e).le
  have he : (incl D e).comp (ev R).toMonoidHom = (ev L).toMonoidHom.comp (inc I) := by
    ext x
    simp [incl]
  rw [inside, Subgroup.map_map, he, ← Subgroup.map_map, Subgroup.map_comap_eq,
    inc_range, inf_eq_right.mpr hle]

lemma parabolic_eq (c : Cocharacter k (Spec[k] R)) :
    dynamicParabolic k R c =
      (dynamicParabolic k L (cocharPush (mkH I) c)).comap (incl D e) := by
  ext x
  obtain ⟨a,rfl⟩ := (ev R).surjective x
  rw [Subgroup.mem_comap, show incl D e ((ev R) a) = (ev L) (inc I a) by simp [incl],
    mem_dynamicParabolic_mapMulEquiv_iff, mem_dynamicParabolic_mapMulEquiv_iff,
    kPointsPullHom_mem_parSubgroup_cocharPush_iff (mkH I) Ideal.Quotient.mk_surjective]

lemma levi_eq (c : Cocharacter k (Spec[k] R)) :
    dynamicLevi k R c = (dynamicLevi k L (cocharPush (mkH I) c)).comap (incl D e) := by
  ext x
  obtain ⟨a,rfl⟩ := (ev R).surjective x
  rw [Subgroup.mem_comap, show incl D e ((ev R) a) = (ev L) (inc I a) by simp [incl],
    mem_dynamicLevi_mapMulEquiv_iff, mem_dynamicLevi_mapMulEquiv_iff,
    kPointsPullHom_mem_leviSubgroup_cocharPush_iff (mkH I) Ideal.Quotient.mk_surjective]

lemma cochar_preserves (c : Cocharacter k (Spec[k] R)) :
    «GL».PreservesForm (pullback D e.symm) (cocharPush (mkH I) c) := by
  intro t
  apply (isometry_coord D e _).mpr
  rw [push_eval]
  rw [← natural_action]
  exact natural_preserves D e _

variable {ρ : Representation k Γ W}

lemma stable_steps (hρ : (action ρ).range ≤ classical D e) {c : Cocharacter k (Spec[k] R)}
    (h : inside D e (action ρ).range ≤ dynamicParabolic k R c) :
    «GL».Stable (imageGL e ρ) («GL».steps (dynamicParabolic k L (cocharPush (mkH I) c))) := by
  rw [parabolic_eq, ← Subgroup.map_le_iff_le_comap, incl_inside D e _ hρ] at h
  exact («GL».stable_steps_iff ⟨_,rfl⟩).mpr h

/-- Each step of a proper parabolic belongs to the pair consisting of
a stable nonzero null subspace and its orthogonal complement. -/
lemma step_pair (hρ : (action ρ).range ≤ classical D e) {c : Cocharacter k (Spec[k] R)}
    (h : inside D e (action ρ).range ≤ dynamicParabolic k R c)
    {Y : Submodule k (Fin d → k)}
    (hy : Y ∈ «GL».steps (dynamicParabolic k L (cocharPush (mkH I) c))) :
    ∃ U : Submodule k W, D.Null U ∧ Stable ρ U ∧ U ≠ ⊥ ∧
      Y ∈ ({Submodule.orderIsoMapComap e U,
        Submodule.orderIsoMapComap e (D.B.orthogonal U)} : Set _) := by
  obtain ⟨U, hu, hn, hm, hle⟩ := (cochar_preserves D e c).pair_at hy
  obtain ⟨U,rfl⟩ := (Submodule.orderIsoMapComap e).surjective U
  rw [orthogonal_transport] at hm
  exact ⟨U, null_transport.mp hu, (stable_one_iff e ρ U).mp
    (stable_steps D e hρ h _ (hle (.inl rfl))), fun h => hn (by simp [h]),hm⟩

lemma nonempty_steps {c : Cocharacter k (Spec[k] R)} (hp : dynamicParabolic k R c ≠ ⊤) :
    («GL».steps (dynamicParabolic k L (cocharPush (mkH I) c))).Nonempty := by
  apply («GL».steps_nonempty ⟨_,rfl⟩).mpr
  intro he
  apply hp
  rw [parabolic_eq, he, Subgroup.comap_top]

theorem irreducible_of_noNull (hρ : (action ρ).range ≤ classical D e) (hh : NoNull D ρ) :
    IsGIrreducible k R (inside D e (action ρ).range) := by
  intro c h
  by_contra hp
  obtain ⟨_,hy⟩ := nonempty_steps D e hp
  obtain ⟨U,hu,hs,hn,_⟩ := step_pair D e hρ h hy
  exact hn (hh U hu hs)

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
