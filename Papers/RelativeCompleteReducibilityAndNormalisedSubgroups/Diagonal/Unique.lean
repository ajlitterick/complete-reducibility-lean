import AlgGroups.Structure.Dynamic.ReductiveIntersection
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Parabolic

/-! # The unique proper parabolic and exclusion of all proper Levis -/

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

local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation "L" => GLHopf k (Fin d)

variable (D : ClassicalForm k W) (e : W ≃ₗ[k] (Fin d → k))
local notation "I" => classicalIdeal D e
local notation "R" => classicalRing D e
abbrev ClassicalPoints := Points (Spec[k] R) (baseSpec k)

/-- Intrinsic stabiliser of a subspace. -/
def stabiliser (U : Submodule k W) : Subgroup (ClassicalPoints D e) :=
  («GL».flagStab {Submodule.orderIsoMapComap e U}).comap (incl D e)

variable {ρ : Representation k Γ W} {U : Submodule k W}

lemma stabiliser_iff (hρ : (action ρ).range ≤ classical D e) :
    inside D e (action ρ).range ≤ stabiliser D e U ↔ Stable ρ U := by
  rw [stabiliser, ← Subgroup.map_le_iff_le_comap, incl_inside D e _ hρ,
    ← «GL».stable_iff, ← stable_one_iff e ρ U]
  simp [«GL».Stable, imageGL]

lemma parabolic_unique (hρ : (action ρ).range ≤ classical D e)
    (ho : D.B.orthogonal U = U) (hu : ∀ Z, D.Null Z → Stable ρ Z → Z ≠ ⊥ → Z = U)
    {P : Subgroup (ClassicalPoints D e)} (hp : IsRParabolic k R P)
    (hP : inside D e (action ρ).range ≤ P) (hne : P ≠ ⊤) :
    P = stabiliser D e U := by
  obtain ⟨c,rfl⟩ := hp
  let d := cocharPush (mkH I) c
  have h (Y) (hy : Y ∈ «GL».steps (dynamicParabolic k _ d)) :
      Y = Submodule.orderIsoMapComap e U := by
    obtain ⟨Z,hz,hs,hn,hm⟩ := step_pair D e hρ hP hy
    simpa [hu Z hz hs hn,ho] using hm
  have he : «GL».steps (dynamicParabolic k _ d) = {Submodule.orderIsoMapComap e U} := by
    obtain ⟨Y,hy⟩ := nonempty_steps D e hne
    exact Set.eq_singleton_iff_unique_mem.mpr ⟨(h Y hy) ▸ hy, h⟩
  have hs := «GL».flagStab_steps (show IsRParabolic k L (dynamicParabolic k L d) from ⟨d,rfl⟩)
  rw [he] at hs
  rw [parabolic_eq, stabiliser, hs]

lemma proper_stabiliser (hρ : (action ρ).range ≤ classical D e)
    (ho : D.B.orthogonal U = U) (hu : ∀ Z, D.Null Z → Stable ρ Z → Z ≠ ⊥ → Z = U)
    (hcr : ¬ ClassicalCR D e (action ρ).range) :
    IsRParabolic k R (stabiliser D e U) ∧ stabiliser D e U ≠ ⊤ := by
  by_contra h
  apply hcr
  intro c hc
  by_cases ht : dynamicParabolic k R c = ⊤
  · rw [ht]
    exact ⟨⊤,top_isRLeviOf_top _ _,le_top⟩
  have he := parabolic_unique D e hρ ho hu ⟨c,rfl⟩ hc ht
  exact (h ⟨⟨c,he.symm⟩,he ▸ ht⟩).elim

/-- If a non-completely reducible group lies in a unique proper
parabolic, it lies in no proper Levi subgroup. -/
theorem no_proper_levi (hr : ClassicalReductive D e) (hρ : (action ρ).range ≤ classical D e)
    (ho : D.B.orthogonal U = U) (hu : ∀ Z, D.Null Z → Stable ρ Z → Z ≠ ⊥ → Z = U)
    (hcr : ¬ ClassicalCR D e (action ρ).range)
    {M : Subgroup (ClassicalPoints D e)} (hm : IsRLevi k R M) (hM : inside D e (action ρ).range ≤ M) :
    M = ⊤ := by
  obtain ⟨c,rfl⟩ := hm
  by_contra h
  have hp := hM.trans (dynamicLevi_le_dynamicParabolic k R c)
  have ht := mt (dynamicLevi_eq_top_of_dynamicParabolic_eq_top hr c) h
  have he := parabolic_unique D e hρ ho hu ⟨c,rfl⟩ hp ht
  apply hcr
  intro a ha
  by_cases ht' : dynamicParabolic k R a = ⊤
  · rw [ht']
    exact ⟨⊤,top_isRLeviOf_top _ _,le_top⟩
  exact ⟨_,⟨c,(parabolic_unique D e hρ ho hu ⟨a,rfl⟩ ha ht').trans he.symm,rfl⟩,hM⟩

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
