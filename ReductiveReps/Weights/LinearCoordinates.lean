import AlgGroups.Structure.MatrixGroup.LinearPoints
import AlgGroups.Structure.Radical.UnipotentRadicalParabolic
import ReductiveReps.Weights.Linearise

/-! # Rational representations in chosen linear coordinates -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

open CategoryTheory WithConv
open scoped MonoidalCategory MonObj

variable [IsAlgClosed k] {d : ℕ}

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation "L" => GLHopf k (Fin d)

variable (e : W ≃ₗ[k] (Fin d → k))

variable {A : Type u} [CommRing A] [HopfAlgebra k A]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) W}
  {σ : Representation k (WithConv (A →ₐ[k] k)) X}

omit [IsAlgClosed k] in
lemma trivial_rational : IsRational (Representation.trivial k (Pt A) W) := by
  intro f v
  exact ⟨algebraMap k A (f v), fun g => (g.ofConv.commutes (f v)).symm⟩

omit [IsAlgClosed k] in
lemma prod_rational (hr : IsRational ρ) (hs : IsRational σ) : IsRational (ρ.prod σ) := by
  intro f v
  obtain ⟨a,ha⟩ := hr (f.comp (LinearMap.inl k W X)) v.1
  obtain ⟨b,hb⟩ := hs (f.comp (LinearMap.inr k W X)) v.2
  refine ⟨a+b, fun g => ?_⟩
  rw [map_add, ← ha, ← hb, LinearMap.comp_apply, LinearMap.comp_apply, ← f.map_add]
  simp

omit [IsAlgClosed k] in
lemma transport_rational (e : W ≃ₗ[k] X) (hr : IsRational ρ) : IsRational (transport e ρ) :=
  hr.of_surjective e.toLinearMap e.surjective fun g x => by simp

omit [IsAlgClosed k] in
lemma rebase_rational {A : Type u} [CommRing A] [HopfAlgebra k A]
    (a : W ≃ₗ[k] X) (p : Pt A →* (W ≃ₗ[k] W)) (hp : IsRational (linear p)) :
    IsRational (linear ((rebase a).toMonoidHom.comp p)) :=
  transport_rational a hp

lemma coord_std (g : Pt L) (x : W) :
    coord e g x = e.symm (stdRep (BialgHom.id k L) g (e x)) := by
  rw [stdRep_eq_mulVec]
  rfl

lemma coord_pull {A : Type u} [CommRing A] [HopfAlgebra k A] (f : L →ₐc[k] A)
    (g : Pt A) (x : W) : coord e (pull f g) x = e.symm (stdRep f g (e x)) := by
  rw [coord_std, stdRep_id_pull]

variable [Algebra.FiniteType k A] [IsDomain A]

lemma coords_of_rational (hρ : IsRational ρ) :
    ∃ f : L →ₐc[k] A, ∀ g, coord e (pull f g) = action ρ g := by
  obtain ⟨f,hf⟩ := exists_glHopf hρ (Module.Basis.ofEquivFun e)
  rw [Module.Basis.equivFun_ofEquivFun] at hf
  exact ⟨f,fun g => LinearEquiv.ext fun x => by rw [coord_pull, ← hf, e.symm_apply_apply]; rfl⟩

/-- A connected group acting rationally in a linear subgroup lands in
the identity component of that subgroup's Zariski closure. -/
lemma rational_le_component (hρ : IsRational ρ) {S : Subgroup (W ≃ₗ[k] W)}
    (h : ∀ g, action ρ g ∈ S) : (action ρ).range ≤ component e S := by
  obtain ⟨f,hf⟩ := coords_of_rational e hρ
  let P := RingHom.ker f.toAlgHom.toRingHom
  have _ : P.IsPrime := RingHom.ker_isPrime _
  have hp : closureIdentityIdeal (points e S) ≤ P := by
    apply closureIdentityIdeal_le
    · intro a ha
      change f a = 0
      apply eq_zero_of_forall_ofConv (k := k)
      intro g
      exact (mem_vanishingIdeal_iff k L (points e S) a).mp ha (pull f g) (by
        change coord e (pull f g) ∈ S
        rw [hf]
        exact h g)
    · intro a ha
      have he := congrArg (fun p : Pt L => p.ofConv a) (map_one (pull f))
      rw [← he]
      change (1 : Pt A).ofConv (f a) = 0
      rw [show f a = 0 from ha, map_zero]
  rintro _ ⟨g,rfl⟩
  refine ⟨pull f g, ?_,hf g⟩
  apply (mem_killSubgroup_iff _ _).mpr
  intro a ha
  change g.ofConv (f a) = 0
  rw [show f a = 0 from hp ha, map_zero]

lemma points_of_rational (hρ : IsRational ρ) :
    ∃ f : L →ₐc[k] A, points e (action ρ).range = (pull f).range := by
  obtain ⟨f,hf⟩ := coords_of_rational e hρ
  refine ⟨f, ?_⟩
  ext x
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g, (coord e).injective ((hf g).trans hg)⟩
  · rintro ⟨g,rfl⟩
    exact ⟨g,(hf g).symm⟩

lemma rational_closed (hρ : IsRational ρ) : IsZariskiClosedPoints (points e (action ρ).range) := by
  obtain ⟨f,hf⟩ := points_of_rational e hρ
  rw [hf]
  intro g hg
  apply exists_kPointsPullHom_eq_of_killsIdeal_ker f
  intro a ha
  apply hg
  rw [mem_vanishingIdeal_iff]
  rintro _ ⟨x,rfl⟩
  change x.ofConv (f a) = 0
  rw [show f a = 0 from ha,map_zero]

lemma rational_component (hρ : IsRational ρ) :
    component e (action ρ).range = (action ρ).range := by
  refine le_antisymm ?_ (rational_le_component e hρ fun g => ⟨g,rfl⟩)
  rintro _ ⟨p,hp,rfl⟩
  exact mem_of_mem_killSubgroup_closureIdentityIdeal (rational_closed e hρ) hp

lemma parameter_connected (a : Pt A ≃* Γ) (p : Γ →* (W ≃ₗ[k] W))
    (h : IsRational (linear (p.comp a.toMonoidHom))) : component e p.range = p.range := by
  have he := rational_component e h
  rwa [action_linear, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr a.surjective,
    Subgroup.map_top] at he

local instance gaFinite : Algebra.FiniteType k (GaHopf k) := by
  change Algebra.FiniteType k (Polynomial k)
  infer_instance

local instance gaDomain : IsDomain (GaHopf k) := by
  change IsDomain (Polynomial k)
  infer_instance

lemma component_bot : component e ⊥ = ⊥ := by
  let ρ := Representation.trivial k (Pt (GaHopf k)) W
  have h := rational_component e (show IsRational ρ from trivial_rational)
  have hr : (action ρ).range = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨g,rfl⟩
    exact Subgroup.mem_bot.mpr (LinearEquiv.ext fun _ => rfl)
  rwa [hr] at h

lemma component_of_cover {S T : Subgroup (W ≃ₗ[k] W)} (hle : S ≤ T)
    {Z : Set (W ≃ₗ[k] W)} (hz : Z.Finite) (hc : ∀ f ∈ T, ∃ s ∈ Z, s⁻¹ * f ∈ S) :
    component e T = component e S := by
  classical
  let F := (hz.image (coord e).symm).toFinset
  have he : closureIdentityIdeal (points e T) = closureIdentityIdeal (points e S) := by
    apply closureIdentityIdeal_eq_of_finset_cover (fun _ h => hle h) F
    intro g hg
    obtain ⟨s,hs,he⟩ := hc (coord e g) hg
    refine ⟨(coord e).symm s, by rw [Set.Finite.mem_toFinset]; exact ⟨s,hs,rfl⟩,?_⟩
    change coord e (_⁻¹ * g) ∈ S
    rwa [map_mul,map_inv,MulEquiv.apply_symm_apply]
  ext g
  rw [mem_component, mem_component, mem_killSubgroup_iff, mem_killSubgroup_iff, he]

lemma component_of_finite {S : Subgroup (W ≃ₗ[k] W)} (hs : S.carrier.Finite) :
    component e S = ⊥ :=
  (component_of_cover e bot_le hs fun f hf => ⟨f,hf,by simp⟩).trans (component_bot e)

end

end AlgebraicGeometry.GroupScheme.ClassicalGroups
