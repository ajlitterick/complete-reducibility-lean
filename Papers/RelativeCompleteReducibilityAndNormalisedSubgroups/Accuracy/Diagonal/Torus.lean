import ReductiveReps.SL2.SLComodule
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Reduction

/-! # Example 3.10(3), the centralising torus on a repeated second summand -/

open AlgebraicGeometry WithConv
open CategoryTheory
open scoped MonoidalCategory MonObj
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal.Boundary

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ] {d : ℕ}

local notation:max "ev" Z:max => Spec.mapMulEquiv (R := k) (S := Z) (T := k)

variable [IsAlgClosed k]

/-- Lift the linear torus used in the counterexample to the intrinsic group. -/
lemma lift_torus (D : ClassicalForm k X) (e : X ≃ₗ[k] (Fin d → k))
    (p : kˣ →* (X ≃ₗ[k] X))
    (hr : IsRational (linear (p.comp (Gm.pointsEquiv k k).toMonoidHom)))
    (hp : ∀ t, p t ∈ isometries D) :
    ∃ c : Cocharacter k (Spec[k] (classicalRing D e)),
      ∀ t, action (natural D e) (cocharEval c t) = p t := by
  obtain ⟨f,hf⟩ := coords_of_rational e hr
  obtain ⟨c,hc⟩ := exists_cocharacter f
  have hs (t : kˣ) : coord e (cocharEval c t) = p t := by
    have ht : Gm.pointsEquiv k k (toConv (GmHopf.evalUnit k t)) = t := by
      apply Units.ext
      change GmHopf.evalUnit k t (LaurentPolynomial.T 1) = _
      rw [GmHopf.evalUnit_T, zpow_one]
    rw [hc, hf, action_linear, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ht]
  have hh := cochar_factors e (c := c) (S := isometries D) fun t => by rw [hs]; exact hp t
  refine ⟨cocharRestrict (classicalIdeal D e) c hh, fun t => ?_⟩
  rw [natural_action, kPointsPullHom_cocharEval_cocharRestrict, hs]

variable (F : OddFrame k W)

/-- Identity on W₁, opposite scalings of the two null graphs in W₂. -/
def blockTorus : kˣ →* ((W × W × W) ≃ₗ[k] (W × W × W)) :=
  action ((Representation.trivial k kˣ W).prod (linear (torus F.e)))

omit [IsAlgClosed k] in
lemma blockTorus_apply (t : kˣ) (x : W × W × W) :
    blockTorus F t x = (x.1,torus F.e t x.2) := rfl

omit [IsAlgClosed k] in
private lemma blockTorus_rational :
    IsRational (linear ((blockTorus F).comp (Gm.pointsEquiv k k).toMonoidHom)) :=
  prod_rational (trivial_rational (W := W)) (torus_rational F.e)

omit [IsAlgClosed k] in
private lemma blockTorus_not_scalar [Nontrivial W] {t : kˣ} (ht : t ≠ 1) (a : k) :
    (blockTorus F t).toLinearMap ≠ a • LinearMap.id := by
  intro he
  obtain ⟨x,hx⟩ := exists_ne (0 : W)
  have ha : a = 1 := by
    apply smul_left_injective k hx
    change a • x = (1:k) • x
    rw [one_smul]
    exact (congrArg Prod.fst (LinearMap.congr_fun he (x,0))).symm
  apply ht
  apply torus_injective F.e
  rw [map_one]
  apply LinearEquiv.ext
  intro z
  rw [ha, one_smul] at he
  exact congrArg Prod.snd (LinearMap.congr_fun he (0,z))

variable {D : ClassicalForm k W} (hd : D.B.Nondegenerate)
  (h : SameKind D (orthSum hd hd (same D)))
  (e : (W × W × W) ≃ₗ[k] (Fin d → k)) (ρ : Representation k Γ W)

local notation "V" => orthSum hd (pair_nd hd hd) h
local notation "R" => classicalRing V e
local notation "σ" => ρ.prod (ρ.prod ρ)

omit [IsAlgClosed k] in
private lemma blockTorus_preserves [Nontrivial W] (t : kˣ) :
    blockTorus F t ∈ isometries V := by
  have hp := (F.splitPair hd).torus_mem t
  exact ⟨fun x y => congrArg (D.B x.1 y.1 + ·) (hp.1 x.2 y.2),
    fun x => congrArg (D.Q x.1 + ·) (hp.2 x.2)⟩

omit [IsAlgClosed k] in
private lemma blockTorus_commutes (t : kˣ) : blockTorus F t ∈ commutant σ :=
  mem_commutant.mpr fun g x =>
    Prod.ext rfl (mem_commutant.mp (F.torus_commutes ρ t) g x.2)

/-- The torus centralises the threefold diagonal. Its cocharacter defines
a proper parabolic since no nonidentity element of this torus is scalar. -/
theorem repeated_obstruction [Nontrivial W] [FiniteDimensional k W]
    (hs : NoSub (natural V e)) (h₂ : (2:k) ≠ 0) :
    ¬ IsGIrreducible k R (inside V e (action σ).range) ∧
      component e (centraliser V e σ) ≠ ⊥ := by
  obtain ⟨F⟩ := oddFrame W h₂
  have hp := blockTorus_preserves F hd h
  have hr := blockTorus_rational F
  obtain ⟨c,hc⟩ := lift_torus V e _ hr hp
  let t : kˣ := -1
  have ht : t ≠ 1 := by
    intro he
    have h : (-1:k) = 1 := congrArg Units.val he
    exact h₂ (by rw [← one_add_one_eq_two]; exact neg_eq_iff_add_eq_zero.mp h)
  constructor
  · intro hirr
    have hl : inside V e (action σ).range ≤ dynamicLevi k R c := by
      rintro _ ⟨p,hp,rfl⟩
      have hm : action (natural V e) p ∈ (action σ).range := by
        rw [natural_action]
        exact hp
      change (ev R) p ∈ _
      rw [mem_dynamicLevi_mapMulEquiv_iff, mem_leviSubgroup_iff_commute]
      intro u
      apply kPointsPullHom_mk_injective (classicalIdeal V e)
      apply (coord e).injective
      rw [← natural_action, ← natural_action, map_mul, map_mul, hc]
      exact (blockTorus_commutes F ρ u _ hm).symm
    have he := dynamicLevi_eq_top_of_dynamicParabolic_eq_top (reductive_natural V e hs) c
      (hirr c (hl.trans (dynamicLevi_le_dynamicParabolic k R c)))
    have hm : blockTorus F t ∈ commutant (natural V e) := by
      rintro _ ⟨p,rfl⟩
      have hh : (ev R) p ∈ dynamicLevi k R c := by rw [he]; exact Subgroup.mem_top _
      rw [mem_dynamicLevi_mapMulEquiv_iff, mem_leviSubgroup_iff_commute] at hh
      rw [← hc, ← map_mul, ← map_mul, hh t]
    obtain ⟨a,ha⟩ := scalar_of_intertwine hs (f := (blockTorus F t).toLinearMap)
      (mem_commutant.mp hm)
    exact blockTorus_not_scalar F ht a ha
  · have hh := parameter_connected e (Gm.pointsEquiv k k) (blockTorus F) hr
    have hle : (blockTorus F).range ≤ centraliser V e σ := by
      rintro _ ⟨u,rfl⟩
      exact ⟨blockTorus_commutes F ρ u,(natural_range V e).le ⟨_,hc u⟩⟩
    have hm := (hh.ge.trans (component_mono e hle)) (show blockTorus F t ∈ _ from ⟨t,rfl⟩)
    intro hb
    rw [hb,Subgroup.mem_bot] at hm
    exact blockTorus_not_scalar F ht 1 (by rw [hm,one_smul]; rfl)

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal.Boundary
