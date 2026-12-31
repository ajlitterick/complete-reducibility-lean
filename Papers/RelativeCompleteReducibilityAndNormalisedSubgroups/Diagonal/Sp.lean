import AlgGroups.Foundations.NormalForms
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Reduction

/-! # Symplectic specialisation of Example 3.10 -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

attribute [local instance] gaFinite gaDomain

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

open CategoryTheory WithConv
open scoped MonoidalCategory MonObj

variable [IsAlgClosed k] {d : ℕ}

open ClassicalForms

variable {D : ClassicalForm k W} (e : W ≃ₗ[k] (Fin d → k))

private def transvection {B : LinearMap.BilinForm k W} (h : B.IsAlt) (u : W) :
    Multiplicative k →* (W ≃ₗ[k] W) where
  toFun t := spTransvection h u t.toAdd
  map_one' := LinearEquiv.ext fun x => by simp [spTransvection_apply]
  map_mul' a b := LinearEquiv.ext fun x => by
    simp [spTransvection_apply, h.self_eq_zero, add_mul, add_smul, add_comm,
      add_left_comm]

omit [IsAlgClosed k] in
private lemma transvection_rational {B : LinearMap.BilinForm k W} (h : B.IsAlt) (u : W) :
    IsRational (linear ((transvection h u).comp (Ga.pointsEquiv k k).toMonoidHom)) := by
  intro f x
  refine ⟨algebraMap k _ (f x) + GaHopf.X k * algebraMap k _ (B u x * f u), ?_⟩
  intro g
  change f (spTransvection h u (g.ofConv (GaHopf.X k)) x) = _
  rw [spTransvection_apply, f.map_add, f.map_smul, smul_eq_mul, mul_assoc, map_add, map_mul,
    AlgHom.commutes, AlgHom.commutes]
  rfl

lemma symplectic_eq [FiniteDimensional k W] (ha : D.B.IsAlt) (hq : D.Q = 0)
    (hd : D.B.Nondegenerate) : classical D e = isometries D := by
  refine le_antisymm (classical_le _ _) ?_
  have hle : spTransvections ha ≤ classical D e := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨⟨u,c⟩,rfl⟩
    have hh := parameter_connected e (Ga.pointsEquiv k k) _ (transvection_rational ha u)
    have h : (transvection ha u).range ≤ isometries D := by
      rintro _ ⟨t,rfl⟩
      exact ⟨isometry_of_mem_spTransvections ha (spTransvection_mem ha u t.toAdd),
        fun x => by simp [hq]⟩
    exact (hh.ge.trans (component_mono e h)) ⟨Multiplicative.ofAdd c,rfl⟩
  exact fun g hg => hle (mem_closure_transvections_of_isometry ha hd.1 g hg.1)

lemma noSub_symplectic [FiniteDimensional k W]
    (ha : D.B.IsAlt) (hq : D.Q = 0) (hd : D.B.Nondegenerate) :
    NoSub (natural D e) := by
  intro U hu
  by_cases hb : U = ⊥
  · exact Or.inl hb
  right
  apply top_unique
  intro x _
  by_cases hx : x = 0
  · rw [hx]
    exact U.zero_mem
  obtain ⟨y,hy,hy'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨g,hg,hgy⟩ := exists_mem_spTransvections_eq ha hd.1 hy' hx
  have h : g ∈ isometries D :=
    ⟨isometry_of_mem_spTransvections ha hg, fun z => by simp [hq]⟩
  rw [← symplectic_eq e ha hq hd, ← natural_range] at h
  obtain ⟨p,rfl⟩ := h
  exact hgy ▸ hu p y hy

/-- The natural symplectic module supplies all the hypotheses of
the diagonal construction. -/
theorem symplectic_action [FiniteDimensional k W] [Nontrivial W]
    (ha : D.B.IsAlt) (hq : D.Q = 0) (hd : D.B.Nondegenerate) :
    SimpleAction D (natural D e) := by
  refine ⟨hd, natural_rational D e, natural_preserves D e, noSub_symplectic e ha hq hd, ?_⟩
  obtain ⟨x,y,hxy⟩ := pair_nonzero hd
  have hx : x ≠ 0 := by intro h; simp [h] at hxy
  have h : spTransvection ha x 1 ∈ isometries D :=
    ⟨isometry_of_mem_spTransvections ha (spTransvection_mem ha _ _), fun z => by simp [hq]⟩
  rw [← symplectic_eq e ha hq hd, ← natural_range] at h
  obtain ⟨p,hp⟩ := h
  refine ⟨p,y,?_⟩
  change action (natural D e) p y ≠ _
  rw [hp,spTransvection_apply,one_mul]
  exact fun he => (smul_ne_zero hxy hx) (add_eq_left.mp he)

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
