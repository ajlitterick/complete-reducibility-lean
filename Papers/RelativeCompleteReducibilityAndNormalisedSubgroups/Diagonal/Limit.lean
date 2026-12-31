import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Cocharacter

/-! # The action of the actual Levi projection on the first summand -/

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

variable {A : ClassicalForm k X} {a : (W × W) ≃ₗ[k] X}
  {e : X ≃ₗ[k] (Fin d → k)}
  {c : Cocharacter k (Spec[k] (classicalRing A e))}

local notation "R" => classicalRing A e

private lemma limit_constant {g : parSubgroup k k c} (b : R)
    (he : ∀ t, (cocharEval c t * g.val * (cocharEval c t)⁻¹).ofConv b = g.val.ofConv b) :
    (limitMapPoints c g).ofConv b = g.val.ofConv b := by
  rw [limitMapPoints_ofConv_apply, ← orbitHom_coeff]
  have hb : (orbitHom k k c g.val).ofConv b = AddMonoidAlgebra.single 0 (g.val.ofConv b) := by
    rw [← sub_eq_zero]
    apply eq_zero_of_forall_laurentEvalT_eq_zero
    intro t
    rw [map_sub, laurentEvalT_single, zpow_zero, one_smul, sub_eq_zero]
    specialize he t
    rw [← convPost_laurentEvalT_orbitHom, convPost_ofConv_apply] at he
    exact he
  simp [hb]

namespace SplitPair

lemma Scaling.first (hc : Scaling A a e c) (t : kˣ) (x : W) :
    action (natural A e) (cocharEval c t) (a (x,0)) = (t : k) • a (x,0) := by
  rw [hc.scales t, torus_apply, ← map_smul a]
  simp

lemma Scaling.limit_first (hc : Scaling A a e c) (g : parSubgroup k k c)
    {x y : W} (he : action (natural A e) g.val (a (x,0)) = a (y,0)) :
    action (natural A e) (limitMapPoints c g) (a (x,0)) = a (y,0) := by
  apply e.injective
  funext i
  let f := (LinearMap.proj i).comp e.toLinearMap
  obtain ⟨b,hb⟩ := natural_rational A e f (a (x,0))
  change f (natural A e (limitMapPoints c g) (a (x,0))) = f (a (y,0))
  rw [hb]
  have hcon (t : kˣ) :
      action (natural A e) (cocharEval c t * g.val * (cocharEval c t)⁻¹) (a (x,0)) =
        a (y,0) := by
    have hi : action (natural A e) (cocharEval c t)⁻¹ (a (x,0)) =
        (t:k)⁻¹ • a (x,0) := by
      apply (action (natural A e) (cocharEval c t)).injective
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self, map_smul, hc.first,
        inv_smul_smul₀ t.ne_zero]
    rw [map_mul, mul_apply_eq_comp, hi, map_mul, mul_apply_eq_comp, map_smul, he,
      map_smul, hc.first, inv_smul_smul₀ t.ne_zero]
  have hg : g.val.ofConv b = f (a (y,0)) := (hb _).symm.trans (congrArg f he)
  exact (limit_constant (g := g) b (fun t => (hb _).symm.trans
    ((congrArg f (hcon t)).trans hg.symm))).trans hg

end SplitPair

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
