import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Parametric

/-! # The closed special linear subgroup of the projected centraliser -/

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

local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation "L" => GLHopf k (Fin d)

variable [Nontrivial W] {D : ClassicalForm k W} {hd : D.B.Nondegenerate}

namespace Frame

local notation "S" => SLHopf k (Fin 2)

variable (F : Frame hd) (e : (W × W) ≃ₗ[k] (Fin d → k))

private lemma sl_coeff {f : L →ₐc[k] S}
    (hf : ∀ g, coord e (pull f g) = F.slAction (SLHopf.pointsEquiv k k (Fin 2) g))
    (i j : Fin 2) : SL2.coord k i j ∈ f.toAlgHom.range := by
  obtain ⟨x,hx⟩ := exists_ne (0 : W)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one k hx
  let p := l.comp ((LinearMap.fst k W W).comp F.e.symm.toLinearMap)
  let q := l.comp ((LinearMap.snd k W W).comp F.e.symm.toLinearMap)
  let a := SLHopf.pointsEquiv k k (Fin 2)
  have he : ∀ g, coord e (pull f g) = (F.slAction.comp a.toMonoidHom) g := hf
  fin_cases i <;> fin_cases j
  · refine coeff_mem e he _ p (F.e (x,0)) ?_
    intro g
    simp [p,F.slAction_eq,blocks,hl]
    rfl
  · refine coeff_mem e he _ p (F.e (0,x)) ?_
    intro g
    simp [p,F.slAction_eq,blocks,hl]
    rfl
  · refine coeff_mem e he _ q (F.e (x,0)) ?_
    intro g
    simp [q,F.slAction_eq,blocks,hl]
    rfl
  · refine coeff_mem e he _ q (F.e (0,x)) ?_
    intro g
    simp [q,F.slAction_eq,blocks,hl]
    rfl

/-- The SL₂ parametrisation is an isomorphism onto a closed subgroup,
also in characteristic two. -/
theorem sl_embedding :
    ∃ f : L →ₐc[k] S, Function.Surjective f ∧
      ∀ g, coord e (pull f g) = F.slAction (SLHopf.pointsEquiv k k (Fin 2) g) := by
  obtain ⟨f,hf⟩ := coords_of_rational e (sl_rational F)
  rw [action_linear] at hf
  refine ⟨f,?_,hf⟩
  let M : Matrix (Fin 2) (Fin 2) f.toAlgHom.range := fun i j => ⟨_,F.sl_coeff e hf i j⟩
  have hm : M.det = 1 := by
    rw [Matrix.det_fin_two]
    exact Subtype.ext (SL2.coord_det k)
  apply surj_range f (SL2.lift M hm)
  apply SL2.algHom_ext
  intro i j
  rw [AlgHom.comp_apply,SL2.lift_coord]
  rfl

end Frame

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
