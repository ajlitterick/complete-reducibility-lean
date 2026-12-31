import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Connected

/-! # The three algebraic centralisers in Example 3.10 -/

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

variable {D : ClassicalForm k W} {E : ClassicalForm k X}
  {ρ : Representation k Γ W} {σ : Representation k Γ X}

/-- Centraliser in the classical group. -/
def centraliser (D : ClassicalForm k W) (e : W ≃ₗ[k] (Fin d → k)) (ρ : Representation k Γ W) :=
  commutant ρ ⊓ classical D e

lemma connected_centraliser (D : ClassicalForm k W) (e : W ≃ₗ[k] (Fin d → k))
    {S : Subgroup (W ≃ₗ[k] W)} (hs : component e S = S)
    (he : commutant ρ ⊓ isometries D = S) : centraliser D e ρ = S := by
  refine le_antisymm ((inf_le_inf_left _ (classical_le D e)).trans he.le) ?_
  exact le_inf (he.ge.trans inf_le_left) (hs.ge.trans (component_mono e (he.ge.trans inf_le_right)))

variable (e : (W × W) ≃ₗ[k] (Fin d → k)) (hd : D.B.Nondegenerate)

/-- Part (1). The identity component is the image of Gₘ acting on
the two opposite totally isotropic graphs with weights 1 and −1. -/
theorem odd_centraliser [FiniteDimensional k W] [Nontrivial W]
    (hr : NoSub ρ) (F : OddFrame k W) :
    component e (centraliser (orthSum hd hd (same D)) e (ρ.prod ρ)) = (torus F.e).range := by
  let B := orthSum hd hd (same D)
  let S := (torus F.e).range
  have ht : S ≤ commutant (ρ.prod ρ) ⊓ isometries B := by
    rintro _ ⟨t,rfl⟩
    exact ⟨F.torus_commutes ρ t,(F.splitPair hd).torus_mem t⟩
  have hh : component e S = S := torus_component e F.e
  have he : component e (commutant (ρ.prod ρ) ⊓ isometries B) = S := by
    refine (component_of_cover e ht ((Set.finite_singleton (flip k W)).insert 1) ?_).trans hh
    intro g hg
    rcases F.centraliser_cosets hd hr hg with h|h
    · exact ⟨1,.inl rfl,by rw [inv_one,one_mul]; exact h⟩
    · exact ⟨_,.inr rfl,h⟩
  refine le_antisymm ((component_mono e (inf_le_inf_left _ (classical_le B e))).trans he.le) ?_
  apply hh.ge.trans
  exact component_mono e (le_inf (ht.trans inf_le_left)
    (hh.ge.trans (component_mono e (ht.trans inf_le_right))))

/-- Part (2). In characteristic two the *whole* centraliser is
the image of the one-parameter additive shear group. -/
theorem even_centraliser [FiniteDimensional k W] [Nontrivial W]
    (hr : NoSub ρ) (h₂ : (2:k) = 0) :
    centraliser (orthSum hd hd (same D)) e (ρ.prod ρ) = (shearHom W).range := by
  apply connected_centraliser _ _ (shear_component e)
  ext f
  rw [centraliser_two hd hr h₂]
  exact ⟨fun ⟨s,h⟩ => ⟨Multiplicative.ofAdd s,h.symm⟩,fun ⟨s,h⟩ => ⟨s.toAdd,h.symm⟩⟩

theorem even_identity [FiniteDimensional k W] [Nontrivial W]
    (hr : NoSub ρ) (h₂ : (2:k) = 0) :
    component e (centraliser (orthSum hd hd (same D)) e (ρ.prod ρ)) = (shearHom W).range := by
  rw [even_centraliser e hd hr h₂, shear_component]

/-- The centraliser of the projected subgroup in part (2). -/
theorem projected_centraliser [FiniteDimensional k W] [Nontrivial W]
    (hr : NoSub ρ) (h₂ : (2:k) = 0) (F : Frame hd) :
    centraliser (orthSum hd hd (same D)) e (F.projected ρ) = F.slAction.range :=
  connected_centraliser _ _ (sl_component F e) (F.projected_centraliser hr h₂)

/-- Part (3). A pair of nonisomorphic simple summands has trivial
connected centraliser. -/
theorem distinct_centraliser [FiniteDimensional k W] [Nontrivial W]
    [FiniteDimensional k X] [Nontrivial X]
    (c : (W × X) ≃ₗ[k] (Fin d → k)) (he : E.B.Nondegenerate) (h : SameKind D E)
    (hr : NoSub ρ) (hs : NoSub σ)
    (hne : ¬∃ a : W ≃ₗ[k] X, ∀ g x, a (ρ g x) = σ g (a x)) :
    component c (centraliser (orthSum hd he h) c (ρ.prod σ)) = ⊥ :=
  component_of_finite c ((finite_centraliser_distinct hd he h hr hs hne).subset
    (show centraliser _ c (ρ.prod σ) ≤ _ from inf_le_inf_left _ (classical_le _ _)))

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
