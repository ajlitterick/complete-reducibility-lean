import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.SL

/-! # The centraliser after Levi projection is SL₂ -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

namespace Frame

variable {D : ClassicalForm k W} {hd : D.B.Nondegenerate} (F : Frame hd)
  {ρ : Representation k Γ W}

private lemma blocks_B (h₂ : (2 : k) = 0) (a b c d : k) (z t : W × W) :
    F.form.B (blocks a b c d z) (blocks a b c d t) =
      (a*d - b*c) * F.form.B z t := by
  simp [F.form_B h₂, blocks, mul_add]
  linear_combination (a*c*D.B z.1 t.1 + b*d*D.B z.2 t.2 +
    b*c*(D.B z.1 t.2 + D.B z.2 t.1)) * h₂

private lemma blocks_Q (h₂ : (2 : k) = 0) (a b c d : k) (z : W × W) :
    F.form.Q (blocks a b c d z) = (a*d - b*c) * F.form.Q z := by
  rcases F.form_Q h₂ with h|h
  · simp [h]
  simp [h, blocks, (alt_of_two D h₂).self_eq_zero]
  rw [symm_of_two D h₂ z.1 z.2]
  linear_combination b*c*D.B z.1 z.2 * h₂

lemma preserves_iff_det [Nontrivial W] (h₂ : (2 : k) = 0)
    {f : (W × W) ≃ₗ[k] (W × W)} {a b c d : k}
    (hf : ∀ z, f z = blocks a b c d z) :
    f ∈ isometries F.form ↔ a * d - b * c = 1 := by
  change Preserves F.form f.toLinearMap ↔ _
  constructor
  · intro hp
    apply scalar_of_pair hd
    intro x y
    simpa only [LinearEquiv.coe_toLinearMap, hf, F.blocks_B h₂, F.left_right h₂, one_mul]
      using hp.1 (x,0) (0,y)
  · intro he
    exact ⟨fun x y => by simp [hf, F.blocks_B h₂, he],
      fun x => by simp [hf, F.blocks_Q h₂, he]⟩

lemma sl_preserves [Nontrivial W] (h₂ : (2 : k) = 0) (g : SL₂ k) :
    multiplicity W g ∈ isometries F.form := by
  rw [F.preserves_iff_det h₂ (multiplicity_apply g)]
  simpa only [Matrix.det_fin_two, mul_comm (g.val 1 0)] using g.property

lemma sl_commutes (ρ : Representation k Γ W) (g : SL₂ k) :
    multiplicity W g ∈ commutant (ρ.prod ρ) :=
  mem_commutant.mpr fun t z => blocks_commute ρ _ _ _ _ t z

/-- Centraliser in the full isometry group. In characteristic two
this SL₂ also lies in the connected classical group. -/
theorem projected_centraliser [Nontrivial W] [IsAlgClosed k] [FiniteDimensional k W]
    (hr : NoSub ρ) (h₂ : (2 : k) = 0) :
    commutant (F.projected ρ) ⊓ isometries (orthSum hd hd (same D)) = F.slAction.range := by
  apply le_antisymm
  · intro f hf
    obtain ⟨f,rfl⟩ := (rebase F.e).surjective f
    have h : f ∈ commutant (ρ.prod ρ) := commutant_rebase.mp hf.1
    have hi : f ∈ isometries F.form := by
      rw [← isometry_rebase (e := F.e), form, pullback_inverse]
      exact hf.2
    obtain ⟨a,b,c,d,hf⟩ := blocks_of_commutant hr h
    have he := (F.preserves_iff_det h₂ hf).mp hi
    let m : Matrix (Fin 2) (Fin 2) k := !![a,b;c,d]
    have hm : m.det = 1 := by simpa [m, Matrix.det_fin_two, mul_comm b] using he
    let g : SL₂ k := Matrix.SpecialLinearGroup.mk m hm
    have hg : multiplicity W g = f := LinearEquiv.ext fun z => (hf z).symm
    exact ⟨g, congrArg (rebase F.e) hg⟩
  · rintro _ ⟨g,rfl⟩
    refine ⟨commutant_rebase.mpr (sl_commutes ρ g), ?_⟩
    have h := (isometry_rebase (e := F.e)).mpr (F.sl_preserves h₂ g)
    rw [form, pullback_inverse] at h
    exact h

end Frame

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
