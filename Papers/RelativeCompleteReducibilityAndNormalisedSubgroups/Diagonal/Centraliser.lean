import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Cases

/-! # The linear centraliser in Example 3.10 -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

variable {D : ClassicalForm k W} {E : ClassicalForm k X}
  {ρ : Representation k Γ W} {σ : Representation k Γ X}

def blocks (a b c d : k) (z : W × W) : W × W :=
  (a • z.1 + b • z.2, c • z.1 + d • z.2)

lemma blocks_commute (ρ : Representation k Γ W) (a b c d : k) (g : Γ) (z : W × W) :
    blocks a b c d ((ρ.prod ρ) g z) = (ρ.prod ρ) g (blocks a b c d z) := by
  simp [blocks]

private lemma diagonal_entries [FiniteDimensional k W] [FiniteDimensional k X] [IsAlgClosed k]
    (hr : NoSub ρ) (hs : NoSub σ) {f : (W × X) ≃ₗ[k] (W × X)}
    (hf : f ∈ commutant (ρ.prod σ)) :
    ∃ a d : k, (∀ x, (f (x,0)).1 = a • x) ∧ ∀ y, (f (0,y)).2 = d • y := by
  let A := (LinearMap.fst k W X).comp (f.toLinearMap.comp (LinearMap.inl k W X))
  let B := (LinearMap.snd k W X).comp (f.toLinearMap.comp (LinearMap.inr k W X))
  obtain ⟨a, ha⟩ := scalar_of_intertwine hr (f := A) (by
    intro g x
    simpa [A] using congrArg Prod.fst (mem_commutant.mp hf g (x,0)))
  obtain ⟨d, hd⟩ := scalar_of_intertwine hs (f := B) (by
    intro g x
    simpa [B] using congrArg Prod.snd (mem_commutant.mp hf g (0,x)))
  exact ⟨a,d, fun x => DFunLike.congr_fun ha x, fun y => DFunLike.congr_fun hd y⟩

private lemma split_apply {f : (W × X) ≃ₗ[k] (W × X)} (z : W × X) :
    f z = f (z.1,0) + f (0,z.2) := by simp [← map_add]

lemma blocks_of_commutant [FiniteDimensional k W] [IsAlgClosed k] (hr : NoSub ρ)
    {f : (W × W) ≃ₗ[k] (W × W)} (hf : f ∈ commutant (ρ.prod ρ)) :
    ∃ a b c d : k, ∀ z, f z = blocks a b c d z := by
  obtain ⟨a,d,ha,hd⟩ := diagonal_entries hr hr hf
  let B := (LinearMap.fst k W W).comp (f.toLinearMap.comp (LinearMap.inr k W W))
  let C := (LinearMap.snd k W W).comp (f.toLinearMap.comp (LinearMap.inl k W W))
  obtain ⟨b, hb⟩ := scalar_of_intertwine hr (f := B) (by
    intro g x
    simpa [B] using congrArg Prod.fst (mem_commutant.mp hf g (0,x)))
  obtain ⟨c, hc⟩ := scalar_of_intertwine hr (f := C) (by
    intro g x
    simpa [C] using congrArg Prod.snd (mem_commutant.mp hf g (x,0)))
  refine ⟨a,b,c,d, fun z => ?_⟩
  rw [split_apply z]
  exact Prod.ext (congrArg₂ (· + ·) (ha z.1) (DFunLike.congr_fun hb z.2))
    (congrArg₂ (· + ·) (DFunLike.congr_fun hc z.1) (hd z.2))

lemma scalar_blocks_of_distinct [FiniteDimensional k W] [FiniteDimensional k X] [IsAlgClosed k]
    (hr : NoSub ρ) (hs : NoSub σ)
    (hne : ¬∃ e : W ≃ₗ[k] X, ∀ g x, e (ρ g x) = σ g (e x))
    {f : (W × X) ≃ₗ[k] (W × X)} (hf : f ∈ commutant (ρ.prod σ)) :
    ∃ a d : k, ∀ z, f z = (a • z.1, d • z.2) := by
  obtain ⟨a,d,ha,hd⟩ := diagonal_entries hr hs hf
  let B := (LinearMap.fst k W X).comp (f.toLinearMap.comp (LinearMap.inr k W X))
  let C := (LinearMap.snd k W X).comp (f.toLinearMap.comp (LinearMap.inl k W X))
  have hB : B = 0 := by
    by_contra hb
    have h : ∀ g x, B (σ g x) = ρ g (B x) := by
      intro g x
      simpa [B] using congrArg Prod.fst (mem_commutant.mp hf g (0,x))
    let e := LinearEquiv.ofBijective B (bijective_of_intertwine hs hr h hb)
    apply hne
    refine ⟨e.symm, fun g x => ?_⟩
    apply e.injective
    rw [e.apply_symm_apply, show e (σ g (e.symm x)) = ρ g (e (e.symm x)) from h _ _,
      e.apply_symm_apply]
  have hC : C = 0 := by
    by_contra hc
    have h : ∀ g x, C (ρ g x) = σ g (C x) := by
      intro g x
      simpa [C] using congrArg Prod.snd (mem_commutant.mp hf g (x,0))
    exact hne ⟨LinearEquiv.ofBijective C (bijective_of_intertwine hr hs h hc), h⟩
  refine ⟨a,d, fun z => ?_⟩
  rw [split_apply z]
  exact Prod.ext ((congrArg₂ (· + ·) (ha z.1) (DFunLike.congr_fun hB z.2)).trans (add_zero _))
    ((congrArg₂ (· + ·) (DFunLike.congr_fun hC z.1) (hd z.2)).trans (zero_add _))

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
