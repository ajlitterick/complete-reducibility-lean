import Papers.OnRelativeCompleteReducibility.Examples.RealForms.UnitaryWeights
import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealSubgroups
import Papers.OnRelativeCompleteReducibility.Rationality.Defined.Theorems

/-! # Real overgroups in the two-block example -/

open CategoryTheory AlgebraicGeometry WithConv Matrix
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm.UnitaryBlocks

open TwoBlocks

variable {R : Type} [CommRing R] [HopfAlgebra ℝ R] {e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] D}
  {S : Subgroup (Points (Spec[ℂ] (ℂ ⊗[ℝ] R)) (baseSpec ℂ))}

noncomputable abbrev ambient (R : Type) [CommRing R] [HopfAlgebra ℝ R] :=
  ClosedSubgroupScheme.top (Spec[ℂ] (ℂ ⊗[ℝ] R))

noncomputable abbrev lower (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] D) := transfer e (H ℂ)
noncomputable abbrev upper (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] D) := transfer e (Q ℂ)

theorem chain (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] D) : lower e < upper e ∧ upper e < ⊤ := by
  refine ⟨(transfer e).strictMono (H_lt_Q (k := ℂ)), ?_⟩
  simpa only [OrderIso.map_top] using (transfer e).strictMono (lt_top_iff_ne_top.mpr
    (Q_proper (k := ℂ)))

theorem lower_rational (ht : ∀ x, Paired e.toBialgHom x (twist x)) :
    IsRationalParabolic ℝ (ambient R) (lower e) := by
  refine ⟨_, ⟨(rational_diag_iff ht splitWeights).mpr (by decide), ?_⟩, ?_⟩
  · rw [ambient, ClosedSubgroupScheme.top_pointsSubgroup]
    exact Subgroup.mem_top _
  · rw [lower, ← split_eq, transfer_parabolic]

theorem upper_not_rational (ht : ∀ x, Paired e.toBialgHom x (twist x)) :
    ¬ IsRationalParabolic ℝ (ambient R) (upper e) := by
  rintro ⟨d, hd, he⟩
  obtain ⟨a, rfl⟩ := exists_push e d
  exact Q_no_real_rep ht hd.1 ((transfer e).injective (he.trans (transfer_parabolic e a).symm))

theorem upper_defined (ht : ∀ x, Paired e.toBialgHom x (twist x)) :
    IsDefinedParabolic ℝ (ambient R) (upper e) := by
  have hp : IsRParabolic ℂ (ℂ ⊗[ℝ] R) (upper e) :=
    (transfer_isRParabolic e).mpr ⟨c ℂ 0 1, rfl⟩
  refine ⟨isRelativeRParabolic_top_iff.mpr hp, defined_parabolic_of_stable ht hp ?_⟩
  intro x hx
  rw [upper, mem_transfer, mem_Q] at hx ⊢
  change BlockShift.HasShift label (ρ (twist x)) 0
  rw [twist_eq]
  exact dual_shift hx

theorem interval (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] D) (hs : IsRParabolic ℂ (ℂ ⊗[ℝ] R) S) (hn : S ≠ ⊤)
    (hle : lower e ≤ S) : S = lower e ∨ S = upper e := by
  obtain ⟨T, rfl⟩ := (transfer e).surjective S
  have ht : T ≠ ⊤ := fun h => hn (by rw [h, OrderIso.map_top])
  have hl : H ℂ ≤ T := (transfer e).le_iff_le.mp hle
  exact (proper_overgroup_of_H ((transfer_isRParabolic e).mp hs) ht hl).imp
    (congrArg (transfer e)) (congrArg (transfer e))

theorem lower_maximal (ht : ∀ x, Paired e.toBialgHom x (twist x)) :
    IsMaximalRationalParabolic ℝ (ambient R) (lower e) := by
  refine ⟨⟨lower_rational ht, ne_top_of_lt (chain e).1⟩, ?_⟩
  rintro S ⟨hs, hn⟩ hle
  rcases interval e hs.geometric.isRParabolic hn hle with rfl | rfl
  · exact le_rfl
  · exact (upper_not_rational ht hs).elim

theorem maximal_defined_above (ht : ∀ x, Paired e.toBialgHom x (twist x))
    (hs : IsMaximalDefinedParabolic ℝ (ambient R) S) (hle : lower e ≤ S) : S = upper e := by
  have hu := upper_defined ht
  rcases interval e hs.prop.1.1.isRParabolic hs.prop.2 hle with h | h
  · subst S
    exact ((chain e).1.not_ge (hs.le_of_ge ⟨hu, (chain e).2.ne⟩ (chain e).1.le)).elim
  · exact h

end AlgebraicGeometry.GroupScheme.RealForm.UnitaryBlocks
