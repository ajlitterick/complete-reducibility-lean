import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Centraliser

/-! # Intertwining a normaliser element of the diagonal -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

open Subgroup

variable {ρ : Representation k Γ W}

/-- An automorphism preserving the diagonal group acts on both copies
through the same twist of the original representation. -/
lemma twist_intertwiner [FiniteDimensional k W] [Nontrivial W] (hr : NoSub ρ)
    {n : (W × W) ≃ₗ[k] (W × W)}
    (hn : n ∈ normalizer ((action (ρ.prod ρ)).range : Set _)) :
    ∃ a : W ≃ₗ[k] W, (a.symm.prodCongr a.symm) * n ∈ commutant (ρ.prod ρ) := by
  have twist (g : Γ) : ∃ h : Γ, ∀ z, n ((ρ.prod ρ) g z) = (ρ.prod ρ) h (n z) := by
    obtain ⟨h,hh⟩ := (mem_normalizer_iff.mp hn _).mp
      (show action (ρ.prod ρ) g ∈ (action (ρ.prod ρ)).range from ⟨g,rfl⟩)
    refine ⟨h,fun z => ?_⟩
    change n (action (ρ.prod ρ) g z) = action (ρ.prod ρ) h (n z)
    rw [hh]
    simp
  choose f hf using twist
  let a := (LinearMap.fst k W W).comp (n.toLinearMap.comp (LinearMap.inl k W W))
  let b := (LinearMap.snd k W W).comp (n.toLinearMap.comp (LinearMap.inl k W W))
  have he : ∃ u : W →ₗ[k] W, u ≠ 0 ∧ ∀ g x, u (ρ g x) = ρ (f g) (u x) := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by
        intro hb
        obtain ⟨x,hx⟩ := exists_ne (0 : W)
        have hh : n (x,0) = 0 :=
          Prod.ext (DFunLike.congr_fun ha x) (DFunLike.congr_fun hb x)
        exact hx (congrArg Prod.fst (n.injective (hh.trans n.map_zero.symm)))
      refine ⟨b,hb,fun g x => ?_⟩
      simpa [b] using congrArg Prod.snd (hf g (x,0))
    · refine ⟨a,ha,fun g x => ?_⟩
      simpa [a] using congrArg Prod.fst (hf g (x,0))
  obtain ⟨u,hu,he⟩ := he
  have hi : Function.Injective u := by
    apply LinearMap.ker_eq_bot.mp
    refine (hr _ ?_).resolve_right (fun h => hu (LinearMap.ker_eq_top.mp h))
    intro g x hx
    rw [LinearMap.mem_ker, he, LinearMap.mem_ker.mp hx, map_zero]
  let A := LinearEquiv.ofBijective u ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  have ha (g : Γ) (x : W) : A.symm (ρ (f g) x) = ρ g (A.symm x) := by
    apply A.injective
    rw [A.apply_symm_apply, show A (ρ g (A.symm x)) = ρ (f g) (A (A.symm x)) from he g _,
      A.apply_symm_apply]
  exact ⟨A, mem_commutant.mpr fun g z => by rw [mul_apply_eq_comp,hf]; simp [ha]⟩

lemma normalising_blocks [FiniteDimensional k W] [Nontrivial W] [IsAlgClosed k]
    (hr : NoSub ρ) {n : (W × W) ≃ₗ[k] (W × W)}
    (hn : n ∈ normalizer ((action (ρ.prod ρ)).range : Set _)) :
    ∃ (A : W ≃ₗ[k] W) (a b c d : k), ∀ z, n z = A.prodCongr A (blocks a b c d z) := by
  obtain ⟨A,hA⟩ := twist_intertwiner hr hn
  obtain ⟨a,b,c,d,h⟩ := blocks_of_commutant hr hA
  refine ⟨A,a,b,c,d,fun z => ?_⟩
  exact (A.prodCongr A).symm_apply_eq.mp (h z)

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
