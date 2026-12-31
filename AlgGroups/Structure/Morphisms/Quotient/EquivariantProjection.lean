import AlgGroups.Structure.Morphisms.Quotient.CyclicModule

/-! # The projection onto Chevalley’s line

Normality makes all translates of a semi-invariant vector simultaneous
eigenvectors. Complete the original vector to a basis of such translates.
The resulting projection onto its span commutes with the normal subgroup. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.SmoothQuotient

variable {k G V : Type u} [Field k] [Group G] [AddCommGroup V] [Module k V]

theorem projection (ρ : Representation k G V) (v : V) (hv : v ≠ 0)
    (hspan : ⊤ ≤ Submodule.span k (Set.range fun g => ρ g v))
    (H : Subgroup G) [hn : H.Normal] (hline : ∀ h ∈ H, ∃ t : k, ρ h v = t • v) :
    ∃ e : Module.End k V, e v = v ∧ (∀ w, ∃ t : k, e w = t • v) ∧
      ∀ h ∈ H, (ρ.linHom ρ) h e = e := by
  classical
  have hs : LinearIndepOn k id {v} := (linearIndepOn_singleton_iff k).mpr hv
  have ht : {v} ⊆ Set.range fun g => ρ g v :=
    Set.singleton_subset_iff.mpr ⟨1,by dsimp only;rw [map_one];rfl⟩
  let b := Module.Basis.extendLe hs ht hspan
  obtain ⟨i,hi⟩ := Module.Basis.subset_extendLe hs ht hspan (Set.mem_singleton v)
  change b i = v at hi
  let e := (b.coord i).smulRight v
  have hp : e v = v := by
    have he : b.coord i v = 1 := (congrArg (b.coord i) hi.symm).trans (by
      rw [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_eq_same])
    exact (congrArg (· • v) he).trans (one_smul k v)
  refine ⟨e,hp,fun w => ⟨_,rfl⟩,?_⟩
  intro h hh
  have he : e.comp (ρ h) = (ρ h).comp e := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply,LinearMap.comp_apply]
    obtain ⟨g,hg⟩ := Module.Basis.extendLe_subset hs ht hspan (Set.mem_range_self j)
    have hh' := hn.conj_mem h hh g⁻¹
    rw [inv_inv] at hh'
    obtain ⟨t,ht'⟩ := hline _ hh'
    have hχ : ρ h (b j) = t • b j := by
      rw [show b j = ρ g v from hg.symm,← mul_apply_eq_comp,← map_mul,
        show h*g = g*(g⁻¹*h*g) by group,map_mul,mul_apply_eq_comp,ht',map_smul]
    by_cases hij : j = i
    · subst j
      rw [hi] at hχ ⊢
      rw [hp,hχ,map_smul,hp]
    · have hj : e (b j) = 0 := by simp [e,Module.Basis.coord_apply,hij]
      rw [hχ,map_smul,hj,map_zero,smul_zero]
  rw [Representation.linHom_apply,← LinearMap.comp_assoc,← he,LinearMap.comp_assoc]
  have hg : (ρ h).comp (ρ h⁻¹) = 1 :=
    show ρ h * ρ h⁻¹ = 1 by rw [← map_mul,mul_inv_cancel,map_one]
  rw [hg]
  rfl

end AlgebraicGeometry.GroupScheme.SmoothQuotient
