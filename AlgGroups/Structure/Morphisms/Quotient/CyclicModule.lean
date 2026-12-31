import AlgGroups.Structure.Kempf.RationalRep

/-! # A cyclic representation and its spanning orbit -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.SmoothQuotient

variable {k G V : Type u} [Field k] [Group G] [AddCommGroup V] [Module k V]

noncomputable def cyclic (ρ : Representation k G V) (v : V) : Submodule k V :=
  Submodule.span k (Set.range fun g => ρ g v)

theorem stable (ρ : Representation k G V) (v : V) (g : G) :
    cyclic ρ v ≤ (cyclic ρ v).comap (ρ g) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨h,rfl⟩
  exact Submodule.subset_span ⟨g*h,by dsimp only;rw [map_mul];rfl⟩

noncomputable def orbitRep (ρ : Representation k G V) (v : V) :
    Representation k G (cyclic ρ v) := ρ.subrepresentation _ (stable ρ v)

noncomputable def generator (ρ : Representation k G V) (v : V) : cyclic ρ v :=
  ⟨v,Submodule.subset_span ⟨1,by dsimp only;rw [map_one];rfl⟩⟩

theorem orbit_spans (ρ : Representation k G V) (v : V) :
    ⊤ ≤ Submodule.span k (Set.range fun g => orbitRep ρ v g (generator ρ v)) := by
  let U := Submodule.span k (Set.range fun g => orbitRep ρ v g (generator ρ v))
  have h : cyclic ρ v ≤ U.map (cyclic ρ v).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact ⟨_,Submodule.subset_span ⟨g,rfl⟩,rfl⟩
  intro x _
  obtain ⟨y,hy,he⟩ := h x.property
  exact (show y = x from Subtype.ext he) ▸ hy

theorem normal_fixes_orbit (ρ : Representation k G V) (v : V)
    (H : Subgroup G) [hn : H.Normal] (hf : ∀ h ∈ H, ρ h v = v) :
    ∀ h ∈ H, orbitRep ρ v h = 1 := by
  intro h hh
  ext x
  apply sub_eq_zero.mp
  change ρ h x.val - x.val = 0
  have he : cyclic ρ v ≤ LinearMap.ker (ρ h - 1) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    apply LinearMap.mem_ker.mpr
    change ρ h (ρ g v) - ρ g v = 0
    have hg := hn.conj_mem h hh g⁻¹
    rw [inv_inv] at hg
    rw [sub_eq_zero,← mul_apply_eq_comp,← map_mul,
      show h*g = g*(g⁻¹*h*g) by group,map_mul,mul_apply_eq_comp,hf _ hg]
  exact he x.property

end AlgebraicGeometry.GroupScheme.SmoothQuotient
