import Papers.OnRelativeCompleteReducibility.GL.Summands.BlockAssembly

/-! # Corollary 4.8, including zero blocks and arbitrary index sets -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] [IsAlgClosed k] {d : ℕ}
  {F D : Set (Submodule k (Fin d → k))} {U W : Submodule k (Fin d → k)}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}
  {H P Q : Subgroup (Pt k (Fin d))}

variable {c a : Cocharacter k (Spec[k] (GLHopf k (Fin d)))}
  {ρ σ : kˣ → Pt k (Fin d)} {x y : Pt k (Fin d)} {Z : Submodule k (Fin d → k)}

variable {α : Type*} {V : α → Submodule k (Fin d → k)}
  {L : α → ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}

omit [IsAlgClosed k] in
lemma agree_inverse (he : ∀ v ∈ U, act x v = act y v)
    (hx : ∀ v ∈ U, act x⁻¹ v ∈ U) (v) (hv : v ∈ U) :
    act x⁻¹ v = act y⁻¹ v := by
  apply (act y).injective
  rw [← he _ (hx v hv)]
  simp only [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

namespace IndependentBlocks

variable (h : IndependentBlocks K L V)
include h
variable [DecidableEq α] (hv : DirectSum.IsInternal V)
include hv

lemma relativeCR_of_factors (hh : Stable H (Set.range V))
    (hr : ∀ i, IsRelativelyGCompletelyReducible k _ (L i) H) :
    IsRelativelyGCompletelyReducible k _ K H := by
  intro b hb
  choose a ha using fun i => h.project hv i b
  let f := fun i => (L i).cocharacter k (a i)
  have hp (i) : H ≤ dynamicParabolic k _ (f i) :=
    fun x hx => RestrictsBlock.parabolic (compl_others hv i) (ha i) (hb hx)
      (hh _ (Set.mem_range_self i) x hx) (hh.others_mem hx i)
  choose u hu hu' hl using fun i => HasRelativeLeviContaining.exists_conjugator
    (K := L i) (H := H) (c := a i) (glHopf_isReductive k d) (hr i _ (hp i))
  obtain ⟨g, hg, he⟩ := h.assemble hv u hu
  have hg' (i) := h.stable _ (Set.mem_range_self i) _ hg
  have hi (i) := h.stable _ (Set.mem_range_self i) _ ((K.pointsSubgroup _).inv_mem hg)
  apply hasRelativeLeviContaining_of_conj b hg
  · exact parabolic_of_blocks hv (b := f) ha hg' he
      (fun i => dynamicUnipotent_le_dynamicParabolic _ _ _ (hu' i))
  · intro x hx
    refine levi_of_blocks hv (b := f) (f := fun i => (u i)⁻¹ * x * u i)
      ha ?_ ?_ (fun i => hl i x hx)
    · intro i v hvi
      simp only [map_mul, mul_apply_eq_comp]
      exact hi i _ (hh _ (Set.mem_range_self i) x hx _ (hg' i _ hvi))
    · intro i v hvi
      simp only [map_mul, mul_apply_eq_comp]
      rw [agree_inverse (he i) (hi i) _ (hh _ (Set.mem_range_self i) x hx _ (hg' i _ hvi)),
        he i _ hvi]

/-- Corollary 4.8 only needs the product description on k-points.
Reductivity of the acting factors is unnecessary. The forward direction
in `relativeCR_factor` also drops stability of the summands under H. -/
theorem corollary_4_8 (hh : Stable H (Set.range V)) :
    IsRelativelyGCompletelyReducible k _ K H ↔
      ∀ i, IsRelativelyGCompletelyReducible k _ (L i) H :=
  ⟨h.relativeCR_factor hv, h.relativeCR_of_factors hv hh⟩

end IndependentBlocks

end AlgebraicGeometry.GroupScheme.«GL»
