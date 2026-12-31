import ReductiveReps.LowHeight.HeightProperties

/-! # Weights of the exterior square realised in the tensor square

This is used to apply the low-height theorem for GL to a tensor product
of two different modules, sitting inside the exterior square of their
direct sum. -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped TensorProduct
universe u v
namespace AlgebraicGeometry.GroupScheme.BHMR

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]

noncomputable def alt (k : Type u) [Field k] (W : Type v) [AddCommGroup W] [Module k W] :
    Module.End k (W ⊗[k] W) :=
  LinearMap.id - (TensorProduct.comm k W W).toLinearMap

theorem alt_tmul (v w : W) : alt k W (v ⊗ₜ[k] w) = v ⊗ₜ[k] w - w ⊗ₜ[k] v := by
  simp [alt]

theorem alt_map (f : Module.End k W) (x : W ⊗[k] W) :
    alt k W (TensorProduct.map f f x) = TensorProduct.map f f (alt k W x) := by
  induction x using TensorProduct.inductionOn with
  | tmul => rw [TensorProduct.map_tmul,alt_tmul,alt_tmul,map_sub,
      TensorProduct.map_tmul,TensorProduct.map_tmul]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]

noncomputable def wedge {G : Type*} [Group G] (ρ : Representation k G W) :
    Subrepresentation (ρ.tprod ρ) where
  toSubmodule := LinearMap.range (alt k W)
  apply_mem_toSubmodule g _ hx := by
    obtain ⟨y,rfl⟩ := hx
    exact ⟨_,alt_map (ρ g) y⟩

variable {A : Type u} [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) W} [FiniteDimensional k W]

theorem weight_wedge (hT : IsMaxTorusIdeal k A I) (hρ : IsRational ρ) {μ : CharLattice k I}
    (h : wt I (subRepOf (wedge ρ)) μ ≠ ⊥) :
    ∃ α β v w, v ∈ wt I ρ α ∧ w ∈ wt I ρ β ∧ α + β = μ ∧ v ⊗ₜ[k] w ≠ w ⊗ₜ[k] v := by
  obtain ⟨z,hz,hz₀⟩ := (wt I (subRepOf (wedge ρ)) μ).ne_bot_iff.mp h
  have hz' : z.val ∈ wt I (ρ.tprod ρ) μ := fun t ht => congrArg Subtype.val (hz t ht)
  obtain ⟨π,_,hπ,hπ'⟩ := exists_wtProj hT (hρ.tprod hρ) μ
  by_contra! hne
  have he : π.comp (alt k W) = 0 := by
    apply TensorProduct.ext'
    intro v w
    have hv : v ∈ ⨆ ν, wt I ρ ν := by rw [iSup_wt_eq_top hT.isTorus hρ]; trivial
    have hw : w ∈ ⨆ ν, wt I ρ ν := by rw [iSup_wt_eq_top hT.isTorus hρ]; trivial
    induction hv using Submodule.iSup_induction' with
    | mem α v hv =>
      induction hw using Submodule.iSup_induction' with
      | mem β w hw =>
        rw [LinearMap.comp_apply,alt_tmul,LinearMap.zero_apply]
        by_cases e : α + β = μ
        · rw [hne α β v w hv hw e,sub_self,map_zero]
        · rw [map_sub,hπ' _ e _ (tmul_mem_wt hv hw),
            hπ' _ (by rw [add_comm]; exact e) _ (tmul_mem_wt hw hv),sub_zero]
      | zero => simp
      | add a b _ _ ha hb => rw [TensorProduct.tmul_add,map_add,ha,hb,map_add]
    | zero => simp
    | add a b _ _ ha hb => rw [TensorProduct.add_tmul,map_add,ha,hb,map_add]
  obtain ⟨x,hx⟩ := z.prop
  apply hz₀
  apply Subtype.ext
  exact (hπ _ hz').symm.trans (by rw [← hx,← LinearMap.comp_apply,he]; rfl)

end AlgebraicGeometry.GroupScheme.BHMR
