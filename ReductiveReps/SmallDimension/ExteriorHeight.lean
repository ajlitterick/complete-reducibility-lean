import ReductiveReps.SmallDimension.Alternating
import ReductiveReps.SmallDimension.NaturalLabels
import ReductiveReps.SmallModules.Preliminaries

/-! # The exterior square of the natural module has height at most 2n−4 -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped TensorProduct
universe u v
namespace AlgebraicGeometry.GroupScheme.BHMR

open LowHeight

section Height
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
  {W : Type v} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) W}
local notation "X" => CharLattice k I
local notation:max "H" μ:max => serreHeight I hr hT b μ

private theorem cone_gap {x : X} (hx : x ∈ posCone b) : x = 0 ∨ 2 ≤ H x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    exact .inr (height_simple hi).ge
  | zero => exact .inl rfl
  | add x y _ _ hx hy =>
    rcases hx with rfl|hx
    · rwa [zero_add]
    rcases hy with rfl|hy
    · exact .inr (by rwa [add_zero])
    · right; rw [height_add]; omega

private theorem wedge_height (hρ : IsRational ρ) (hs : NoSub ρ)
    {μ : X} (h : IsHighest b ρ μ) {ν : X} (hν : wt I (subRepOf (wedge ρ)) ν ≠ ⊥) :
    H ν ≤ 2 * H μ - 2 := by
  obtain ⟨α,β,v,w,hv,hw,rfl,he⟩ := weight_wedge hT hρ hν
  have hv0 : v ≠ 0 := fun hz => he (by rw [hz,TensorProduct.zero_tmul,TensorProduct.tmul_zero])
  have hw0 : w ≠ 0 := fun hz => he (by rw [hz,TensorProduct.zero_tmul,TensorProduct.tmul_zero])
  have hα := h.sub_mem _ ((Submodule.ne_bot_iff _).mpr ⟨v,hv,hv0⟩)
  have hβ := h.sub_mem _ ((Submodule.ne_bot_iff _).mpr ⟨w,hw,hw0⟩)
  have hp := height_cone hα
  have hq := height_cone hβ
  rw [height_sub] at hp hq
  rw [height_add]
  rcases cone_gap hα with ha|ha
  · rcases cone_gap hβ with hb|hb
    · have ea := sub_eq_zero.mp ha
      have eb := sub_eq_zero.mp hb
      subst α β
      have hl := finrank_wt_eq_one hρ hs h (1 : WeylGroup k I) (one_smul _ _)
      obtain ⟨a,ha'⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨v,hv⟩ : wt I ρ μ)
        (fun h => hv0 (congrArg Subtype.val h))).mp hl ⟨w,hw⟩
      have ew : a • v = w := congrArg Subtype.val ha'
      exact (he (by rw [← ew,TensorProduct.smul_tmul])).elim
    · rw [height_sub] at hb; omega
  · rw [height_sub] at ha; omega

end Height

theorem wedge_bound {k : Type u} [Field k] [IsAlgClosed k] {n p : ℕ}
    [Fact p.Prime] [CharP k p] (hn : 0 < n) (hd : n ≤ p) (hlt : 2 * n < p + 4)
    (b : (reductiveRootDatum (glTorusIdeal k n) (glHopf_isReductive k n)
      (isMaxTorusIdeal_glTorus k n)).Base) :
    BelowSerreBound _ _ _ b (subRepOf (wedge (natural k n))) p := by
  have : NeZero n := ⟨hn.ne'⟩
  have hr : IsRational (natural k n) := isRational_stdRep _
  obtain ⟨μ,h⟩ := exists_isHighest b hr natural_noSub
  intro ν hν
  have h₁ := natural_height h hd
  have h₂ := wedge_height hr natural_noSub h hν
  omega

end AlgebraicGeometry.GroupScheme.BHMR
