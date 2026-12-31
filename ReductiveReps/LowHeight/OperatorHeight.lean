import ReductiveReps.LowHeight.PowerComponent
import ReductiveReps.LowHeight.Restriction

/-! # The low-height bound on the connected operator subgroup -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
universe u v
namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
  {W : Type v} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) W} {p : ℕ} [Fact p.Prime] [CharP k p]
  (hρ : IsRational ρ) (hb : BelowSerreBound I hr hT b ρ p) (Y : Subgroup (WithConv (A →ₐ[k] k)))

local notation "Z" => ρ.operatorSubgroup Y
local notation "J" => closureIdentityIdeal (ρ.operatorSubgroup Y)
local notation "j" => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) (J))

include hρ hb

theorem operator_curves : HasPowerCurves (ρ.comp j) p := by
  intro u hu
  have hz : j u ∈ Z := mem_of_mem_killSubgroup_closureIdentityIdeal
    (hρ.operatorSubgroup_closed Y) ((mem_killSubgroup_iff _ _).mpr (killsIdeal_kPointsPullHom_mk J u))
  obtain ⟨ψ,h₀,h₁,hkill,hψ,hadd⟩ :=
    power_in_component hρ hb Y (isUnipotentPoint_kPointsPullHom _ hu) hz
  let φ := WithConv.toConv (Ideal.Quotient.liftₐ J ψ.ofConv hkill)
  have he (t : k) : j (pointAt φ t) = pointAt ψ t := by
    apply WithConv.ofConv_injective
    ext x
    change (pointAt φ t).ofConv (Ideal.Quotient.mk J x) = _
    rw [pointAt_apply,pointAt_apply]
    rfl
  refine ⟨φ,?_,?_,fun t => ?_,fun s t => ?_⟩
  · exact kPointsPullHom_mk_injective J ((he 0).trans (h₀.trans (map_one j).symm))
  · exact kPointsPullHom_mk_injective J ((he 1).trans h₁)
  · rw [MonoidHom.comp_apply,he,hψ]; rfl
  · simp only [MonoidHom.comp_apply,he,hadd]

theorem operator_height (hZ : IsReductive k (Spec[k] (A ⧸ J)))
    (T : Ideal (A ⧸ J)) [T.IsHopfIdeal k] [IsDomain ((A ⧸ J) ⧸ T)]
    (h : IsMaxTorusIdeal k (A ⧸ J) T) (d : (reductiveRootDatum T hZ h).Base) :
    BelowSerreBound T hZ h d (ρ.comp j) p :=
  below_on_subgroup hρ hb _ (operator_curves hρ hb Y) T hZ h d

end AlgebraicGeometry.GroupScheme.LowHeight
