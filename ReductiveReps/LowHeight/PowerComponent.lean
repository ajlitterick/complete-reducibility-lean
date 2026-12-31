import AlgGroups.Structure.Disconnected.ComponentIndex
import AlgGroups.Structure.Subgroups.ClosedPoints
import ReductiveReps.LowHeight.ConjugateCurve
import ReductiveReps.OperatorSubgroups

/-! # Polynomial powers in the identity component of an operator subgroup

The component group of the subgroup acting through a fixed algebra
of operators has order prime to p. The polynomial power curves factor
through its reduced identity component.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
universe u v
namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] {W : Type v} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) W}

local notation "G" => WithConv (A →ₐ[k] k)
local notation "C" => WithConv (A →ₐ[k] Polynomial k)
local notation:max "inc" J:max => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J)
local notation:max "V" J:max => killSubgroup (k := k) J

theorem curve_kills_component (Z : Subgroup G) {ψ : C}
    (h₀ : pointAt ψ 0 = 1) (h : ∀ t, pointAt ψ t ∈ Z) :
    ∀ a ∈ closureIdentityIdeal Z, ψ.ofConv a = 0 := by
  have := IsAlgClosed.instInfinite (K := k)
  let P := RingHom.ker ψ.ofConv.toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  have hp : vanishingIdeal k A Z ≤ P := by
    intro a ha
    change ψ.ofConv a = 0
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero,← pointAt_apply]
    exact ha _ (h t)
  have hone : KillsIdeal k A P (1 : G) := by
    intro a ha
    rw [← h₀,pointAt_apply,show ψ.ofConv a = 0 from ha,Polynomial.eval_zero]
  exact fun _ ha => closureIdentityIdeal_le Z P hp hone ha

theorem not_dvd_component (Z : Subgroup G) (hz : IsZariskiClosedPoints Z)
    (hp : ringChar k ≠ 0)
    (hu : ∀ u ∈ Z, IsUnipotentPoint u → u ∈ V (closureIdentityIdeal Z)) :
    ¬ ringChar k ∣ (V (closureIdentityIdeal Z)).relIndex Z := by
  let J := vanishingIdeal k A Z
  let j := inc J
  have hj : j.range = Z := by
    apply le_antisymm
    · rintro _ ⟨y,rfl⟩
      exact hz _ (killsIdeal_kPointsPullHom_mk J y)
    · intro y hy
      exact exists_kPointsPullHom_mk_eq J (killsIdeal_vanishingIdeal_of_mem hy)
  have hcomp : (V (closureIdentityIdeal Z)).comap j =
      V (identityComponentIdeal k (A ⧸ J)) := by
    ext y
    rw [mem_comap,mem_killSubgroup_iff,mem_killSubgroup_iff]
    exact killsIdeal_comap_mk_iff_pull J _ y
  rw [← show (V (closureIdentityIdeal Z)).relIndex j.range =
      (V (closureIdentityIdeal Z)).relIndex Z by rw [hj],← index_comap,hcomp]
  refine not_dvd_index_identityComponent hp (fun y hy => ?_)
  exact (killsIdeal_comap_mk_iff_pull J _ y).mp ((mem_killSubgroup_iff (closureIdentityIdeal Z) (j y)).mp
    (hu _ (hj.le ⟨y,rfl⟩) (isUnipotentPoint_kPointsPullHom _ hy)))

variable [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
  {p : ℕ} [Fact p.Prime] [CharP k p]
  (hρ : IsRational ρ) (hb : BelowSerreBound I hr hT b ρ p) (Y : Subgroup (WithConv (A →ₐ[k] k)))
local notation "Z" => ρ.operatorSubgroup Y
local notation "J" => closureIdentityIdeal (ρ.operatorSubgroup Y)
include hρ hb

theorem power_in_component {u : G} (hu : IsUnipotentPoint u) (hz : u ∈ Z) :
    ∃ ψ : C, pointAt ψ 0 = 1 ∧ pointAt ψ 1 = u ∧ (∀ a ∈ J, ψ.ofConv a = 0) ∧
      (∀ t, ρ (pointAt ψ t) = powerAt p (ρ u) t) ∧
      (∀ s t, ρ (pointAt ψ (s+t)) = ρ (pointAt ψ s) * ρ (pointAt ψ t)) := by
  obtain ⟨ψ,h₀,h₁,hψ,hadd⟩ := power_curve hρ hb hu
  refine ⟨ψ,h₀,h₁,curve_kills_component _ h₀ (fun t => ?_),hψ,hadd⟩
  have hm (s : k) : ρ (pointAt ψ s) ∈ ρ.operatorAlgebra Y :=
    (hψ s).symm ▸ powerAt_mem _ ((ρ.mem_operatorSubgroup Y).mp hz).1 p s
  refine (ρ.mem_operatorSubgroup Y).mpr ⟨hm _,?_⟩
  have he : ρ (pointAt ψ t)⁻¹ = ρ (pointAt ψ (-t)) := by
    have h := hadd t (-t)
    rw [add_neg_cancel,h₀,map_one] at h
    calc
      _ = ρ (pointAt ψ t)⁻¹ * (ρ (pointAt ψ t) * ρ (pointAt ψ (-t))) := by rw [← h,mul_one]
      _ = _ := by rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  rw [he]
  exact hm _

theorem operator_index : ((V J).relIndex Z : k) ≠ 0 := by
  rw [Ne,CharP.cast_eq_zero_iff k p,← ringChar.eq k p]
  refine not_dvd_component _ (hρ.operatorSubgroup_closed Y)
    (by rw [ringChar.eq k p]; exact (Fact.out : p.Prime).ne_zero) (fun u hz hu => ?_)
  obtain ⟨ψ,_,h₁,h,_,_⟩ := power_in_component hρ hb Y hu hz
  rw [← h₁,mem_killSubgroup_iff]
  intro a ha
  rw [pointAt_apply,h _ ha,Polynomial.eval_zero]

end AlgebraicGeometry.GroupScheme.LowHeight
