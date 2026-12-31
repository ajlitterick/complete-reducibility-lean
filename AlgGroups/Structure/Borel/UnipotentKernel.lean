import AlgGroups.Structure.Borel.UnipotentPower
import AlgGroups.Structure.Lie.FixedUnipotent
import AlgGroups.Structure.Radical.Basic
import AlgGroups.Structure.Subgroups.NestedPoints
import AlgGroups.Structure.Subgroups.SubgroupClassSurjective

/-! # The projection kernel inside the identity component -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

open NilpotentH1
variable {k A B D : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B]
  [CommRing D] [HopfAlgebra k D]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation "P" => identityComponentIdeal k A

set_option maxHeartbeats 500000 in
theorem unipotent_kernel (j : B →ₐc[k] A) (hj : Function.Surjective j)
    (f : D →ₐc[k] A) (hu : ∀ x ∈ (pull f).ker, IsUnipotentPoint (pull j x)) :
    let U := V P ⊓ (pull f).ker
    Group.IsNilpotent U ∧ (IsMulTorsion U ∨ ∀ n : ℕ, 0 < n → Function.Bijective fun x : U => x ^ n) := by
  intro U
  let J := vanishingIdeal k A U
  have he : V J = U := by
    refine le_antisymm (fun x hx => ?_) (le_killSubgroup_vanishingIdeal U)
    have h := (mem_killSubgroup_iff _ _).mp hx
    refine ⟨(mem_killSubgroup_iff _ _).mpr fun a ha => h a (fun y hy =>
      (mem_killSubgroup_iff _ _).mp hy.1 a ha),MonoidHom.mem_ker.mpr ?_⟩
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro b
    let t := (1 : Pt D).ofConv b
    change x.ofConv (f b) = t
    have hh (y : Pt A) :
        y.ofConv (f b - algebraMap k A t) = 0 ↔ y.ofConv (f b) = t := by
      rw [map_sub,AlgHom.commutes,sub_eq_zero]
      rfl
    exact (hh x).mp (h _ fun y hy => (hh y).mpr
      (AlgHom.congr_fun (congrArg WithConv.ofConv (MonoidHom.mem_ker.mp hy.2)) b))
  have hi : IsUnipotent k (Spec[k] (A ⧸ J)) := by
    apply isUnipotent_iff_forall_isUnipotentPoint.mpr
    intro x
    have hm : pull (mkH J) x ∈ U := he.le ((inc_range J).le ⟨x,rfl⟩)
    apply isUnipotentPoint_of_kPointsPullHom ((mkH J).comp j)
    · exact (Ideal.Quotient.mk_surjective).comp hj
    · rw [kPointsPullHom_comp]
      exact hu _ hm.2
  let e : Pt (A ⧸ J) ≃* U := (MonoidHom.ofInjective
    (kPointsPullHom_mk_injective J)).trans (MulEquiv.subgroupCongr ((inc_range J).trans he))
  refine ⟨(Group.isNilpotent_congr e).mp (isNilpotent_kPoints hi),?_⟩
  obtain ⟨p,hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hpr | rfl
  · left
    have : Fact p.Prime := ⟨hpr⟩
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    obtain ⟨n,hn⟩ := unipotent_p_power (p := p) hi y
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨p^n,pow_pos hpr.pos n,by rw [← map_pow,hn,map_one]⟩
  · right
    have : CharZero k := CharP.charP_to_charZero k
    intro m hm
    have heq : (fun x : U => x ^ m) = e ∘ (fun x => x ^ m) ∘ e.symm := by ext1; simp
    rw [heq]
    exact e.bijective.comp ((pow_bijective_kPoints hi (n := m) (by exact_mod_cast hm.ne')).comp
      e.symm.bijective)

end AlgebraicGeometry.GroupScheme
