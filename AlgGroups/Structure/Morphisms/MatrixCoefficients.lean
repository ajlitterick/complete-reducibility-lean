import Mathlib.RepresentationTheory.Basic
import AlgGroups.Foundations.IdentityComponent

/-!
# Global descent from a common local denominator

Right translation of a matrix coefficient varies its vector and preserves
its linear functional. Once denominators are cleared for a basis, their
translates cover the group.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k B : Type u} [Field k] [CommRing B] [HopfAlgebra k B]
  [IsAlgClosed k] [Algebra.FiniteType k B] [_root_.IsReduced B]
  {V : Type u} [AddCommGroup V] [Module k V]

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)

theorem rational_of_common_denominator
    (σ : Representation k (Pt B) V) (l : Module.Dual k V) (s : B) (hs : s ≠ 0)
    (hd : ∀ v : V, ∃ b : B, ∀ g : Pt B, g.ofConv s * l (σ g v) = g.ofConv b) (v : V) :
    ∃ b : B, ∀ g : Pt B, l (σ g v) = g.ofConv b := by
  let J : Ideal B :=
    { carrier := {d : B | ∃ b : B, ∀ g : Pt B, g.ofConv d * l (σ g v) = g.ofConv b}
      zero_mem' := ⟨0,fun _ => by rw [map_zero,zero_mul]⟩
      add_mem' := by
        rintro x y ⟨b,hb⟩ ⟨c,hc⟩
        exact ⟨b+c,fun g => by rw [map_add,add_mul,hb,hc,map_add]⟩
      smul_mem' := by
        rintro x y ⟨b,hb⟩
        exact ⟨x*b,fun g => by rw [smul_eq_mul,map_mul,mul_assoc,hb,map_mul]⟩ }
  have ht (z : Pt B) : rightTransAlgHom z s ∈ J := by
    obtain ⟨b,hb⟩ := hd (σ z⁻¹ v)
    refine ⟨rightTransAlgHom z b,fun g => ?_⟩
    change (g.ofConv.comp (rightTransAlgHom z)) s * _ =
      (g.ofConv.comp (rightTransAlgHom z)) b
    rw [comp_rightTransAlgHom,← hb,← mul_apply_eq_comp,← map_mul,mul_inv_cancel_right]
  have htop : J = ⊤ := by
    by_contra h
    obtain ⟨M,_,hm⟩ := Ideal.exists_le_maximal J h
    obtain ⟨φ,hφ⟩ := exists_algHom_ker_eq_of_isMaximal (k := k) M
    obtain ⟨ψ,hψ⟩ := exists_algHom_ne_zero_of_isReduced (k := k) hs
    let g := toConv φ
    let x := toConv ψ
    have hm' := hm (ht (g⁻¹ * x))
    rw [← hφ] at hm'
    change (g.ofConv.comp (rightTransAlgHom (g⁻¹ * x))) s = 0 at hm'
    rw [comp_rightTransAlgHom,mul_inv_cancel_left] at hm'
    exact hψ hm'
  obtain ⟨b,hb⟩ := (show 1 ∈ J by rw [htop]; trivial)
  exact ⟨b,fun g => by simpa only [map_one,one_mul] using hb g⟩

end AlgebraicGeometry.GroupScheme
