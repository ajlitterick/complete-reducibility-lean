import AlgGroups.Structure.Isogeny.Root
import AlgGroups.Structure.Kempf.RationalRep

/-! # Recovering the full ideal of a line stabiliser from projection coefficients -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.SmoothQuotient

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [_root_.IsReduced A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

variable {B W : Type u} [CommRing B] [HopfAlgebra k B] [AddCommGroup W] [Module k W]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A] in
private theorem vanishes_at_one (π : B →ₐc[k] A) (a : B)
    (h : (1 : Pt A).ofConv (π a) = 0) : π a ∈ kerIdeal π := by
  change (pull π 1).ofConv a = 0 at h
  rw [map_one] at h
  exact Ideal.mem_map_of_mem _ (show a ∈
    RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom from h)

/-- For any coordinate vanishing on the distinguished line, write its
value on g·v as a linear combination of coefficients of g·e. Here e is
a projection onto the line and (g·e)(g·v) = g·v. -/
theorem coefficient_in_kernel [FiniteDimensional k W] (π : B →ₐc[k] A)
    (ρ : Representation k (Pt A) W) (hρ : IsRational ρ)
    (v : W) (e : Module.End k W) (he : e v = v)
    (ℓ : Module.Dual k W) (hz : ∀ w, ℓ (e w) = 0)
    (hp : ∀ w, ∃ a : B, ∀ g, ℓ (((ρ.linHom ρ) g e) w) = g.ofConv (π a))
    (f : A) (hf : ∀ g, ℓ (ρ g v) = g.ofConv f) : f ∈ kerIdeal π := by
  let b := Module.finBasis k W
  choose a ha using fun i => hp (b i)
  choose c hc using fun i => hρ (b.coord i) v
  have hm (i) : π (a i) ∈ kerIdeal π := by
    apply vanishes_at_one
    rw [← ha,map_one]
    exact hz _
  have hid : f = ∑ i, c i * π (a i) := by
    apply sub_eq_zero.mp
    apply eq_zero_of_forall_ofConv (k := k)
    intro g
    have hg : (ρ.linHom ρ) g e (ρ g v) = ρ g v := by
      rw [Representation.linHom_apply,LinearMap.comp_apply,LinearMap.comp_apply,
        ← mul_apply_eq_comp (ρ g⁻¹) (ρ g),← map_mul,inv_mul_cancel,map_one]
      exact congrArg (ρ g) he
    rw [map_sub,sub_eq_zero,← hf,← hg]
    rw [← b.sum_repr (ρ g v)]
    simp only [map_sum,map_smul,map_mul,smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) (hc i g) (ha i g)
  rw [hid]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hm i)

end AlgebraicGeometry.GroupScheme.SmoothQuotient
