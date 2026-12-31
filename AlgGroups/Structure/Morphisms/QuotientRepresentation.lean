import AlgGroups.Foundations.Algebra.DescentDenominator
import AlgGroups.Structure.Kempf.RationalRep
import AlgGroups.Structure.Morphisms.MatrixCoefficients
import AlgGroups.Structure.Morphisms.QuotientFibres

/-!
# Descent of a rational representation through a quotient

The scheme kernel must be reduced when triviality is tested only on
geometric points. This is automatic for the quotient by a reduced closed
subgroup. A mere set-theoretic quotient on geometric points would allow
Frobenius.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct
universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] [IsAlgClosed k]
  [Algebra.FiniteType k A] [Algebra.FiniteType k B]
  [_root_.IsReduced A] [_root_.IsReduced B]
  {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

private theorem rational_of_surjective_pull
    (f : B →ₐc[k] A) (hs : Function.Surjective (pull f))
    [_root_.IsReduced (A ⧸ kerIdeal f)] (σ : Representation k (Pt B) V)
    (hσ : IsRational (σ.comp (pull f) : Representation k (Pt A) V)) :
    IsRational σ := by
  let _ : Algebra B A := f.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower k B A :=
    .of_algebraMap_eq fun x => (f.toAlgHom.commutes x).symm
  have hi : Function.Injective (algebraMap B A) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra h
    obtain ⟨φ,hφ⟩ := exists_algHom_ne_zero_of_isReduced (k := k) h
    obtain ⟨z,hz⟩ := hs (toConv φ)
    apply hφ
    change (toConv φ).ofConv x = 0
    rw [← hz]
    change z.ofConv (algebraMap B A x) = 0
    rw [hx,map_zero]
  intro l v
  let e := Module.finBasis k V
  choose a ha using fun i => hσ l (e i)
  change ∀ i g, l (σ (pull f g) (e i)) = g.ofConv (a i) at ha
  have ht (i) : a i ⊗ₜ[B] (1 : A) = (1 : A) ⊗ₜ[B] a i := by
    apply invariant_tensor f (fun _ => rfl)
    intro g r hr
    rw [← ha,← ha,map_mul,MonoidHom.mem_ker.mp hr,mul_one]
  obtain ⟨s,hs',hd⟩ :=
    coefficients_local hi _ (identityComponentIdeal_mem_minimalPrimes k B) a ht
  refine rational_of_common_denominator σ l s (fun h => hs' (h ▸ Ideal.zero_mem _)) ?_ v
  choose b hb using hd
  intro w
  refine ⟨∑ i, e.repr w i • b i,fun g => ?_⟩
  obtain ⟨z,rfl⟩ := hs g
  conv_lhs => rw [← e.sum_repr w]
  rw [map_sum,map_sum,Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,ha,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm]
  change _ * (z.ofConv (algebraMap B A s) * z.ofConv (a i)) =
    _ * z.ofConv (algebraMap B A (b i))
  rw [← map_mul,hb]

omit [FiniteDimensional k V] [IsAlgClosed k] in
/-- A representation of points trivial on the kernel factors as a
representation of the quotient group of points. -/
theorem point_quotient_representation {D Q : Type u} [Group D] [Group Q]
    (q : D →* Q) (hs : Function.Surjective q)
    (ρ : Representation k D V) (hk : ∀ g ∈ q.ker, ρ g = 1) :
    ∃ σ : Representation k Q V, ∀ g, σ (q g) = ρ g := by
  let φ (g : Q) := ρ (Function.surjInv hs g)
  have he (g : D) : φ (q g) = ρ g := by
    let r := Function.surjInv hs (q g)
    have h : g⁻¹ * r ∈ (q).ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,show q r = q g from
        Function.surjInv_eq hs _,inv_mul_cancel]
    change ρ r = ρ g
    calc
      ρ r = ρ (g * (g⁻¹ * r)) := by rw [mul_inv_cancel_left]
      _ = ρ g := by rw [map_mul,hk _ h,mul_one]
  let σ : Representation k (Q) V :=
    { toFun := φ
      map_one' := by rw [← (q).map_one,he,map_one]
      map_mul' := by
        intro x y
        obtain ⟨a,rfl⟩ := hs x
        obtain ⟨b,rfl⟩ := hs y
        rw [← map_mul,he,he,he,map_mul] }
  exact ⟨σ,he⟩

/-- A finite-dimensional rational representation trivial on the reduced
kernel descends to the quotient. -/
theorem rational_quotient
    (f : B →ₐc[k] A) (hs : Function.Surjective (pull f))
    (hr : kerIdeal f = vanishingIdeal k A (pull f).ker)
    (ρ : Representation k (Pt A) V) (hρ : IsRational ρ)
    (hk : ∀ g ∈ (pull f).ker, ρ g = 1) :
    ∃ σ : Representation k (Pt B) V, IsRational σ ∧ ∀ g, σ (pull f g) = ρ g := by
  have : _root_.IsReduced (A ⧸ kerIdeal f) := by rw [hr]; infer_instance
  obtain ⟨σ,he⟩ := point_quotient_representation (pull f) hs ρ hk
  refine ⟨σ,rational_of_surjective_pull f hs σ ?_,he⟩
  rwa [show (σ.comp (pull f) : Representation k (Pt A) V) = ρ from MonoidHom.ext he]

end AlgebraicGeometry.GroupScheme
