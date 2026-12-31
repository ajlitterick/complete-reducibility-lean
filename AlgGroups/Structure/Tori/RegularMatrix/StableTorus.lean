import AlgGroups.Structure.Disconnected.FiniteAction.ImageLift
import AlgGroups.Structure.Rationality.TangentAction
import AlgGroups.Structure.Tori.RegularMatrix.RegularPoint

/-! # Galois-stable maximal tori over infinite fields -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct Matrix
universe u
namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  [IsAlgClosed k] [Algebra.IsAlgebraic F k]
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f

namespace StableTorus

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {n : Type} [Fintype n] [DecidableEq n] (m : GLHopf k n →ₐc[k] A)
local notation "Mat" => Matrix n n k
local notation "Pt" => WithConv (A →ₐ[k] k)

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
private theorem fixed_conjugate (g x : Pt) (X : Mat) :
    act m x (act m g X) = act m g X ↔ g⁻¹ * x * g ∈ stabilizer m X := by
  change _ ↔ act m (g⁻¹ * x * g) X = X
  constructor
  · intro h
    rw [act_mul,act_mul,h,← act_mul,inv_mul_cancel,act_one]
  intro h
  simpa only [← act_mul,mul_inv_cancel_left,mul_assoc] using congrArg (act m g) h

private theorem stable_conjugate
    (j : (k ⊗[F] GLHopf F n) →ₐc[k] A)
    (hs : (twistAction F k (GLHopf F n)).Stable (pull j).range)
    (I : Ideal A) [I.IsHopfIdeal k] (ht : IsMaxTorusIdeal k A I)
    (g : Pt) (X : Mat) (hx : X ∈ fixed (matrixModel j) (V I))
    (hi : (V I).relIndex (stabilizer (matrixModel j) X) ≠ 0)
    (he : ∀ γ : k ≃ₐ[F] k, γ.mapMatrix (act (matrixModel j) g X) = act (matrixModel j) g X) :
    ∃ (J : Ideal A) (_ : J.IsHopfIdeal k), IsMaxTorusIdeal k A J ∧
      (twistAction F k (GLHopf F n)).Stable ((V J).map (pull j)) := by
  let J := Ideal.comap (conjAlgEquiv g).toRingHom I
  have ht' : IsMaxTorusIdeal k A J := ht.conj g
  have : J.IsHopfIdeal k := ht'.isHopfIdeal
  have := ht'.isDomain
  have hj (x : Pt) : x ∈ V J ↔ g⁻¹ * x * g ∈ V I := by
    rw [mem_killSubgroup_iff,mem_killSubgroup_iff]
    exact killsIdeal_comap_conjAlgEquiv_iff g x I
  refine ⟨J,inferInstance,ht',?_⟩
  rintro γ _ ⟨x,hx',rfl⟩
  let d := (V I).relIndex (stabilizer (matrixModel j) X)
  obtain ⟨u,hu,rfl⟩ := CentreQuotient.exists_pow_eq_of_killsIdeal_torus J ht'.isTorus
    d.factorial (Nat.factorial_pos d) x ((mem_killSubgroup_iff _ _).mp hx')
  have hfix := (fixed_conjugate (matrixModel j) g u X).mpr
    (hx.2 _ ((hj _).mp ((mem_killSubgroup_iff _ _).mpr hu)))
  obtain ⟨y,hy⟩ := hs γ _ ⟨u,rfl⟩
  have hy' : g⁻¹ * y * g ∈ stabilizer (matrixModel j) X := by
    apply (fixed_conjugate _ _ _ _).mp
    apply (act_fixed _ _ _).mpr
    rw [ptMatrix_twist j γ hy,← he γ,← map_mul,← map_mul,(act_fixed _ _ _).mp hfix]
  have hy'' := (pow_mem_of_relIndex_ne_zero_of_dvd hi hy' (n := d.factorial)
    (fun _ => Nat.dvd_factorial)).1
  refine ⟨y ^ d.factorial,(hj _).mpr ?_,?_⟩
  · have h := map_pow (MulAut.conj g⁻¹) y d.factorial
    simp only [MulAut.conj_apply,inv_inv] at h
    rwa [h]
  rw [map_pow,hy,map_pow,map_pow]

theorem stable_tori [Infinite F] (n : ℕ) :
    StableTori (twistAction F k (GLHopf F (Fin n))) := by
  intro D _ _ _ _ j hj hr hs
  obtain ⟨I,ht⟩ := exists_isMaxTorusIdeal (k := k) D
  have := ht.isHopfIdeal
  have := ht.isDomain
  have hm : Function.Surjective (matrixModel j) := hj.comp (GL.scalarEquiv F k (Fin n)).surjective
  obtain ⟨g,X,hx,hreg,he⟩ := regular_point (matrixModel j) I hr ht F hm
    (fun γ _ => space_twist j hj hs γ)
  exact stable_conjugate j hs I ht g X hx (stabilizer_index _ _ _ _ hx hreg) he

end StableTorus

end AlgebraicGeometry.GroupScheme
