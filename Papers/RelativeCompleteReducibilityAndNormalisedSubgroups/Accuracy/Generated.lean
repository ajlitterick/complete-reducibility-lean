import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Monomial
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Preliminaries.GenericTuples

/-! # Matrix generation for the domain issue in Remark 2.2 -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2]
local notation "S" => slGroupIdeal k (Fin 2)
local notation "A" => GLHopf k (Fin 2) ⧸ S
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "T" => slTorusIdeal k 1
local notation "D" => killSubgroup (k := k) T
local notation "q" => Bialgebra.Quotient.mkBialgHom (R := k) S
local notation "M" => Matrix (Fin 2) (Fin 2) k

open MatrixTuple
local notation "e" => Spec.mapMulEquiv (R := k) («S» := A) («T» := k)

omit [IsAlgClosed k] [CharP k 2] in
private theorem represented (x : Pt) : matrix q (e x) = (mat x).val :=
  Matrix.ext fun i j => RelativeOrbit.mat_entry q x i j

omit [IsAlgClosed k] [CharP k 2] in
private theorem full (B : Subalgebra k M) {a b : k} (hab : a ≠ b)
    (hd : !![a,0;0,b] ∈ B) (hs : !![(0 : k),1;1,0] ∈ B) : B = ⊤ := by
  have h₀₀ : !![(1 : k),0;0,0] ∈ B := by
    have he : (a-b)⁻¹ • (!![a,0;0,b] - b • (1 : M)) = !![1,0;0,0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [inv_mul_cancel₀ (sub_ne_zero.mpr hab)]
    exact he ▸ B.smul_mem (B.sub_mem hd (B.smul_mem B.one_mem b)) (a-b)⁻¹
  have h₁₁ : !![(0 : k),0;0,1] ∈ B := by
    have he : (1 : M) - !![1,0;0,0] = !![0,0;0,1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    exact he ▸ B.sub_mem B.one_mem h₀₀
  have h₀₁ : !![(0 : k),1;0,0] ∈ B := by
    have he : !![(1 : k),0;0,0] * !![0,1;1,0] = !![0,1;0,0] := by
      rw [Matrix.mul_fin_two]
      simp
    exact he ▸ B.mul_mem h₀₀ hs
  have h₁₀ : !![(0 : k),0;1,0] ∈ B := by
    have he : !![(0 : k),0;0,1] * !![0,1;1,0] = !![0,0;1,0] := by
      rw [Matrix.mul_fin_two]
      simp
    exact he ▸ B.mul_mem h₁₁ hs
  refine top_unique fun X _ => ?_
  have hx : X = X 0 0 • !![(1 : k),0;0,0] + X 0 1 • !![(0 : k),1;0,0] +
      (X 1 0 • !![(0 : k),0;1,0] + X 1 1 • !![(0 : k),0;0,1]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  exact hx.symm ▸ B.add_mem (B.add_mem (B.smul_mem h₀₀ _) (B.smul_mem h₀₁ _))
    (B.add_mem (B.smul_mem h₁₀ _) (B.smul_mem h₁₁ _))

/-- A diagonal with distinct eigenvalues and a coordinate swap generate
all matrix units. Adjoining an upper transvection therefore leaves the
algebra unchanged but places an entry outside the normaliser. -/
theorem tuple_outside (H : Subgroup (Points (Spec[k] A) (baseSpec k)))
    (hH : H.comap (e).toMonoidHom = normalizer (D : Set Pt)) :
    ∃ v : Fin 3 → Points (Spec[k] A) (baseSpec k),
      generated k q (H : Set _) = ⊤ ∧ IsGenericTuple k A H v ∧ v 2 ∉ H := by
  obtain ⟨d,a,b,hab,hd,hdm⟩ := regular_diagonal (k := k)
  obtain ⟨s,hs,hsm⟩ := swap_normalizer (k := k)
  obtain ⟨x,hx,_⟩ := upper_transvection (1 : k)
  let v : Fin 3 → Points (Spec[k] A) (baseSpec k) := ![e d,e s,e x]
  have gen (X : Set (Points (Spec[k] A) (baseSpec k))) (h₀ : e d ∈ X) (h₁ : e s ∈ X) :
      generated k q X = ⊤ := by
    apply full _ hab
    · exact Algebra.subset_adjoin ⟨e d,h₀,(represented d).trans hdm⟩
    · exact Algebra.subset_adjoin ⟨e s,h₁,(represented s).trans hsm⟩
  have htop := gen H (show d ∈ H.comap (e).toMonoidHom by rw [hH];exact le_normalizer hd)
    (show s ∈ H.comap (e).toMonoidHom by rw [hH];exact hs)
  refine ⟨v,htop,⟨2,q,Ideal.Quotient.mk_surjective,?_⟩,?_⟩
  · exact (gen (Set.range v) ⟨0,rfl⟩ ⟨1,rfl⟩).trans htop.symm
  · change x ∉ H.comap (e).toMonoidHom
    rw [hH]
    intro he
    have hz := row_zero he 0
    simp [hx] at hz

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy
