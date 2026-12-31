import AlgGroups.Foundations.MatrixGroup.GLScalarEquiv
import AlgGroups.Structure.Rationality.GaloisAction
import AlgGroups.Structure.Tori.RegularMatrix.Conjugation

/-! # The Galois action on tangent matrices and the ambient vector space -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.StableTorus

open WeightFiltration
variable {F k A B : Type u} [Field F] [Field k] [Algebra F k] [IsAlgClosed k]
  [Algebra.IsAlgebraic F k] [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [_root_.IsReduced A] [CommRing B] [HopfAlgebra F B] [Algebra.FiniteType F B]
local notation:max "Gr" R:max => (k ⊗[F] R)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

private theorem tangent_twist (j : Gr B →ₐc[k] A) (hj : Function.Surjective j)
    (hs : (twistAction F k B).Stable (pull j).range)
    (γ : k ≃ₐ[F] k) (x : PointDerivation k A) :
    ∃ y : PointDerivation k A, ∀ b : Gr B, y (j (semi γ b)) = γ (x (j b)) := by
  have hk (b : Gr B) : j b = 0 ↔ b ∈ vanishingIdeal k (Gr B) (pull j).range := by
    refine ⟨fun hb => ?_,fun hb => eq_zero_of_forall_ofConv (k := k)
      fun z => hb _ ⟨z,rfl⟩⟩
    rintro _ ⟨z,rfl⟩
    change z.ofConv (j b) = 0
    rw [hb,map_zero]
  have sur (a : A) : ∃ b : Gr B, j (semi γ b) = a := by
    obtain ⟨b,rfl⟩ := hj a
    exact ⟨semi γ⁻¹ b,by rw [semi_inv]⟩
  have sur' := sur
  choose r hr using sur'
  let d : A → k := fun a => γ (x (j (r a)))
  have hd (b : Gr B) : d (j (semi γ b)) = γ (x (j b)) := by
    apply congrArg γ
    apply congrArg x
    rw [← sub_eq_zero,← map_sub,hk]
    have hm := (hk (semi γ (r (j (semi γ b)) - b))).mp (by rw [map_sub,map_sub,hr,sub_self])
    have h := stable_vanishing hs γ⁻¹ _ hm
    have he (a : Gr B) : semi γ⁻¹ (semi γ a) = a := by
      simpa only [inv_inv] using semi_inv γ⁻¹ a
    rwa [he] at h
  have hco (b : Gr B) : Coalgebra.counit (R := k) (j (semi γ b)) =
      γ (Coalgebra.counit (R := k) (j b)) := by
    have h := twist_semi γ (pull j 1) b
    rw [map_one,map_one] at h
    change (pull j 1).ofConv (semi γ b) = γ ((pull j 1).ofConv b)
    rw [map_one]
    exact h
  let D : A →ₗ[k] k := {
    toFun := d
    map_add' := by
      intro a b
      obtain ⟨a,rfl⟩ := sur a
      obtain ⟨b,rfl⟩ := sur b
      rw [← map_add,← map_add,hd,hd,hd,map_add,map_add,map_add]
    map_smul' := by
      intro t a
      obtain ⟨t,rfl⟩ := γ.surjective t
      obtain ⟨b,rfl⟩ := sur a
      rw [← map_smul,← semi_smul,hd,hd,map_smul,map_smul,smul_eq_mul,map_mul]
      rfl }
  refine ⟨⟨D,?_⟩,hd⟩
  intro a b
  obtain ⟨a,rfl⟩ := sur a
  obtain ⟨b,rfl⟩ := sur b
  change d _ = _ * d _ + d _ * _
  rw [← map_mul,← map_mul,hd,hd,hd,hco,hco,map_mul]
  have hl : x (j a * j b) = _ := x.leibniz (j a) (j b)
  rw [hl,map_add,map_mul,map_mul]
  rfl

variable {n : Type} [Fintype n] [DecidableEq n] (j : (k ⊗[F] GLHopf F n) →ₐc[k] A)
local notation "Pt" => WithConv (A →ₐ[k] k)

noncomputable def matrixModel : GLHopf k n →ₐc[k] A :=
  j.comp (GL.scalarEquiv F k n).toBialgHom

omit [IsAlgClosed k] [Algebra.IsAlgebraic F k] [Algebra.FiniteType k A] [_root_.IsReduced A] in
theorem matrixModel_coord (i l : n) :
    matrixModel j (glX k n i l) = j (1 ⊗ₜ[F] glX F n i l) := by
  change j ((GL.scalarEquiv F k n) _) = _
  rw [GL.scalarEquiv_glX]

omit [IsAlgClosed k] [Algebra.IsAlgebraic F k] [Algebra.FiniteType k A] [_root_.IsReduced A] in
theorem ptMatrix_twist (γ : k ≃ₐ[F] k) {x y : Pt} (he : pull j y = twist γ (pull j x)) :
    ptMatrix (matrixModel j) y = γ.mapMatrix (ptMatrix (matrixModel j) x) := by
  ext i l
  change y.ofConv (matrixModel j (glX k n i l)) = γ (x.ofConv (matrixModel j (glX k n i l)))
  rw [matrixModel_coord]
  change (pull j y).ofConv _ = γ ((pull j x).ofConv _)
  rw [he,twist_apply]

theorem space_twist (hj : Function.Surjective j)
    (hs : (twistAction F k (GLHopf F n)).Stable (pull j).range)
    (γ : k ≃ₐ[F] k) {X : Matrix n n k} (hx : X ∈ space (matrixModel j)) :
    γ.mapMatrix X ∈ space (matrixModel j) := by
  intro g
  obtain ⟨z,hz⟩ := hs γ⁻¹ _ ⟨g,rfl⟩
  have he : pull j g = twist γ (pull j z) := by
    rw [hz,twistAction_act,twist_mul,mul_inv_cancel,twist_one]
  have hi : pull j g⁻¹ = twist γ (pull j z⁻¹) := by rw [map_inv,map_inv,map_inv,he]
  obtain ⟨x,hex⟩ := hx z
  obtain ⟨y,hy⟩ := tangent_twist j hj hs γ x
  refine ⟨y,?_⟩
  rw [act_apply,ptMatrix_twist j γ he,ptMatrix_twist j γ hi,← map_mul,← map_mul,← map_sub,
    ← act_apply,← hex]
  ext i l
  change tangent (matrixModel j) y i l = γ (tangent (matrixModel j) x i l)
  rw [tangent_apply,tangent_apply,matrixModel_coord]
  simpa only [semi_tmul,map_one] using hy (1 ⊗ₜ[F] glX F n i l)

end AlgebraicGeometry.GroupScheme.StableTorus
