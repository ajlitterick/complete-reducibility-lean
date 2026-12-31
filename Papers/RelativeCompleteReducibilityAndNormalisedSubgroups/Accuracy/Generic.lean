import AlgGroups.Structure.Morphisms.NormaliserPoints
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Generated
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Quotient

/-! # A prescribed generic tuple for which no lengthening lies in the quotient domain -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2]
local notation:max "ev" X:max => Spec.mapMulEquiv (R := k) (S := X) (T := k)
local notation "S" => slGroupIdeal k (Fin 2)
local notation "A" => GLHopf k (Fin 2) ⧸ S
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "T" => slTorusIdeal k 1
local notation "D" => killSubgroup (k := k) T
local notation:max "inc" I:max => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A T
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk T) (identityComponentIdeal k (A ⧸ T))
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "Cₙ" => Subgroup.comap (inc Rₙ) (centraliserPoints k I₀)

local notation "q" => Bialgebra.Quotient.mkBialgHom (R := k) S
local notation "j" => affinePoints (k := k)
  (Bialgebra.Quotient.mkBialgHom (R := k) Rₙ)
local notation "X₀" => ClosedSubgroupScheme.pointsSubgroup
  (ClosedSubgroupScheme.identityComponent k A Kₛ) (baseSpec k)

omit [CharP k 2] in
private theorem domain_points : (j).range.comap (ev A).toMonoidHom = normalizer (D : Set Pt) := by
  rw [← normaliser_range]
  ext x
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ := (ev (A ⧸ Rₙ)).surjective z
    rw [affinePoints_apply] at hz
    exact ⟨y,(ev A).injective hz⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,affinePoints_apply _ y⟩

omit [CharP k 2] in
private theorem domain_normalizer : (j).range = normalizer X₀ := by
  obtain ⟨_,f,_⟩ := comap_mk_hopfIdeal_properties (k := k) T (identityComponentIdeal k (A ⧸ T))
  have : IsDomain (A ⧸ I₀) := isDomain_of_bialgEquiv f
  have : (I₀).IsHopfIdeal k :=
    (comap_mk_hopfIdeal_properties (k := k) T (identityComponentIdeal k (A ⧸ T))).1
  have same (J : Ideal A) [J.IsHopfIdeal k] (hj : J = I₀) :
      ClosedSubgroupScheme.ofHopfIdeal k A J = ClosedSubgroupScheme.ofHopfIdeal k A I₀ := by
    subst J
    rfl
  have he : (Kₛ).identityComponent k A = ClosedSubgroupScheme.ofHopfIdeal k A I₀ :=
    same _ (component_ideal T)
  rw [he]
  exact transport_normaliser I₀

variable (k) in
/-- In SL₂ take K the diagonal torus and H its full normaliser. A generic
three-tuple for H can contain an entry outside H. No extension of that
tuple has a lift along the inclusion of the quotient domain N into G. -/
theorem remark_2_2_counterexample :
    IsReductive k (Spec[k] A) ∧ IsMaxTorusIdeal k A T ∧ IsReductive k (Spec[k] (A ⧸ T)) ∧
    (j).range = normalizer X₀ ∧
    (∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra k B) (_ : Algebra.FiniteType k B)
      (_ : _root_.IsReduced B) (π : B →ₐc[k] (A ⧸ Rₙ)),
      Function.Surjective (pull π) ∧ (pull π).ker = Cₙ ∧
      kerIdeal π = vanishingIdeal k (A ⧸ Rₙ) (pull π).ker) ∧
    MatrixTuple.generated k q ((j).range : Set _) = ⊤ ∧
    ∃ v : Fin 3 → Points (Spec[k] A) (baseSpec k),
      IsGenericTuple k A (j).range v ∧ v 2 ∉ (j).range ∧
      ∀ (m : ℕ) (w : Fin m → Points (Spec[k] A) (baseSpec k)),
        ¬ ∃ z : Fin (3 + m) → Points (Spec[k] (A ⧸ Rₙ)) (baseSpec k),
          ∀ i, j (z i) = Fin.append v w i := by
  obtain ⟨v,ht,hv,hout⟩ := tuple_outside (j).range domain_points
  refine ⟨isReductive_sl k 2,isMaxTorusIdeal_slTorus k 1,torus_reductive,domain_normalizer,
    exists_lie_quotient T torus_reductive,ht,v,hv,hout,?_⟩
  rintro m w ⟨z,hz⟩
  exact hout ⟨z (Fin.castAdd m 2),by rw [hz,Fin.append_left]⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy
