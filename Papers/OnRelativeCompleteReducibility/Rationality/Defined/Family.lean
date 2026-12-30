import Papers.OnRelativeCompleteReducibility.Rationality.Descent.Criterion
import Papers.OnRelativeCompleteReducibility.Parabolics.ComponentExtension

/-! # The alternative family in Remark 5.8

A parabolic may be defined over F without being representable by an
F-cocharacter of K. Work with its F-defined Levi subgroups directly.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

section Families

variable (F) (K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀)))

def IsDefinedParabolic (P : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  IsRelativeRParabolic k (k ⊗[F] A₀) K P ∧ IsDefinedOver F P

def DefinedWitness (P H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  ∃ a : Cocharacter k K.carrier, P = dynamicParabolic k (k ⊗[F] A₀) (K.cocharacter k a) ∧
    IsDefinedOver F (dynamicLevi k (k ⊗[F] A₀) (K.cocharacter k a)) ∧
    H ≤ dynamicLevi k (k ⊗[F] A₀) (K.cocharacter k a)

def DefinedPartner (P Q : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  IsRelativeParabolicPartner k (k ⊗[F] A₀) K P Q ∧ IsDefinedOver F P ∧ IsDefinedOver F Q

def IsMaximalDefinedParabolic (P : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  Maximal (fun Q => IsDefinedParabolic F K Q ∧ Q ≠ ⊤) P

def maximalDefinedOvergroups (P : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Set (Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) :=
  {Q | IsMaximalDefinedParabolic F K Q ∧ P ≤ Q}

def IsReconstructedDefinedParabolic (P : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  IsDefinedParabolic F K P ∧ P = sInf (maximalDefinedOvergroups F K P)

end Families

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

theorem IsMaximalDefinedParabolic.reconstructed (h : IsMaximalDefinedParabolic F K P) :
    IsReconstructedDefinedParabolic F K P :=
  ⟨h.prop.1, le_antisymm (le_sInf fun _ h => h.2)
    (sInf_le (show P ∈ maximalDefinedOvergroups F K P from ⟨h, le_rfl⟩))⟩

theorem DefinedPartner.symm (h : DefinedPartner F K P Q) : DefinedPartner F K Q P :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

theorem DefinedPartner.left (h : DefinedPartner F K P Q) : IsDefinedParabolic F K P :=
  ⟨h.1.left, h.2.1⟩

theorem DefinedPartner.right (h : DefinedPartner F K P Q) : IsDefinedParabolic F K Q :=
  h.symm.left

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

/-- A defined parabolic admits a rational extension that adds only components. -/
theorem IsDefinedParabolic.extend (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) (hp : IsDefinedParabolic F K P) :
    ∃ Q, IsRationalParabolic F K Q ∧ ComponentExtension k (k ⊗[F] A₀) P Q := by
  obtain ⟨⟨a, rfl⟩, h⟩ := hp
  obtain ⟨d, hd, -, hle, hu⟩ := exists_rational_enlargement hG hK a h
  exact ⟨_, ⟨d, hd, rfl⟩, hle, (parabolic_inf_identityComponent_eq_of_unipotent_le hG hle
    hu.le).ge.trans inf_le_left⟩

/-- Alignment for a defined smaller member and a rational larger member.
The chosen rational cocharacter centralises the whole prescribed Levi. -/
theorem IsRationalParabolic.align_defined (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hq : IsRationalParabolic F K Q) {a : Cocharacter k K.carrier}
    (hl : IsDefinedOver F (dynamicLevi k (k ⊗[F] A₀) (K.cocharacter k a)))
    (h : dynamicParabolic k (k ⊗[F] A₀) (K.cocharacter k a) ≤ Q) :
    RationalWitness F K Q (dynamicLevi k (k ⊗[F] A₀) (K.cocharacter k a)) := by
  obtain ⟨b, hb, hcomm⟩ := hq.geometric.exists_cocharacter_in_levi_of_le h
  refine hq.descend_witness hG hl (c := K.cocharacter k a) (fun t => ?_) h
    ⟨b, hb, dynamicLevi_le_of_dynamicParabolic_le hG hcomm (h.trans hb.le)⟩
  exact (killsIdeal_levi_iff_mem _ _).mp ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp
    (cocharFactorsThrough_dynamicLeviIdeal _) t)

/-- Transfer a witness to any rational overgroup. -/
theorem DefinedWitness.extend (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (h : DefinedWitness F K P H) (hq : IsRationalParabolic F K Q) (hle : P ≤ Q) :
    RationalWitness F K Q H := by
  obtain ⟨a, rfl, hl, hh⟩ := h
  exact (hq.align_defined hG hl hle).mono hh

end AlgebraicGeometry.GroupScheme
