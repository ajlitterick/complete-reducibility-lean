import Papers.OnRelativeCompleteReducibility.Rationality.Descent.EqualRadicals

/-! # Enlargements which agree on the identity component -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  {c d : Cocharacter k (Spec[k] A)}
  {P Q H : Subgroup (Points (Spec[k] A) (baseSpec k))}

variable [Algebra.FiniteType k A]

variable (k A) in
/-- Only components may be added. -/
def ComponentExtension (P Q : Subgroup (Points (Spec[k] A) (baseSpec k))) : Prop :=
  P ≤ Q ∧ Q ⊓ (identityComponent k A).pointsSubgroup (baseSpec k) ≤ P

theorem ComponentExtension.eq (h : ComponentExtension k A P Q) :
    P ⊓ (identityComponent k A).pointsSubgroup (baseSpec k) =
      Q ⊓ (identityComponent k A).pointsSubgroup (baseSpec k) :=
  le_antisymm (inf_le_inf_right _ h.1) (le_inf h.2 inf_le_right)

theorem ComponentExtension.eval (h : ComponentExtension k A P Q)
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ Q) (t : kˣ) :
    Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ P :=
  h.2 ⟨hc t, (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal (identityComponentIdeal k A) _).mpr
    ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp
      (cocharFactorsThrough_identityComponentIdeal' c) t)⟩

theorem ComponentExtension.inf_levi (hG : IsReductive k (Spec[k] A))
    (h : ComponentExtension k A (dynamicParabolic k A c) (dynamicParabolic k A d))
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A c) d) :
    dynamicParabolic k A c ⊓ dynamicLevi k A d = dynamicLevi k A c := by
  have hm : CocharFactorsThrough (dynamicLeviIdeal k A d.neg) c := by
    rw [dynamicLeviIdeal_neg]
    exact hd.levi_symm
  have hl := (isRLevi_inf_iff_inf_identityComponent_eq_neg hG hm).mpr (by
    rw [Cocharacter.neg_involutive]; exact h.eq)
  rw [inf_comm] at hl
  refine le_antisymm ?_ (le_inf (dynamicLevi_le_dynamicParabolic _ _ _)
    (dynamicLevi_le_of_dynamicParabolic_le hG hd h.1))
  apply le_trans _ (dynamicParabolic_inf_le_dynamicLevi_of_isRLevi hG c hm.eval_mem_parabolic hl)
  exact inf_le_inf_left _ ((dynamicLevi_neg d).ge.trans (dynamicLevi_le_dynamicParabolic _ _ _))

theorem ComponentExtension.inf_opposite (hG : IsReductive k (Spec[k] A))
    (h : ComponentExtension k A (dynamicParabolic k A c) (dynamicParabolic k A d))
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A c) d) :
    dynamicParabolic k A c.neg ⊓ dynamicParabolic k A d ≤ dynamicLevi k A c := by
  have hm : CocharFactorsThrough (dynamicLeviIdeal k A c.neg) d := by
    rw [dynamicLeviIdeal_neg]
    exact hd
  have hl := (isRLevi_inf_iff_inf_identityComponent_eq_neg hG hm).mpr (by
    rw [Cocharacter.neg_involutive]; exact h.eq.symm)
  rw [← dynamicLevi_neg c]
  exact dynamicParabolic_inf_le_dynamicLevi_of_isRLevi hG _ hm.levi_symm.eval_mem_parabolic hl

/-- The opposite of the smaller parabolic uses its own Levi and the
negative unipotent subgroup of the larger parabolic. -/
theorem ComponentExtension.opposite_decomp (hG : IsReductive k (Spec[k] A))
    (h : ComponentExtension k A (dynamicParabolic k A c) (dynamicParabolic k A d))
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A c) d)
    (z : Points (Spec[k] A) (baseSpec k)) (hz : z ∈ dynamicParabolic k A c.neg) :
    ∃ x ∈ dynamicLevi k A c, ∃ y ∈ dynamicUnipotent k A d.neg, x * y = z := by
  have hle := dynamicParabolic_neg_le hG hd h.1
  have hu := BMR.dynamicUnipotent_le_of_dynamicParabolic_le hG _ _ hle
  obtain ⟨⟨x, y⟩, he, -⟩ := dynamicParabolic_decomp k A d.neg (hle hz)
  change z = x.val * y.val at he
  have hx : x.val ∈ dynamicParabolic k A c.neg := by
    rw [eq_mul_inv_of_mul_eq he.symm]
    exact mul_mem hz (inv_mem (hu y.property))
  exact ⟨x, h.inf_opposite hG hd ⟨hx, dynamicLevi_le_dynamicParabolic k A d
    ((dynamicLevi_neg d).le x.property)⟩, y, y.property, he.symm⟩

end AlgebraicGeometry.GroupScheme
