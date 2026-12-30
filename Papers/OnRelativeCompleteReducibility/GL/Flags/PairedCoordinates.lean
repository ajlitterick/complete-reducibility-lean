import Papers.OnRelativeCompleteReducibility.GL.Flags.Complements
import Papers.OnRelativeCompleteReducibility.Opposition.CommonLevi

/-! # Rational coordinates for a pair of parabolics, including opposition -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
  {F D : Set (Submodule k (n → k))} {U W : Submodule k (n → k)}
  {H P Q : Subgroup (Pt k n)}

lemma map_conj_cancel (g : Pt k n) (P : Subgroup (Pt k n)) :
    (P.map (MulAut.conj g).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom = P := by
  rw [Subgroup.map_map]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa [MulAut.conj_apply,mul_assoc] using hy
  · intro hx
    exact ⟨x,hx,by simp [MulAut.conj_apply,mul_assoc]⟩

lemma parabolic_of_conj (g : WithConv (GLHopf k n →ₐ[k] k))
    (c : Cocharacter k (Spec[k] (GLHopf k n)))
    (hr : P.map (MulAut.conj (Spec.mapMulEquiv g)).toMonoidHom = dynamicParabolic k _ c) :
    P = dynamicParabolic k _ (cocharConj g⁻¹ c) := by
  rw [← parabolic_conj, ← hr, map_inv, map_conj_cancel]

lemma map_of_coordinates (hp : IsRParabolic k _ P) (g : WithConv (GLHopf k n →ₐ[k] k))
    (w : n → ℤ) (he : ∀ W, W ∈ steps P ↔ W ≠ ⊥ ∧ W ≠ ⊤ ∧
      ∃ m, W = move (Spec.mapMulEquiv g) (levelGE k w m)) :
    P.map (MulAut.conj (Spec.mapMulEquiv g⁻¹)).toMonoidHom =
      dynamicParabolic k _ (cocharOfWeights k w) := by
  have h := (steps_eq_iff ⟨_,rfl⟩ hp).mp (steps_of_coordinates g w he)
  rw [← h,← parabolic_conj,map_inv,map_conj_cancel]

/-- Any two parabolics are coordinate parabolics in one basis. -/
lemma pair_coordinates (hp : IsRParabolic k _ P) (hq : IsRParabolic k _ Q) :
    ∃ (g : WithConv (GLHopf k n →ₐ[k] k)) (w v : n → ℤ),
      P.map (MulAut.conj (Spec.mapMulEquiv g)).toMonoidHom =
        dynamicParabolic k _ (cocharOfWeights k w) ∧
      Q.map (MulAut.conj (Spec.mapMulEquiv g)).toMonoidHom =
        dynamicParabolic k _ (cocharOfWeights k v) := by
  have a := (isStepFlag_steps hp).endpoints
  have b := (isStepFlag_steps hq).endpoints
  obtain ⟨B,hB⟩ := Submodule.exists_pair_adapted_basis (Pi.basisFun k n)
    (Submodule.chain_finite a) a (Submodule.chain_finite b) b
  obtain ⟨g,hg⟩ := basis_point B
  obtain ⟨p,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := GLHopf k n) (T := k)).surjective g
  obtain ⟨w,hw⟩ := (isStepFlag_steps hp).weights_of_basis B _ hg fun W h => hB W (.inl h)
  obtain ⟨v,hv⟩ := (isStepFlag_steps hq).weights_of_basis B _ hg fun W h => hB W (.inr h)
  exact ⟨p⁻¹,w,v,map_of_coordinates hp p w hw,map_of_coordinates hq p v hv⟩

lemma opposite_neg (c : Cocharacter k (Spec[k] (GLHopf k n))) :
    Opposite (steps (dynamicParabolic k _ c)) (steps (dynamicParabolic k _ c.neg)) := by
  obtain ⟨g, w, he⟩ := diagonalize c
  rw [← opposite_conj (Spec.mapMulEquiv g), parabolic_conj, parabolic_conj,
    ← cocharConj_neg, he, neg_cocharOfWeights]
  exact opposite_weights w

theorem opposite_iff_signed (hp : IsRParabolic k _ P) (hq : IsRParabolic k _ Q) :
    Opposite (steps P) (steps Q) ↔
      ∃ c : Cocharacter k (Spec[k] (GLHopf k n)),
        P = dynamicParabolic k _ c ∧ Q = dynamicParabolic k _ c.neg := by
  constructor
  · intro h
    obtain ⟨g, w, v, he, hf⟩ := pair_coordinates hp hq
    have ho := (opposite_conj (Spec.mapMulEquiv g)).mpr h
    rw [he, hf, opposite_weights_iff] at ho
    refine ⟨_,parabolic_of_conj g _ he,?_⟩
    rw [cocharConj_neg,neg_cocharOfWeights]
    exact parabolic_of_conj g _ (hf.trans ho)
  · rintro ⟨c,rfl,rfl⟩
    exact opposite_neg c

end AlgebraicGeometry.GroupScheme.«GL»
