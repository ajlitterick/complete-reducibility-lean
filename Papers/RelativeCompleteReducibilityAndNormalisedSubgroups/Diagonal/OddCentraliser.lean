import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Odd

/-! # A two-coset description of the full centraliser in odd characteristic -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

variable {D : ClassicalForm k W} {ρ : Representation k Γ W}

/-- An isometry interchanging the two null graphs. We work in the
full isometry group here, without assuming this element lies in SO. -/
def flip (k : Type u) (W : Type v) [Field k] [AddCommGroup W] [Module k W] :
    (W × W) ≃ₗ[k] (W × W) := (LinearEquiv.refl k W).prodCongr (LinearEquiv.neg k)

@[simp] lemma flip_apply (z : W × W) : flip k W z = (z.1,-z.2) := rfl

@[simp] lemma flip_inv : (flip k W)⁻¹ = flip k W := rfl

namespace OddFrame

variable (F : OddFrame k W)

private lemma rotation_left {a c i : k} (hi : 1 + i^2 = 0) (x : W) :
    blocks a (-c) c a (x, i • x) = (a - c*i) • (x,i • x) := by
  change (a • x + (-c) • (i • x), c • x + a • (i • x)) = _
  have h : (a - c*i)*i = c+a*i := by linear_combination -c * hi
  apply Prod.ext
  · simp [sub_eq_add_neg, add_smul, mul_smul]
  · change c • x + a • (i • x) = (a - c*i) • (i • x)
    rw [← mul_smul, ← mul_smul (a-c*i), h, add_smul]

lemma rotation_mem {f : (W × W) ≃ₗ[k] (W × W)} {a c : k} (h : a^2+c^2=1)
    (hf : ∀ z, f z = blocks a (-c) c a z) : f ∈ (torus F.e).range := by
  have he : (a - c*F.i) * (a - c*(-F.i)) = 1 := by linear_combination h - c^2 * F.sq
  let t : kˣ := ⟨a-c*F.i,a-c*(-F.i),he,(mul_comm _ _).trans he⟩
  refine ⟨t, LinearEquiv.ext fun z => ?_⟩
  obtain ⟨z,rfl⟩ := F.e.surjective z
  rw [SplitPair.decomposition F.e z, map_add, map_add, F.left, F.right, F.torus_left, F.torus_right,
    hf, hf, rotation_left F.sq, rotation_left (show 1 + (-F.i)^2 = 0 by rw [neg_sq,F.sq])]
  rfl

theorem centraliser_cosets [FiniteDimensional k W] [IsAlgClosed k] [Nontrivial W]
    (hd : D.B.Nondegenerate) (hr : NoSub ρ)
    {f : (W × W) ≃ₗ[k] (W × W)}
    (hf : f ∈ commutant (ρ.prod ρ) ⊓ isometries (orthSum hd hd (same D))) :
    f ∈ (torus F.e).range ∨ (flip k W)⁻¹ * f ∈ (torus F.e).range := by
  obtain ⟨a,b,c,d,H⟩ := blocks_of_commutant hr hf.1
  obtain ⟨ha,hb,hc⟩ := (isometry_blocks_iff hd H).mp hf.2
  have ht : (a*d - b*c)^2 = 1 := by
    linear_combination (b^2+d^2) * ha + hb - (a*b+c*d) * hc
  have hd' : d = a * (a*d - b*c) := by linear_combination -d * ha + c * hc
  have hb' : b = -c * (a*d - b*c) := by linear_combination -b * ha + a * hc
  rcases sq_eq_one_iff.mp ht with ht|ht
  · left
    rw [ht, mul_one] at hd' hb'
    subst d b
    exact F.rotation_mem ha H
  · right
    rw [ht, mul_neg_one] at hd' hb'
    rw [neg_neg] at hb'
    subst d b
    apply F.rotation_mem (show a^2 + (-c)^2 = 1 by rw [neg_sq,ha])
    intro z
    simp [H, blocks, add_comm]

end OddFrame

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
