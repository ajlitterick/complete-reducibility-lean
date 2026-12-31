import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.ProjectedCentraliser

/-! # The reciprocal scalar torus away from characteristic two -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

variable {D : ClassicalForm k W} {ρ : Representation k Γ W}

/-- The two isotropic graphs of slopes \(i,-i\), where \(i^2=-1\). -/
structure OddFrame (k : Type u) [Field k] (W : Type v) [AddCommGroup W] [Module k W] where
  i : k
  sq : 1 + i ^ 2 = 0
  e : (W × W) ≃ₗ[k] (W × W)
  left : ∀ x, e (x,0) = (x,i • x)
  right : ∀ x, e (0,x) = (x,(-i) • x)

lemma oddFrame [IsAlgClosed k] (W : Type v) [AddCommGroup W] [Module k W]
    (h₂ : (2 : k) ≠ 0) : Nonempty (OddFrame k W) := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (n := 2) (by norm_num)
  have hi₀ : i ≠ 0 := by intro h; simp [h] at hi
  let f := (LinearMap.id : W →ₗ[k] W).prod (i • LinearMap.id)
  let g := (LinearMap.id : W →ₗ[k] W).prod ((-i) • LinearMap.id)
  let a := f.coprod g
  have ha (x y : W) : a (x,y) = (x+y, i • x + (-i) • y) := rfl
  have hb : Function.Bijective a := by
    apply (show Function.Injective a → Function.Surjective a → Function.Bijective a from
      fun i s => ⟨i,s⟩)
    · apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      rintro ⟨x,y⟩ h
      rw [LinearMap.mem_ker, ha, Prod.mk_eq_zero] at h
      have hx := eq_neg_of_add_eq_zero_left h.1
      have h' : (2 * (-i)) • y = 0 := by
        rw [two_mul, add_smul]
        simpa [hx] using h.2
      have hy := (smul_eq_zero.mp h').resolve_left (mul_ne_zero h₂ (neg_ne_zero.mpr hi₀))
      exact Prod.ext (hx.trans (by simp [hy])) hy
    · rintro ⟨x,y⟩
      let z := i⁻¹ • y
      refine ⟨((2:k)⁻¹ • (x+z), (2:k)⁻¹ • (x-z)), ?_⟩
      rw [ha]
      apply Prod.ext
      · change (2:k)⁻¹ • (x+z) + (2:k)⁻¹ • (x-z) = x
        rw [← smul_add, show x+z+(x-z) = (2:k) • x by rw [two_smul]; abel,
          inv_smul_smul₀ h₂]
      · change i • _ + (-i) • _ = y
        rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, ← smul_sub,
          show x+z-(x-z) = (2:k) • z by rw [two_smul]; abel, inv_smul_smul₀ h₂,
          smul_inv_smul₀ hi₀]
  exact ⟨⟨i, by rw [hi, add_neg_cancel], LinearEquiv.ofBijective a hb,
    fun x => by change a (x,0) = _; simp [ha], fun x => by change a (0,x) = _; simp [ha]⟩⟩

namespace OddFrame

variable (F : OddFrame k W)

lemma splitPair [Nontrivial W] (hd : D.B.Nondegenerate) :
    SplitPair (orthSum hd hd (same D)) F.e := by
  have hl := (null_slope hd F.i).mpr F.sq
  have hr := (null_slope hd (-F.i)).mpr (by rw [neg_sq, F.sq])
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    rw [F.left,F.left]
    exact hl.1 (show (y,F.i • y) ∈ slope W F.i from rfl) _ rfl
  · intro x
    rw [F.left]
    exact hl.2 _ rfl
  · intro x y
    rw [F.right,F.right]
    exact hr.1 (show (y,(-F.i) • y) ∈ slope W (-F.i) from rfl) _ rfl
  · intro x
    rw [F.right]
    exact hr.2 _ rfl

lemma action_e (ρ : Representation k Γ W) (g : Γ) (z : W × W) :
    (ρ.prod ρ) g (F.e z) = F.e ((ρ.prod ρ) g z) := by
  rw [SplitPair.decomposition F.e z, SplitPair.decomposition F.e ((ρ.prod ρ) g z)]
  simp [F.left,F.right]

lemma torus_commutes (ρ : Representation k Γ W) (t : kˣ) :
    torus F.e t ∈ commutant (ρ.prod ρ) := by
  rw [mem_commutant]
  intro g x
  obtain ⟨z,rfl⟩ := F.e.surjective x
  rw [F.action_e, torus_apply, torus_apply, F.action_e]
  simp

/-- On the first null graph the group acts by the given scalar. -/
lemma torus_left (t : kˣ) (x : W) :
    torus F.e t (x,F.i • x) = (t:k) • (x,F.i • x) := by
  rw [← F.left, torus_apply, ← map_smul]
  simp

/-- On the opposite null graph the scalar is its reciprocal. -/
lemma torus_right (t : kˣ) (x : W) :
    torus F.e t (x,(-F.i) • x) = (↑(t⁻¹):k) • (x,(-F.i) • x) := by
  rw [← F.right, torus_apply, ← map_smul]
  simp

end OddFrame

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
