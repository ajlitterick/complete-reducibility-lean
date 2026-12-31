import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Null

/-! # The two characteristics in Example 3.10 -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

variable {D : ClassicalForm k W} {ρ : Representation k Γ W}

/-- The opposite isotropic summands have slopes \(a,-a\) for \(a^2=-1\). -/
lemma opposite_slopes [Nontrivial W] (hd : D.B.Nondegenerate) (h₂ : (2 : k) ≠ 0)
    {a : k} (ha : 1 + a ^ 2 = 0) :
    (orthSum hd hd (same D)).Null (slope W a) ∧
    (orthSum hd hd (same D)).Null (slope W (-a)) ∧
    IsCompl (slope W a) (slope W (-a)) := by
  refine ⟨(null_slope hd a).mpr ha, (null_slope hd _).mpr (by rwa [neg_sq]), slope_compl ?_⟩
  intro h
  have h₀ : 2 * a = 0 := by rw [two_mul, ← sub_neg_eq_add, ← h, sub_self]
  have := (mul_eq_zero.mp h₀).resolve_left h₂
  simp [this] at ha

lemma split [IsAlgClosed k] [Nontrivial W] (hd : D.B.Nondegenerate) (ρ : Representation k Γ W)
    (h₂ : (2 : k) ≠ 0) :
    ∃ a : k, (orthSum hd hd (same D)).Null (slope W a) ∧
      (orthSum hd hd (same D)).Null (slope W (-a)) ∧
      IsCompl (slope W a) (slope W (-a)) ∧
      Stable (ρ.prod ρ) (slope W a) ∧ Stable (ρ.prod ρ) (slope W (-a)) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (n := 2) (by norm_num)
  obtain ⟨hu, hv, hc⟩ := opposite_slopes hd h₂ (show 1 + a ^ 2 = 0 by rw [ha, add_neg_cancel])
  exact ⟨a, hu, hv, hc, stable_slope ρ _, stable_slope ρ _⟩

lemma test_of_two_ne_zero [Nontrivial W] [FiniteDimensional k W] [IsAlgClosed k]
    (hd : D.B.Nondegenerate) (hr : NoSub ρ) (h₂ : (2 : k) ≠ 0) :
    NullTest (orthSum hd hd (same D)) (ρ.prod ρ) := by
  apply nullTest_of_nonzero
  intro U hu hU hne
  obtain ⟨a, rfl, ha⟩ := null_classification hd hr hu hU hne
  obtain ⟨_, hv, hc⟩ := opposite_slopes hd h₂ ha
  refine ⟨_, hv, stable_slope ρ _, ?_, ?_⟩
  · rw [orthogonal_slope hd ha]
    exact hc.symm
  · rw [orthogonal_slope hd ((null_slope hd _).mp hv)]
    exact hc

lemma slope_one_null [Nontrivial W] (hd : D.B.Nondegenerate) (h₂ : (2 : k) = 0) :
    (orthSum hd hd (same D)).Null (slope W (1 : k)) :=
  (null_slope hd _).mpr (by rwa [one_pow, one_add_one_eq_two])

lemma unique_null [Nontrivial W] [FiniteDimensional k W] [IsAlgClosed k]
    (hd : D.B.Nondegenerate) (hr : NoSub ρ) (h₂ : (2 : k) = 0)
    {U : Submodule k (W × W)} (hu : (orthSum hd hd (same D)).Null U)
    (hU : Stable (ρ.prod ρ) U) (hne : U ≠ ⊥) : U = slope W (1 : k) := by
  obtain ⟨a, rfl, ha⟩ := null_classification hd hr hu hU hne
  have h : (a - 1) ^ 2 = 0 := by rw [sub_sq, h₂]; simpa [add_comm] using ha
  rw [sub_eq_zero.mp (sq_eq_zero_iff.mp h)]

lemma fails_test_of_unique {U : Submodule k W} (hu : D.Null U)
    (hs : Stable ρ U) (hne : U ≠ ⊥)
    (hunique : ∀ Z, D.Null Z → Stable ρ Z → Z ≠ ⊥ → Z = U) : ¬ NullTest D ρ := by
  intro h
  obtain ⟨Z, hz, hs', hc, _⟩ := h U hu hs
  have hz' : Z ≠ ⊥ := by
    intro he
    exact hu.orthogonal_ne_top hne (by simpa [he] using hc.sup_eq_top)
  have hd := hc.disjoint
  rw [hunique Z hz hs' hz'] at hd
  exact hne (disjoint_self.mp (hd.mono_right hu.1))

lemma fails_test_of_two_eq_zero [Nontrivial W] [FiniteDimensional k W] [IsAlgClosed k]
    (hd : D.B.Nondegenerate) (hr : NoSub ρ) (h₂ : (2 : k) = 0) :
    ¬ NullTest (orthSum hd hd (same D)) (ρ.prod ρ) :=
  fails_test_of_unique (slope_one_null hd h₂) (stable_slope ρ _) (slope_ne_bot _) fun _ =>
    unique_null hd hr h₂

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
