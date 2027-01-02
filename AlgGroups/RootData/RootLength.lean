/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import Mathlib.LinearAlgebra.RootSystem.RootPositive
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-!
# Root lengths and Weyl-group transitivity on roots of a given length

For a finite, reduced, crystallographic root pairing `P` over a field of characteristic zero with
a `P`-invariant form `B` (`RootPairing.InvariantForm`):

* `exists_weylGroup_smul_root_eq_of_form_ne_zero`: two roots of equal length with non-zero inner
  product are conjugate under the Weyl group;
* `exists_weylGroup_smul_root_eq_of_form_eq` (`P` irreducible): any two roots of equal length are
  conjugate under the Weyl group (Bourbaki, *Lie groups and Lie algebras*, VI.1.3 Prop. 11);
* `exists_nat_form_eq_mul_of_minimal` (`P` irreducible): if the root `β` has minimal length, the
  length of every root is `1`, `2` or `3` times that of `β`.

* `exists_nat_form_coroot_eq_mul_of_minimal`: the same comparison for the coroots of a reduced
  root pairing over `ℤ` with an invariant `ℚ`-valued form on a `ℚ`-space receiving the coroots,
  irreducible in the sense that no proper non-zero subspace is stable under the coreflections.

The last is used to compare the lengths of the coroots of a simple group, in `AlgGroups.Structure.Subgroups.SubgroupCorootLength`.
-/

open Module Set

namespace RootPairing

variable {ι R M N : Type*} [Field R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι]
  [P.IsCrystallographic] [P.IsReduced]

section Adjacent

variable (B : P.InvariantForm) (a b : ι)

/-- Two roots of equal length and non-zero inner product are conjugate under the Weyl group. -/
lemma exists_weylGroup_smul_root_eq_of_form_ne_zero
    (hlen : B.form (P.root a) (P.root a) = B.form (P.root b) (P.root b))
    (hab : B.form (P.root a) (P.root b) ≠ 0) :
    ∃ g : P.weylGroup, g • P.root a = P.root b := by
  have hswap := B.pairing_mul_eq_pairing_mul_swap b a
  have hne : B.form (P.root a) (P.root a) ≠ 0 := B.ne_zero a
  have hpq : P.pairingIn ℤ a b = P.pairingIn ℤ b a := by
    have h2 : (P.pairingIn ℤ a b : R) = (P.pairingIn ℤ b a : R) := by
      have e1 := P.algebraMap_pairingIn ℤ a b
      have e2 := P.algebraMap_pairingIn ℤ b a
      simp only [eq_intCast] at e1 e2
      rw [e1, e2]
      rw [← hlen] at hswap
      exact (mul_right_cancel₀ hne (by linear_combination -hswap)).symm
    exact_mod_cast h2
  have hmem := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed a b
  have hzero : P.pairingIn ℤ a b ≠ 0 := by
    intro h
    apply hab
    refine (B.apply_root_root_zero_iff a b).mpr ?_
    rw [← P.algebraMap_pairingIn ℤ, h, map_zero]
  rw [← hpq] at hmem
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hmem
  have hp : P.pairingIn ℤ a b = 1 ∨ P.pairingIn ℤ a b = -1 ∨ P.pairingIn ℤ a b = 2 ∨
      P.pairingIn ℤ a b = -2 := by omega
  have e1 : P.pairing a b = (P.pairingIn ℤ a b : R) := by
    rw [← P.algebraMap_pairingIn ℤ]; simp
  have e2 : P.pairing b a = (P.pairingIn ℤ a b : R) := by
    rw [hpq, ← P.algebraMap_pairingIn ℤ]; simp
  rcases hp with hp | hp | hp | hp
  · -- pairing = 1: `s_b s_a s_b` sends `a` to `b`
    refine ⟨weylGroup.ofIdx P b * weylGroup.ofIdx P a * weylGroup.ofIdx P b, ?_⟩
    rw [hp] at e1 e2
    simp only [Int.cast_one] at e1 e2
    have h1 : P.reflection b (P.root a) = P.root a - P.root b := by
      rw [reflection_apply_root, e1, one_smul]
    have h2 : P.reflection a (P.root a - P.root b) = - P.root b := by
      rw [map_sub, reflection_apply_self, reflection_apply_root, e2, one_smul]; abel
    have h3 : P.reflection b (- P.root b) = P.root b := by
      rw [map_neg, reflection_apply_self, neg_neg]
    simp only [mul_smul, weylGroup.ofIdx_smul, Equiv.reflection_smul, h1, h2, h3]
  · refine ⟨weylGroup.ofIdx P a * weylGroup.ofIdx P b, ?_⟩
    rw [hp] at e1 e2
    simp only [Int.cast_neg, Int.cast_one] at e1 e2
    have h1 : P.reflection b (P.root a) = P.root a + P.root b := by
      rw [reflection_apply_root, e1, neg_smul, one_smul, sub_neg_eq_add]
    have h2 : P.reflection a (P.root a + P.root b) = P.root b := by
      rw [map_add, reflection_apply_self, reflection_apply_root, e2, neg_smul, one_smul,
        sub_neg_eq_add]; abel
    simp only [mul_smul, weylGroup.ofIdx_smul, Equiv.reflection_smul, h1, h2]
  · have := (P.pairingIn_two_two_iff (S := ℤ) a b).mp ⟨hp, hpq ▸ hp⟩
    subst this
    exact ⟨1, one_smul _ _⟩
  · have := (P.pairingIn_neg_two_neg_two_iff (S := ℤ) a b).mp ⟨hp, hpq ▸ hp⟩
    refine ⟨weylGroup.ofIdx P b, ?_⟩
    rw [weylGroup.ofIdx_smul, Equiv.reflection_smul, this, map_neg, reflection_apply_self, neg_neg]

end Adjacent

section Irreducible

variable [P.IsIrreducible] (B : P.InvariantForm)

/-- **Weyl-group transitivity on roots of equal length** in an irreducible root system. -/
lemma exists_weylGroup_smul_root_eq_of_form_eq (a b : ι)
    (hlen : B.form (P.root a) (P.root a) = B.form (P.root b) (P.root b)) :
    ∃ g : P.weylGroup, g • P.root a = P.root b := by
  by_contra hcon
  push Not at hcon
  have hspan := P.span_orbit_eq_top a
  have hker : Submodule.span R (MulAction.orbit P.weylGroup (P.root a)) ≤ LinearMap.ker (B.form (P.root b)) := by
    refine Submodule.span_le.mpr fun v hv => ?_
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hv
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    obtain ⟨c, hc⟩ : ∃ c, g • P.root a = P.root c := ⟨_, P.weylGroup_apply_root g a⟩
    by_contra hne
    rw [hc] at hne
    have hlen' : B.form (P.root c) (P.root c) = B.form (P.root b) (P.root b) := by
      rw [← hc, B.apply_weylGroup_smul, hlen]
    obtain ⟨h, hh⟩ := exists_weylGroup_smul_root_eq_of_form_ne_zero B b c
      hlen'.symm (fun h => hne (by simpa [B.symm.eq] using h))
    refine hcon (h⁻¹ * g) ?_
    rw [mul_smul, hc]
    rw [inv_smul_eq_iff]
    exact hh.symm
  rw [hspan] at hker
  exact B.apply_root_ne_zero b (LinearMap.ker_eq_top.mp (top_le_iff.mp hker))

/-- **Lengths relative to a root of minimal length.** In an irreducible reduced crystallographic
root pairing with a positive-definite invariant form, if `β` is a root of minimal length then the
squared length of every root is `1`, `2` or `3` times that of `β`. -/
lemma exists_nat_form_eq_mul_of_minimal [LinearOrder R] [IsStrictOrderedRing R]
    (hpos : ∀ i, 0 < B.form (P.root i) (P.root i)) (β : ι)
    (hmin : ∀ j, B.form (P.root β) (P.root β) ≤ B.form (P.root j) (P.root j)) (η : ι) :
    ∃ m : ℕ, (m = 1 ∨ m = 2 ∨ m = 3) ∧
      B.form (P.root η) (P.root η) = m * B.form (P.root β) (P.root β) := by
  have h := B.apply_eq_or η β
  have hβ := hpos β
  have hη := hpos η
  have hm := hmin η
  rcases h with h | h | h | h | h
  · exact ⟨1, Or.inl rfl, by simpa using h⟩
  · exact ⟨2, Or.inr (Or.inl rfl), by simpa using h⟩
  · exact ⟨3, Or.inr (Or.inr rfl), by simpa using h⟩
  · exfalso; linarith
  · exfalso; linarith

end Irreducible

section IntCoroot

/-! ### Coroot lengths for a root pairing over `ℤ` with a `ℚ`-valued form

For a finite reduced root pairing `P` over `ℤ` (for instance the root datum of a reductive group),
the coroots are mapped into a `ℚ`-vector space `V` by `φ`, the roots act on `V` by `ρ`, and `Q` is
a symmetric bilinear form on `V` that is invariant under the reflections on coroots. If `V` has no
proper non-zero subspace stable under the coreflections `v ↦ v - ρ_i(v) φ(i^∨)` and `β^∨` has
minimal positive length, then every coroot has `1`, `2` or `3` times the length of `β^∨`. -/

variable {ι M N V : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] [AddCommGroup V]
  [Module ℚ V] (P : RootPairing ι ℤ M N) [P.IsCrystallographic] [P.IsReduced]

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
/-- `2 Q(j^∨, i^∨) = ⟨i, j^∨⟩ Q(i^∨, i^∨)` for a `Q` invariant under the reflections. -/
lemma two_mul_form_coroot_eq_pairing_mul (φ : N →+ V) (Q : LinearMap.BilinForm ℚ V)
    (hinv : ∀ i j l, Q (φ (P.coroot (P.reflectionPerm i j))) (φ (P.coroot (P.reflectionPerm i l))) =
      Q (φ (P.coroot j)) (φ (P.coroot l))) (i j : ι) :
    2 * Q (φ (P.coroot j)) (φ (P.coroot i)) =
      (P.pairing i j : ℚ) * Q (φ (P.coroot i)) (φ (P.coroot i)) := by
  have h := hinv i j i
  have e : ∀ l, φ (P.coroot (P.reflectionPerm i l)) =
      φ (P.coroot l) - (P.pairing i l : ℚ) • φ (P.coroot i) := fun l => by
    rw [coroot_reflectionPerm, coreflection_apply_coroot, map_sub, map_zsmul, Int.cast_smul_eq_zsmul]
  rw [e, e, P.pairing_same] at h
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h
  push_cast at h
  linarith

/-- There is a coroot of the same length as `β^∨` which is not orthogonal to `η^∨`.
The finiteness, crystallographic and reducedness assumptions are retained for
compatibility with the original theorem. -/
lemma exists_form_coroot_eq_and_ne_zero {ι M N V : Type*} [Finite ι]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup V] [Module ℚ V]
    (P : RootPairing ι ℤ M N) [P.IsCrystallographic] [P.IsReduced]
    (φ : N →+ V) (ρ : ι → V →ₗ[ℚ] ℚ)
    (hρ : ∀ i y, ρ i (φ y) = (P.toLinearMap (P.root i) y : ℚ))
    (Q : LinearMap.BilinForm ℚ V)
    (hinv : ∀ i j l, Q (φ (P.coroot (P.reflectionPerm i j))) (φ (P.coroot (P.reflectionPerm i l))) =
      Q (φ (P.coroot j)) (φ (P.coroot l)))
    (hirr : ∀ W : Submodule ℚ V, (∀ i, ∀ v ∈ W, v - ρ i v • φ (P.coroot i) ∈ W) → W ≠ ⊥ → W = ⊤)
    (β η : ι) (hβ : 0 < Q (φ (P.coroot β)) (φ (P.coroot β))) (hη : Q (φ (P.coroot η)) (φ (P.coroot η)) ≠ 0) :
    ∃ j, Q (φ (P.coroot j)) (φ (P.coroot j)) = Q (φ (P.coroot β)) (φ (P.coroot β)) ∧
      Q (φ (P.coroot η)) (φ (P.coroot j)) ≠ 0 := by
  set c : ι → V := fun i => φ (P.coroot i) with hc
  set ℓ : ι → ℚ := fun i => Q (c i) (c i) with hℓ
  by_contra hcon
  push Not at hcon
  let W := Submodule.span ℚ {v | ∃ j, ℓ j = ℓ β ∧ v = c j}
  have hstab : ∀ i, ∀ v ∈ W, v - ρ i v • c i ∈ W := by
    intro i v hv
    let f : V →ₗ[ℚ] V := LinearMap.id - (ρ i).smulRight (c i)
    have hle : W ≤ W.comap f := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨l, hl, rfl⟩
      have hf : f (c l) = c (P.reflectionPerm i l) := by
        simp only [f, hc, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply, hρ,
          root_coroot_eq_pairing]
        rw [coroot_reflectionPerm, coreflection_apply_coroot, map_sub, map_zsmul,
          Int.cast_smul_eq_zsmul]
      change f (c l) ∈ W
      rw [hf]
      refine Submodule.subset_span ⟨_, ?_, rfl⟩
      rw [← hl]
      exact hinv i l l
    exact hle hv
  have hW : W = ⊤ := by
    refine hirr W hstab ?_
    intro h0
    have hmem : c β ∈ W := Submodule.subset_span ⟨β, rfl, rfl⟩
    rw [h0, Submodule.mem_bot] at hmem
    have : ℓ β = 0 := by simp [hℓ, hmem]
    exact absurd this (ne_of_gt hβ)
  have hker : W ≤ LinearMap.ker (Q (c η)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, hl, rfl⟩
    exact hcon l hl
  rw [hW] at hker
  have h0 : ℓ η = 0 := hker Submodule.mem_top
  exact hη h0

/-- **Coroot lengths relative to a coroot of minimal length**, for a root pairing over `ℤ` with an
invariant `ℚ`-valued form on the coroots, irreducible in the sense of `hirr`. -/
theorem exists_nat_form_coroot_eq_mul_of_minimal (φ : N →+ V) (ρ : ι → V →ₗ[ℚ] ℚ)
    (hρ : ∀ i y, ρ i (φ y) = (P.toLinearMap (P.root i) y : ℚ))
    (Q : LinearMap.BilinForm ℚ V) (hQ : Q.IsSymm)
    (hinv : ∀ i j l, Q (φ (P.coroot (P.reflectionPerm i j))) (φ (P.coroot (P.reflectionPerm i l))) =
      Q (φ (P.coroot j)) (φ (P.coroot l)))
    (hirr : ∀ W : Submodule ℚ V, (∀ i, ∀ v ∈ W, v - ρ i v • φ (P.coroot i) ∈ W) → W ≠ ⊥ → W = ⊤)
    (β : ι) (hβ : 0 < Q (φ (P.coroot β)) (φ (P.coroot β)))
    (hmin : ∀ j, Q (φ (P.coroot β)) (φ (P.coroot β)) ≤ Q (φ (P.coroot j)) (φ (P.coroot j)))
    (η : ι) :
    ∃ m : ℕ, (m = 1 ∨ m = 2 ∨ m = 3) ∧
      Q (φ (P.coroot η)) (φ (P.coroot η)) = m * Q (φ (P.coroot β)) (φ (P.coroot β)) := by
  set c : ι → V := fun i => φ (P.coroot i) with hc
  set ℓ : ι → ℚ := fun i => Q (c i) (c i) with hℓ
  have rel := P.two_mul_form_coroot_eq_pairing_mul φ Q hinv
  have hsymm : ∀ x y, Q x y = Q y x := fun x y => by simpa using hQ.eq x y
  -- a coroot of the same length as `β^∨` not orthogonal to `η^∨`
  obtain ⟨j, hjℓ, hj⟩ : ∃ j, ℓ j = ℓ β ∧ Q (c η) (c j) ≠ 0 :=
    P.exists_form_coroot_eq_and_ne_zero φ ρ hρ Q hinv hirr β η hβ (ne_of_gt (lt_of_lt_of_le hβ (hmin η)))
  have h1 := rel j η
  have h2 := rel η j
  change 2 * Q (c η) (c j) = _ * ℓ j at h1
  change 2 * Q (c j) (c η) = _ * ℓ η at h2
  rw [hsymm (c j), h1, hjℓ] at h2
  have hp0 : (P.pairing j η : ℚ) ≠ 0 := by
    intro h; rw [h, zero_mul] at h1; exact hj (by linarith)
  have hηβ : ℓ β ≤ ℓ η := hmin η
  have hmem := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed j η
  have e1 : P.pairingIn ℤ j η = P.pairing j η := by simpa using P.algebraMap_pairingIn ℤ j η
  have e2 : P.pairingIn ℤ η j = P.pairing η j := by simpa using P.algebraMap_pairingIn ℤ η j
  rw [e1, e2] at hmem
  change ∃ m : ℕ, (m = 1 ∨ m = 2 ∨ m = 3) ∧ ℓ η = m * ℓ β
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hmem
  rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ |
      ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rw [ha, hb] at h2 <;> rw [ha] at hp0 <;> push_cast at h2 hp0
  all_goals first
    | exact absurd rfl hp0
    | (exfalso; linarith)
    | exact ⟨1, Or.inl rfl, by push_cast; linarith⟩
    | exact ⟨2, Or.inr (Or.inl rfl), by push_cast; linarith⟩
    | exact ⟨3, Or.inr (Or.inr rfl), by push_cast; linarith⟩

end IntCoroot

end RootPairing
