/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Data.Rat.BigOperators

/-!
# Minimising a positive definite form on a rational polyhedron

* `exists_min_form_of_one_le`: let `B` be a positive definite symmetric form on a finite-dimensional `ℚ`-vector space and `S` a finite set of
  linear forms. If the polyhedron `P = {v | f v ≥ 1 for f ∈ S}` is nonempty then `B(v, v)` attains its minimum on `P` (at a rational point).
* `exists_max_ratio`: let `b` be a positive definite symmetric integral form on a lattice `Y` and `S` a finite set of linear forms on `Y`, all
  positive at some point of `Y`. Then `(min_{f ∈ S} f y)² / b(y, y)` attains its maximum over the `y` at which all `f ∈ S` are positive.

Proof of the first. For `J ⊆ S` let `q_J` be the point of least norm of the affine space `E_J = {f = 1 for f ∈ J}`. If `v ∈ P` and `J` is the set of
`f ∈ S` with `f v = 1`, move from `v` towards `q_J`: the norm does not increase, and either `q_J` lies in `P` or a further constraint becomes an
equality. So the minimum is attained at one of the finitely many `q_J ∈ P`.
-/

namespace AlgebraicGeometry
namespace GroupScheme

section Rational

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {B : LinearMap.BilinForm ℚ V}

/-- The point of least norm of an affine subspace `{f = 1 for f ∈ J}`. -/
private lemma exists_orthogonal_point (hs : ∀ x y, B x y = B y x) (hB : ∀ x, x ≠ 0 → 0 < B x x) (J : Set (V →ₗ[ℚ] ℚ)) {v₀ : V}
    (h₀ : ∀ f ∈ J, f v₀ = 1) : ∃ q, (∀ f ∈ J, f q = 1) ∧ ∀ v, (∀ f ∈ J, f v = 1) → B q (v - q) = 0 := by
  let K : Submodule ℚ V := ⨅ f ∈ J, LinearMap.ker f
  have hK : ∀ x, x ∈ K ↔ ∀ f ∈ J, f x = 0 := fun x => by simp [K, Submodule.mem_iInf]
  have hc : IsCompl K (B.orthogonal K) := by
    rw [LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (fun x y h => by rw [hs]; exact h), Submodule.disjoint_def]
    intro x hx hx'
    by_contra h
    exact (hB x h).ne' (hx' x hx)
  obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top : v₀ ∈ K ⊔ B.orthogonal K)
  have h1 : ∀ f ∈ J, f y = 1 := fun f hf => by
    have := h₀ f hf
    rwa [← e, map_add, (hK x).1 hx f hf, zero_add] at this
  refine ⟨y, h1, fun v hv => ?_⟩
  rw [hs]
  exact hy _ ((hK _).2 fun f hf => by rw [map_sub, hv f hf, h1 f hf, sub_self])

/-- **A positive definite rational form attains its minimum on a rational polyhedron** `{v | f v ≥ 1 for f ∈ S}`. -/
theorem exists_min_form_of_one_le (hs : ∀ x y, B x y = B y x) (hB : ∀ x, x ≠ 0 → 0 < B x x) (S : Finset (V →ₗ[ℚ] ℚ)) {v₀ : V}
    (h₀ : ∀ f ∈ S, 1 ≤ f v₀) : ∃ q, (∀ f ∈ S, 1 ≤ f q) ∧ ∀ v, (∀ f ∈ S, 1 ≤ f v) → B q q ≤ B v v := by
  classical
  have hnn : ∀ x, 0 ≤ B x x := fun x => by
    by_cases h : x = 0
    · simp [h]
    · exact (hB x h).le
  choose! q hq1 hq2 using fun (J : Finset (V →ₗ[ℚ] ℚ)) (h : ∃ v, ∀ f ∈ J, f v = 1) =>
    exists_orthogonal_point hs hB (J : Set (V →ₗ[ℚ] ℚ)) h.choose_spec
  have key : ∀ n : ℕ, ∀ v, (∀ f ∈ S, 1 ≤ f v) → (S.filter fun f => f v ≠ 1).card = n →
      ∃ J ∈ S.powerset, (∀ f ∈ S, 1 ≤ f (q J)) ∧ B (q J) (q J) ≤ B v v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv hn
      set J := S.filter fun f => f v = 1 with hJ
      have hvJ : ∀ f ∈ J, f v = 1 := fun f hf => (Finset.mem_filter.1 hf).2
      have hJq := hq1 J ⟨v, hvJ⟩
      have horth := hq2 J ⟨v, hvJ⟩ v hvJ
      have hnorm : ∀ t : ℚ, B (q J + t • (v - q J)) (q J + t • (v - q J)) = B (q J) (q J) + t ^ 2 * B (v - q J) (v - q J) := fun t => by
        have h2 : B (v - q J) (q J) = 0 := by rw [hs]; exact horth
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, horth, h2, smul_eq_mul]
        ring
      have hv1 : B v v = B (q J) (q J) + B (v - q J) (v - q J) := by
        have := hnorm 1
        rwa [one_smul, add_sub_cancel, one_pow, one_mul] at this
      by_cases hP : ∀ f ∈ S, 1 ≤ f (q J)
      · exact ⟨J, Finset.mem_powerset.2 (Finset.filter_subset _ _), hP, by rw [hv1]; linarith [hnn (v - q J)]⟩
      push Not at hP
      obtain ⟨f₀, hf₀, hf₀q⟩ := hP
      let S' := S.filter fun f => f (q J) < 1
      have hS'v : ∀ f ∈ S', 1 < f v := fun f hf => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hf
        refine lt_of_le_of_ne (hv f h1) fun h => ?_
        exact absurd (hJq f (Finset.mem_filter.2 ⟨h1, h.symm⟩)) h2.ne
      -- the point is `q + s (v - q)`; the last constraint met is that with the largest `s = (1 - f q) / (f v - f q)`
      obtain ⟨f₁, hf₁, hmax⟩ := S'.exists_max_image (fun f => (1 - f (q J)) / (f v - f (q J))) ⟨f₀, Finset.mem_filter.2 ⟨hf₀, hf₀q⟩⟩
      set s := (1 - f₁ (q J)) / (f₁ v - f₁ (q J)) with hs'
      have h1 := hS'v f₁ hf₁
      have h2 := (Finset.mem_filter.1 hf₁).2
      have hd : 0 < f₁ v - f₁ (q J) := by linarith
      have hs0 : 0 < s := div_pos (by linarith) hd
      have hs1 : s ≤ 1 := by rw [hs', div_le_iff₀ hd]; linarith
      set v' := q J + s • (v - q J) with hv'
      have hfv' : ∀ f : V →ₗ[ℚ] ℚ, f v' = f (q J) + s * (f v - f (q J)) := fun f => by simp [hv']
      have hv'P : ∀ f ∈ S, 1 ≤ f v' := fun f hf => by
        rw [hfv']
        by_cases hfq : f (q J) < 1
        · have hf' : f ∈ S' := Finset.mem_filter.2 ⟨hf, hfq⟩
          have h3 := hmax f hf'
          have h4 : 0 < f v - f (q J) := by linarith [hS'v f hf']
          rw [div_le_iff₀ h4] at h3
          linarith
        · push Not at hfq
          have h3 := hv f hf
          nlinarith
      have hv'J : ∀ f, f v = 1 → f ∈ S → f v' = 1 := fun f h hf => by
        rw [hfv', h, hJq f (Finset.mem_filter.2 ⟨hf, h⟩)]; ring
      have hf₁v' : f₁ v' = 1 := by
        rw [hfv', hs', div_mul_cancel₀ _ hd.ne']; ring
      have hlt : (S.filter fun f => f v' ≠ 1).card < n := by
        rw [← hn]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun f hf => ?_) |>.2 ⟨f₁, ?_, ?_⟩)
        · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hf
          exact Finset.mem_filter.2 ⟨h3, fun h => h4 (hv'J f h h3)⟩
        · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hf₁).1, h1.ne'⟩
        · exact fun h => (Finset.mem_filter.1 h).2 hf₁v'
      obtain ⟨J', hJ', h5, h6⟩ := ih _ hlt v' hv'P rfl
      refine ⟨J', hJ', h5, h6.trans ?_⟩
      rw [hv', hnorm, hv1]
      have : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
      nlinarith [hnn (v - q J)]
  obtain ⟨J₀, hJ₀, h₀', -⟩ := key _ v₀ h₀ rfl
  obtain ⟨J, hJ, hmin⟩ := (S.powerset.filter fun J => ∀ f ∈ S, 1 ≤ f (q J)).exists_min_image (fun J => B (q J) (q J))
    ⟨J₀, Finset.mem_filter.2 ⟨hJ₀, h₀'⟩⟩
  refine ⟨q J, (Finset.mem_filter.1 hJ).2, fun v hv => ?_⟩
  obtain ⟨J', hJ', h1, h2⟩ := key _ v hv rfl
  exact (hmin J' (Finset.mem_filter.2 ⟨hJ', h1⟩)).trans h2

end Rational

section Lattice

variable {Y : Type*} [AddCommGroup Y] [Module.Finite ℤ Y] [Module.Free ℤ Y]

/-- **The optimal ray of a finite set of linear forms on a lattice.** Let `b` be a positive definite symmetric integral form on `Y` and `S` a finite set
of linear forms on `Y`, all positive at some point. Then there are `y₀ ∈ Y` and `m₀ > 0` with `f y₀ ≥ m₀` for `f ∈ S` such that
`m² / b(y, y) ≤ m₀² / b(y₀, y₀)` for all `y ∈ Y` and `m > 0` with `f y ≥ m` for `f ∈ S`. -/
theorem exists_max_ratio {b : LinearMap.BilinForm ℤ Y} (hs : ∀ x y, b x y = b y x) (hb : ∀ x, x ≠ 0 → 0 < b x x) (S : Finset (Y →+ ℤ))
    (hS : ∃ y, ∀ f ∈ S, 0 < f y) :
    ∃ (y₀ : Y) (m₀ : ℤ), 0 < m₀ ∧ (∀ f ∈ S, m₀ ≤ f y₀) ∧
      ∀ (y : Y) (m : ℤ), 0 < m → (∀ f ∈ S, m ≤ f y) → m ^ 2 * b y₀ y₀ ≤ m₀ ^ 2 * b y y := by
  classical
  let β := Module.Free.chooseBasis ℤ Y
  let ι := Module.Free.ChooseBasisIndex ℤ Y
  -- the lattice inside `ℚ^ι`
  let j : Y → (ι → ℚ) := fun y i => (β.repr y i : ℚ)
  let B : LinearMap.BilinForm ℚ (ι → ℚ) := LinearMap.mk₂ ℚ (fun x y => ∑ i, ∑ i', x i * y i' * (b (β i) (β i') : ℚ))
    (fun x x' y => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun a x y => by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun x y y' => by simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun a x y => by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm])
  have hB : ∀ x y, B x y = ∑ i, ∑ i', x i * y i' * (b (β i) (β i') : ℚ) := fun _ _ => rfl
  let F : (Y →+ ℤ) → ((ι → ℚ) →ₗ[ℚ] ℚ) := fun f => ∑ i, (f (β i) : ℚ) • LinearMap.proj i
  have hF : ∀ f y, F f (j y) = (f y : ℚ) := fun f y => by
    have h : f y = ∑ i, β.repr y i * f (β i) := by
      conv_lhs => rw [← β.sum_repr y]
      simp only [map_sum, map_zsmul, smul_eq_mul]
    rw [h]
    simp [F, j, mul_comm]
  have hBj : ∀ x y, B (j x) (j y) = (b x y : ℚ) := fun x y => by
    have h : b x y = ∑ i, ∑ i', β.repr x i * β.repr y i' * b (β i) (β i') := by
      conv_lhs => rw [← β.sum_repr x, ← β.sum_repr y]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h, hB]
    push_cast
    rfl
  have hclear : ∀ v : ι → ℚ, ∃ (N : ℤ) (y : Y), 0 < N ∧ (N : ℚ) • v = j y := fun v => by
    refine ⟨∏ i, ((v i).den : ℤ), β.equivFun.symm fun i => (v i).num * ∏ i' ∈ Finset.univ.erase i, ((v i').den : ℤ),
      Finset.prod_pos fun i _ => by exact_mod_cast (v i).den_pos, ?_⟩
    funext i
    have h1 : β.repr (β.equivFun.symm fun i => (v i).num * ∏ i' ∈ Finset.univ.erase i, ((v i').den : ℤ)) i =
        (v i).num * ∏ i' ∈ Finset.univ.erase i, ((v i').den : ℤ) := congrFun (β.equivFun.apply_symm_apply _) i
    simp only [j, h1, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => ((v i).den : ℤ)) (Finset.mem_univ i)]
    push_cast
    have h2 : ((v i).den : ℚ) * v i = (v i).num := by rw [mul_comm]; exact Rat.mul_den_eq_num _
    rw [← h2]
    ring
  have hj0 : ∀ y, j y ≠ 0 → y ≠ 0 := by rintro _ h rfl; exact h (by funext i; simp [j])
  have hBs : ∀ x y, B x y = B y x := fun x y => by
    rw [hB, hB, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [hs]; ring
  have hBp : ∀ x, x ≠ 0 → 0 < B x x := fun x hx => by
    obtain ⟨N, y, hN, e⟩ := hclear x
    have hN' : (0 : ℚ) < N := by exact_mod_cast hN
    have h1 : (0 : ℚ) < b y y := by exact_mod_cast hb y (hj0 y (by rw [← e]; exact smul_ne_zero hN'.ne' hx))
    rw [← hBj, ← e] at h1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    exact (mul_pos_iff_of_pos_left hN').1 ((mul_pos_iff_of_pos_left hN').1 h1)
  have hdiv : ∀ (y : Y) (m : ℤ), 0 < m → (∀ f ∈ S, m ≤ f y) → ∀ g ∈ S.image F, 1 ≤ g ((m : ℚ)⁻¹ • j y) := fun y m hm h g hg => by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
    have hm' : (0 : ℚ) < m := by exact_mod_cast hm
    rw [map_smul, hF, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hm', one_mul]
    exact_mod_cast h f hf
  obtain ⟨y₁, hy₁⟩ := hS
  obtain ⟨q, hq, hmin⟩ := exists_min_form_of_one_le hBs hBp (S.image F) (hdiv y₁ 1 one_pos hy₁)
  obtain ⟨N, y₀, hN, e⟩ := hclear q
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  refine ⟨y₀, N, hN, fun f hf => ?_, fun y m hm hy => ?_⟩
  · have h1 := hq _ (Finset.mem_image_of_mem F hf)
    have h2 : (N : ℚ) ≤ f y₀ := by
      rw [← hF, ← e, map_smul, smul_eq_mul]
      nlinarith
    exact_mod_cast h2
  · have h1 := hmin _ (hdiv y m hm hy)
    have hm' : (0 : ℚ) < m := by exact_mod_cast hm
    have h2 : (b y₀ y₀ : ℚ) = N ^ 2 * B q q := by
      rw [← hBj, ← e]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    have h3 : B ((m : ℚ)⁻¹ • j y) ((m : ℚ)⁻¹ • j y) = (m : ℚ)⁻¹ ^ 2 * b y y := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hBj]; ring
    rw [h3] at h1
    have h4 : (m : ℚ) ^ 2 * b y₀ y₀ ≤ N ^ 2 * b y y := by
      rw [h2]
      calc (m : ℚ) ^ 2 * (N ^ 2 * B q q) ≤ m ^ 2 * (N ^ 2 * ((m : ℚ)⁻¹ ^ 2 * b y y)) := by gcongr
        _ = _ := by field_simp
    exact_mod_cast h4

end Lattice

end GroupScheme
end AlgebraicGeometry
