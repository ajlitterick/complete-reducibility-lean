/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Classical.DiagonaliseCocharacters
import AlgGroups.Foundations.HopfPoints
import AlgGroups.Structure.Dynamic.RParabolic

/-!
# `G`-complete reducibility via R-parabolic subgroups, and the case of `GL_n`

For an affine group scheme `G = Spec A` over a commutative ring `R`, this file defines (using the
R-parabolic and R-Levi subgroups of `G(R)` from `AlgGroups.Structure.Dynamic.RParabolic`, which in turn come from the
dynamic subgroups of `AlgGroups.Structure.Dynamic.Dynamic`):

* `IsGCompletelyReducible`: Serre's definition of `G`-complete reducibility, in the formulation of
  Bate–Martin–Röhrle with R-parabolic subgroups defined by cocharacters over `R`;
* `IsGIrreducible`;
* `UnipotentConjCondition`: a condition (`H ≤ P_G(c)` implies `H ≤ L_G(u · c)` for some
  `u ∈ U_G(c) ∩ K`) that is a variant of the definition of relative `G`-complete reducibility. The
  published definition is in `RelativeCR.lean`.

and proves:

* elementary facts about these notions (irreducible implies completely reducible, conjugation
  invariance, `UnipotentConjCondition` for `(Set.univ, ⊤)` implies `G`-complete reducibility);
* `mem_dynamicLevi_conj_unipotent_iff_limitMap_eq`: for `p ∈ P_G(c)` and `u ∈ U_G(c)`,
  `p ∈ L_G(u · c)` iff `lim_{t → 0} c(t) p c(t)⁻¹ = u⁻¹ p u`. This is a short consequence of
  the properties of `limitMap` from `Dynamic.lean`; it is not the Hilbert–Mumford theorem
  (nothing about closed orbits or the existence of destabilising cocharacters is proved);
* for `G = GL_n` over a field `K`:
  * `GL.exists_conj_cocharOfWeights`: every cocharacter `c : 𝔾ₘ,K ⟶ GL_n,K` is `GL(n, K)`-conjugate
    to a diagonal cocharacter `GL.cocharOfWeights K w` (using `weightSpace_isInternal` from
    `Representations.lean`);
  * `GL.isGCompletelyReducible_iff_isLinearlyCompletelyReducible`: a subgroup `H ≤ GL(n, K)` is
    `GL_n`-completely reducible (in the sense above, with R-parabolics defined over `K`) if and only
    if `K^n` is a completely reducible `H`-module. This is the classical fact, and the proof
    is a direct linear-algebra argument with flags of weight spaces. For `K` a finite or non-perfect
    field the notion of `G`-complete reducibility used is the one defined by cocharacters over
    `K` (`K`-complete reducibility), not complete reducibility of `H` over `K̄`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj TensorProduct DirectSum

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Serre's `G`-Complete Reducibility, `G`-Irreducibility, and Relative Complete Reducibility -/

section DefinitionsAndBasic

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]

/-- Serre's `G`-complete reducibility, in the Bate–Martin–Röhrle formulation with R-parabolic and
R-Levi subgroups: a subgroup `H ≤ G(R)` is `G`-completely reducible if whenever `H` is contained in
an R-parabolic subgroup `P = P_G(c)` (for a cocharacter `c` defined over `R`), `H` is contained in
some R-Levi subgroup `L` of `P`. The definition makes sense for any affine group scheme over any
commutative ring; its agreement with Serre's original definition (for `G` reductive over an
algebraically closed field, using parabolic subgroups) is not proved here. -/
def IsGCompletelyReducible
    (H : Subgroup (Points (Spec[R] A) (baseSpec R))) : Prop :=
  ∀ c : Cocharacter R (Spec[R] A),
    H ≤ dynamicParabolic R A c →
      ∃ L : Subgroup (Points (Spec[R] A) (baseSpec R)),
        IsRLeviOf R A L (dynamicParabolic R A c) ∧ H ≤ L

/-- Serre's `G`-irreducibility: a subgroup `H ≤ G(R)` is `G`-irreducible if it is not
contained in any proper R-parabolic subgroup of `G`. -/
def IsGIrreducible
    (H : Subgroup (Points (Spec[R] A) (baseSpec R))) : Prop :=
  ∀ c : Cocharacter R (Spec[R] A),
    H ≤ dynamicParabolic R A c → dynamicParabolic R A c = ⊤

/-- The unipotent-conjugacy condition. Given a set `S` of cocharacters and a subgroup `K ≤ G(R)`,
a subgroup `H ≤ G(R)` satisfies it if whenever `c ∈ S` and `H ≤ P_G(c)`, there exists
`u ∈ U_G(c) ∩ K` such that `H ≤ L_G(u · c)`.

This is not the published definition of relative complete reducibility: `S` and `K` are
unrelated here. The published definition (Attenborough–Bate–Gruchot–Litterick–Röhrle,
Definition 2.1) is `IsRelativelyGCompletelyReducible` in `CompleteReducibility.RelativeCR`. With
`S = Y(K)` and `K` the points of a closed subgroup scheme, the present condition is the one in
their Lemma 2.6(ii); it implies the published one
(`isRelativelyGCompletelyReducible_of_unipotent_conj`), and the converse is Lemma 2.6(ii) for
reductive `K` (`leviConjugacyImpliesUnipotentConjCondition_of_isReductive` in `CompleteReducibility.LeviConjugacyCR`). -/
def UnipotentConjCondition
    (S : Set (Cocharacter R (Spec[R] A)))
    (K H : Subgroup (Points (Spec[R] A) (baseSpec R))) : Prop :=
  ∀ c ∈ S, H ≤ dynamicParabolic R A c →
    ∃ u ∈ dynamicUnipotent R A c ⊓ K,
      H ≤ dynamicLevi R A (Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ u) c)

/-- Every `G`-irreducible subgroup is `G`-completely reducible. -/
theorem isGCompletelyReducible_of_isGIrreducible
    {H : Subgroup (Points (Spec[R] A) (baseSpec R))}
    (h : IsGIrreducible R A H) : IsGCompletelyReducible R A H := by
  intro c hle
  have htop : dynamicParabolic R A c = ⊤ := h c hle
  refine ⟨⊤, ?_, le_top⟩
  rw [htop]
  exact top_isRLeviOf_top R A

/-- The whole group `G(R)` is `G`-irreducible. -/
theorem isGIrreducible_top : IsGIrreducible R A ⊤ :=
  fun _ hle => top_le_iff.mp hle

/-- The whole group `G(R)` is `G`-completely reducible. -/
theorem isGCompletelyReducible_top : IsGCompletelyReducible R A ⊤ :=
  isGCompletelyReducible_of_isGIrreducible R A (isGIrreducible_top R A)

/-- The unipotent-conjugacy condition for `(Set.univ, ⊤)` implies `G`-complete reducibility. -/
theorem isGCompletelyReducible_of_unipotentConjCondition
    {H : Subgroup (Points (Spec[R] A) (baseSpec R))}
    (h : UnipotentConjCondition R A Set.univ ⊤ H) :
    IsGCompletelyReducible R A H := by
  intro c hle
  obtain ⟨u, ⟨hu, _⟩, hH⟩ := h c (Set.mem_univ c) hle
  refine ⟨dynamicLevi R A (Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ u) c), ?_, hH⟩
  rw [← conjSubgroup_dynamicLevi R A u c]
  exact isRLeviOf_conj_of_mem_unipotent R A c hu

/-- Conjugation invariance of `G`-irreducibility. -/
theorem isGIrreducible_conj_iff
    (g : Points (Spec[R] A) (baseSpec R))
    (H : Subgroup (Points (Spec[R] A) (baseSpec R))) :
    IsGIrreducible R A (conjSubgroup g H) ↔ IsGIrreducible R A H := by
  have hdir : ∀ (g' : Points (Spec[R] A) (baseSpec R))
      (H' : Subgroup (Points (Spec[R] A) (baseSpec R))),
      IsGIrreducible R A H' → IsGIrreducible R A (conjSubgroup g' H') := by
    intro g' H' hH' c hle
    let c' := Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ g'⁻¹) c
    have hH'_le : H' ≤ dynamicParabolic R A c' := by
      intro x hx
      rw [mem_dynamicParabolic_conj_iff, inv_inv]
      exact hle (by rw [mem_conjSubgroup_iff]; simpa [mul_assoc] using hx)
    have htop' : dynamicParabolic R A c' = ⊤ := hH' c' hH'_le
    rw [eq_top_iff]
    intro x _
    have hmem : g'⁻¹ * x * g' ∈ dynamicParabolic R A c' := by rw [htop']; trivial
    rw [mem_dynamicParabolic_conj_iff] at hmem
    simpa [mul_assoc] using hmem
  constructor
  · intro h
    have h' := hdir g⁻¹ (conjSubgroup g H) h
    have heq : conjSubgroup g⁻¹ (conjSubgroup g H) = H := by
      ext x; simp [mem_conjSubgroup_iff, mul_assoc]
    rwa [heq] at h'
  · exact hdir g H

/-- Conjugation invariance of `G`-complete reducibility. -/
theorem isGCompletelyReducible_conj_iff
    (g : Points (Spec[R] A) (baseSpec R))
    (H : Subgroup (Points (Spec[R] A) (baseSpec R))) :
    IsGCompletelyReducible R A (conjSubgroup g H) ↔ IsGCompletelyReducible R A H := by
  have hdir : ∀ (g' : Points (Spec[R] A) (baseSpec R))
      (H' : Subgroup (Points (Spec[R] A) (baseSpec R))),
      IsGCompletelyReducible R A H' → IsGCompletelyReducible R A (conjSubgroup g' H') := by
    intro g' H' hH' c hle
    let c' := Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ g'⁻¹) c
    have hH'_le : H' ≤ dynamicParabolic R A c' := by
      intro x hx
      rw [mem_dynamicParabolic_conj_iff, inv_inv]
      exact hle (by rw [mem_conjSubgroup_iff]; simpa [mul_assoc] using hx)
    obtain ⟨L', hL'_of, hH'_L'⟩ := hH' c' hH'_le
    refine ⟨conjSubgroup g' L', ?_, ?_⟩
    · have hconjP : conjSubgroup g' (dynamicParabolic R A c') = dynamicParabolic R A c := by
        ext x
        rw [mem_conjSubgroup_iff, mem_dynamicParabolic_conj_iff, inv_inv]
        simp [mul_assoc]
      rw [← hconjP]
      exact isRLeviOf_conj R A hL'_of g'
    · intro x hx
      rw [mem_conjSubgroup_iff] at hx ⊢
      exact hH'_L' hx
  constructor
  · intro h
    have h' := hdir g⁻¹ (conjSubgroup g H) h
    have heq : conjSubgroup g⁻¹ (conjSubgroup g H) = H := by
      ext x; simp [mem_conjSubgroup_iff, mul_assoc]
    rwa [heq] at h'
  · exact hdir g H

end DefinitionsAndBasic

/-! ### Limit-map description of `L_G(u · c)` -/

section LimitCriterion

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]

/-- For `p ∈ P_G(c)` and `u ∈ U_G(c)`, `p ∈ L_G(u · c)` if and only if
`lim_{t → 0} c(t) p c(t)⁻¹ = u⁻¹ p u`. (A consequence of the properties of `limitMap` and
`limitRetract`; not the Hilbert–Mumford theorem.) -/
theorem mem_dynamicLevi_conj_unipotent_iff_limitMap_eq
    (c : Cocharacter R (Spec[R] A))
    {p u : Points (Spec[R] A) (baseSpec R)}
    (hp : p ∈ dynamicParabolic R A c)
    (hu : u ∈ dynamicUnipotent R A c) :
    p ∈ dynamicLevi R A (Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ u) c) ↔
      limitMap R A c ⟨p, hp⟩ = u⁻¹ * p * u := by
  obtain ⟨hu_p, hu_lim⟩ := (mem_dynamicUnipotent_iff R A c u).mp hu
  have hconj_p : u⁻¹ * p * u ∈ dynamicParabolic R A c :=
    mul_mem (mul_mem (inv_mem hu_p) hp) hu_p
  have hlim_conj : limitMap R A c ⟨u⁻¹ * p * u, hconj_p⟩ = limitMap R A c ⟨p, hp⟩ := by
    have h1 : (⟨u⁻¹ * p * u, hconj_p⟩ : dynamicParabolic R A c) =
        ⟨u, hu_p⟩⁻¹ * ⟨p, hp⟩ * ⟨u, hu_p⟩ := by ext; rfl
    rw [h1, map_mul, map_mul, map_inv, hu_lim, inv_one, one_mul, mul_one]
  rw [mem_dynamicLevi_conj_iff]
  constructor
  · intro hl
    have hret : limitMap R A c ⟨u⁻¹ * p * u, hconj_p⟩ = u⁻¹ * p * u :=
      congrArg Subtype.val (limitRetract_of_mem_levi R A c ⟨u⁻¹ * p * u, hl⟩)
    exact hlim_conj.symm.trans hret
  · intro heq
    rw [← heq]
    exact limitMap_mem_dynamicLevi R A c ⟨p, hp⟩

end LimitCriterion

/-! ### Diagonalisation of cocharacters of `GL_n` and `GL_n`-complete reducibility -/

section GLCompleteReducibility

variable (K : Type u) [Field K] {n : Type} [Fintype n] [DecidableEq n]

/-- Helper: elementary transvection `I + E_{a b} ∈ GL(n, K)` for `a ≠ b` (valid over every field `K`,
including `𝔽₂`). -/
private def elementaryTransvection {a b : n} (hab : a ≠ b) :
    Matrix.GeneralLinearGroup n K where
  val := 1 + Matrix.single a b (1 : K)
  inv := 1 - Matrix.single a b (1 : K)
  val_inv := by
    have hsq : Matrix.single a b (1 : K) * Matrix.single a b (1 : K) = 0 := by
      apply Matrix.ext; intro r s
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hkb : k = b
      · subst hkb; simp [Matrix.single_apply, hab]
      · simp [Matrix.single_apply, Ne.symm hkb]
    rw [mul_sub, add_mul, add_mul, one_mul, one_mul, mul_one, hsq, add_zero, add_sub_cancel_right]
  inv_val := by
    have hsq : Matrix.single a b (1 : K) * Matrix.single a b (1 : K) = 0 := by
      apply Matrix.ext; intro r s
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hkb : k = b
      · subst hkb; simp [Matrix.single_apply, hab]
      · simp [Matrix.single_apply, Ne.symm hkb]
    rw [sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hsq, add_zero, add_sub_cancel_right]

/-- Action of `GL(n, K)` on `n → K` via `Matrix.mulVec`. -/
private lemma toLinearEquivHom_apply (M : Matrix.GeneralLinearGroup n K) (v : n → K) :
    GL.toLinearEquivHom K n M v = M.val.mulVec v := rfl

/-- Helper: if `W ≤ (n → K)` is stabilised by `P_{GL_n}(w)` for weights `w : n → ℤ`, then `W` is
a direct sum of full `w`-weight spaces, so the span of `{e_i | e_i ∉ W}` is a complement of `W`
stabilised by `L_{GL_n}(w)`. -/
private lemma exists_levi_invariant_compl_of_parabolic_le_stab
    (w : n → ℤ) (W : Submodule K (n → K))
    (hP : ∀ M : Matrix.GeneralLinearGroup n K,
      (∀ i j : n, w i < w j → M.val i j = 0) → ∀ v ∈ W, M.val.mulVec v ∈ W) :
    ∃ W' : Submodule K (n → K),
      IsCompl W W' ∧
      ∀ M : Matrix.GeneralLinearGroup n K,
        (∀ i j : n, w i ≠ w j → M.val i j = 0) → ∀ v ∈ W', M.val.mulVec v ∈ W' := by
  classical
  -- Step 1: Every elementary transvection `I + E_{a b}` with `a ≠ b` and `w b ≤ w a` preserves `W`.
  have htrans : ∀ {a b : n} (hab : a ≠ b), w b ≤ w a → ∀ v ∈ W,
      v + v b • Pi.single a (1 : K) ∈ W := by
    intro a b hab hle v hv
    have hM := hP (elementaryTransvection K hab) (fun i j hij => by
      change (1 + Matrix.single a b (1 : K)) i j = 0
      have hneij : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
      rw [Matrix.add_apply, Matrix.one_apply_ne hneij, zero_add]
      by_cases hia : a = i ∧ b = j
      · exfalso; rcases hia with ⟨rfl, rfl⟩; omega
      · simp [hia]) v hv
    have heq : (elementaryTransvection K hab).val.mulVec v = v + v b • Pi.single a (1 : K) := by
      funext i
      change ((1 + Matrix.single a b (1 : K)).mulVec v) i = _
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.mulVec, dotProduct]
      by_cases hia : i = a
      · subst hia
        rw [Pi.single_eq_same, mul_one, Finset.sum_eq_single b]
        · simp
        · intro k _ hkb; simp [Ne.symm hkb]
        · intro h; exact absurd (Finset.mem_univ b) h
      · rw [Pi.single_eq_of_ne hia, mul_zero]
        congr 1
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [Ne.symm hia]
    rwa [heq] at hM
  -- Step 2: By strong induction on support cardinality, for every `v ∈ W` and every `i` with `v i ≠ 0`,
  -- the standard basis vector `Pi.single i 1` lies in `W`
  have hsupp : ∀ (k : ℕ) (v : n → K), v ∈ W →
      (Finset.univ.filter fun i : n => v i ≠ 0).card ≤ k →
      ∀ i : n, v i ≠ 0 → Pi.single i (1 : K) ∈ W := by
    intro k
    induction k with
    | zero =>
      intro v _ hcard i hi
      exfalso
      have hmem : i ∈ Finset.univ.filter (fun j : n => v j ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    | succ m ih =>
      intro v hv hcard i hi
      let S := Finset.univ.filter (fun j : n => v j ≠ 0)
      by_cases h1 : S.card ≤ 1
      · -- `v` is a nonzero scalar multiple of `Pi.single i 1`
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hSeq : S = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hiS, fun j hj => by
          by_contra hji
          have h2 : 2 ≤ S.card := by
            have hsub : ({i, j} : Finset n) ⊆ S := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair (Ne.symm hji)] at hc
            exact hc
          omega⟩
        have hv_eq : v = v i • Pi.single i (1 : K) := by
          funext j
          by_cases hji : j = i
          · subst hji; simp
          · have hjS : j ∉ S := by rw [hSeq]; simp [hji]
            have hvj : v j = 0 := by
              by_contra hne
              exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
            simp [hvj, Pi.single_eq_of_ne hji]
        have hsmul : (v i)⁻¹ • (v i • Pi.single i (1 : K)) ∈ W :=
          hv_eq ▸ W.smul_mem (v i)⁻¹ hv
        rwa [smul_smul, inv_mul_cancel₀ hi, one_smul] at hsmul
      · -- `S.card ≥ 2`: pick some `j ∈ S` with `j ≠ i`, apply transvection to get one basis vector in `W`
        have hex : ∃ j ∈ S, j ≠ i := by
          have h2 : 1 < S.card := by omega
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
          by_cases hai : a = i
          · exact ⟨b, hb, fun h => hab (hai.trans h.symm)⟩
          · exact ⟨a, ha, hai⟩
        obtain ⟨j, hjS, hji⟩ := hex
        have hj : v j ≠ 0 := (Finset.mem_filter.mp hjS).2
        -- Pick `a, b ∈ {i, j}` with `a ≠ b` and `w b ≤ w a`: then `e_a ∈ W`
        have hpeel : ∀ (a b : n), a ≠ b → v a ≠ 0 → v b ≠ 0 → w b ≤ w a →
            Pi.single i (1 : K) ∈ W := by
          intro a b hab hva hvb hwle
          have hadd := htrans hab hwle v hv
          have he_a_smul : v b • Pi.single a (1 : K) ∈ W := by
            have := W.sub_mem hadd hv
            simpa using this
          have he_a : Pi.single a (1 : K) ∈ W := by
            have := W.smul_mem (v b)⁻¹ he_a_smul
            rwa [smul_smul, inv_mul_cancel₀ hvb, one_smul] at this
          by_cases hia : i = a
          · rwa [hia]
          · -- Subtract `v a • e_a` from `v` to reduce support cardinality by 1
            let v' : n → K := v - v a • Pi.single a (1 : K)
            have hv'W : v' ∈ W := W.sub_mem hv (W.smul_mem (v a) he_a)
            have hv'i : v' i ≠ 0 := by
              simpa [v', Pi.single_eq_of_ne hia] using hi
            have hS' : (Finset.univ.filter fun x : n => v' x ≠ 0) ⊆ S.erase a := by
              intro x hx
              have hxne : v' x ≠ 0 := (Finset.mem_filter.mp hx).2
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩⟩
              · intro hxa; subst hxa; simp [v'] at hxne
              · intro hvx
                apply hxne
                have hxa : x ≠ a := fun h => by subst h; exact hva hvx
                simp [v', hvx, Pi.single_eq_of_ne hxa]
            have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hva⟩
            have hcard' : (Finset.univ.filter fun x : n => v' x ≠ 0).card ≤ m := by
              have hScard : S.card ≤ m + 1 := hcard
              have hle1 := Finset.card_le_card hS'
              rw [Finset.card_erase_of_mem haS] at hle1
              omega
            exact ih v' hv'W hcard' i hv'i
        rcases le_total (w j) (w i) with hle | hle
        · exact hpeel i j hji.symm hi hj hle
        · exact hpeel j i hji hj hi hle
  -- Step 3: Define `W' := span {e_i | e_i ∉ W}`
  let I : Set n := {i : n | Pi.single i (1 : K) ∈ W}
  let W' : Submodule K (n → K) := Submodule.span K {v : n → K | ∃ i ∉ I, v = Pi.single i (1 : K)}
  have hmem_W_iff : ∀ v : n → K, v ∈ W ↔ ∀ i : n, v i ≠ 0 → i ∈ I := by
    intro v
    constructor
    · intro hv i hi
      exact hsupp (Finset.univ.filter fun j : n => v j ≠ 0).card v hv le_rfl i hi
    · intro h
      have hv_eq : v = ∑ i : n, v i • Pi.single i (1 : K) := by
        funext a; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv_eq]
      refine Submodule.sum_mem W fun i _ => ?_
      by_cases hvi : v i = 0
      · rw [hvi, zero_smul]; exact W.zero_mem
      · exact W.smul_mem (v i) (h i hvi)
  have hmem_W'_iff : ∀ v : n → K, v ∈ W' ↔ ∀ i : n, v i ≠ 0 → i ∉ I := by
    intro v
    constructor
    · intro hv
      refine Submodule.span_induction (p := fun u _ => ∀ i : n, u i ≠ 0 → i ∉ I) ?_ ?_ ?_ ?_ hv
      · rintro u ⟨j, hj, rfl⟩ i hi
        have hij : i = j := by
          by_contra hne; exact hi (Pi.single_eq_of_ne hne 1)
        exact hij ▸ hj
      · intro i hi; exact absurd rfl hi
      · intro x y _ _ hx hy i hi hiI
        apply hi
        have hx0 : x i = 0 := by by_contra h; exact hx i h hiI
        have hy0 : y i = 0 := by by_contra h; exact hy i h hiI
        simp [hx0, hy0]
      · intro r x _ hx i hi
        exact hx i (fun h => hi (by simp [h]))
    · intro h
      have hv_eq : v = ∑ i : n, v i • Pi.single i (1 : K) := by
        funext a; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv_eq]
      refine Submodule.sum_mem W' fun i _ => ?_
      by_cases hvi : v i = 0
      · rw [hvi, zero_smul]; exact W'.zero_mem
      · exact W'.smul_mem (v i) (Submodule.subset_span ⟨i, h i hvi, rfl⟩)
  -- Step 4: `I` is closed under equal weights (`i ∈ I ∧ w j = w i → j ∈ I`)
  have hI_weight : ∀ {i j : n}, i ∈ I → w j = w i → j ∈ I := by
    intro i j hi hw
    by_cases hji : j = i
    · exact hji ▸ hi
    · have hadd := htrans hji (le_of_eq hw.symm) (Pi.single i (1 : K)) hi
      have hsub := W.sub_mem hadd hi
      have heq : (Pi.single i (1 : K) + ((Pi.single i (1 : K) : n → K) i) • Pi.single j (1 : K)) -
          Pi.single i (1 : K) = Pi.single j (1 : K) := by
        rw [Pi.single_eq_same, one_smul, add_sub_cancel_left]
      change Pi.single j (1 : K) ∈ W
      exact heq ▸ hsub
  -- Step 5: Verify `IsCompl W W'` and `L_{GL_n}(w)`-invariance of `W'`
  refine ⟨W', ⟨?_, ?_⟩, ?_⟩
  · rw [Submodule.disjoint_def]
    intro v hvW hvW'
    funext i
    by_contra hvi
    exact (hmem_W'_iff v).mp hvW' i hvi ((hmem_W_iff v).mp hvW i hvi)
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    let v1 : n → K := fun i => if i ∈ I then v i else 0
    let v2 : n → K := fun i => if i ∈ I then 0 else v i
    have hv12 : v1 + v2 = v := by
      funext i; by_cases hi : i ∈ I <;> simp [v1, v2, hi]
    rw [← hv12]
    refine Submodule.add_mem_sup ((hmem_W_iff v1).mpr ?_) ((hmem_W'_iff v2).mpr ?_)
    · intro i hi; by_contra h; simp [v1, h] at hi
    · intro i hi h; simp [v2, h] at hi
  · intro M hM v hvW'
    rw [hmem_W'_iff]
    intro i hi hiI
    -- `(M *ᵥ v) i = ∑ j, M i j * v j ≠ 0`, so there exists `j` with `M i j ≠ 0` and `v j ≠ 0`
    have hex : ∃ j : n, M.val i j * v j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hi
      exact Finset.sum_eq_zero fun j _ => hall j
    obtain ⟨j, hj⟩ := hex
    have hMij : M.val i j ≠ 0 := left_ne_zero_of_mul hj
    have hvj : v j ≠ 0 := right_ne_zero_of_mul hj
    have hw : w j = w i := by
      by_contra hne; exact hMij (hM i j (Ne.symm hne))
    have hjI : j ∈ I := hI_weight hiI hw
    exact (hmem_W'_iff v).mp hvW' j hvj hjI

/-- Helper: given a finite weight flag `F_m = span {e_i | m ≤ w i}` stabilised by `H ≤ GL(n, K)`,
if `H` is linearly completely reducible then there exists `u ∈ GL(n, K)` in `P_{GL_n}(w)` such that
`u⁻¹ H u ≤ L_{GL_n}(w)`. -/
private lemma exists_parabolic_conj_into_levi_of_linearly_cr
    (w : n → ℤ) (H : Subgroup (Matrix.GeneralLinearGroup n K))
    (hcr : GL.IsLinearlyCompletelyReducible H)
    (hH : ∀ h ∈ H, ∀ i j : n, w i < w j → h.val i j = 0) :
    ∃ u : Matrix.GeneralLinearGroup n K,
      (∀ i j : n, w i < w j → u.val i j = 0) ∧
      ∀ h ∈ H, ∀ i j : n, w i ≠ w j → (u⁻¹ * h * u).val i j = 0 := by
  classical
  -- For each weight `m : ℤ`, define `V_m := span {e_i | w i = m}` and `F_m := span {e_i | m ≤ w i}`,
  -- and `F_gt m := span {e_i | m < w i}`.
  let Fge (m : ℤ) : Submodule K (n → K) :=
    { carrier := {v : n → K | ∀ i : n, w i < m → v i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {x y} hx hy i hi => by simp [hx i hi, hy i hi]
      smul_mem' := fun r x hx i hi => by simp [hx i hi] }
  let Fgt (m : ℤ) : Submodule K (n → K) :=
    { carrier := {v : n → K | ∀ i : n, w i ≤ m → v i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {x y} hx hy i hi => by simp [hx i hi, hy i hi]
      smul_mem' := fun r x hx i hi => by simp [hx i hi] }
  -- Every `Fge m` and `Fgt m` is `H`-invariant
  have hFge_inv : ∀ (m : ℤ) (h : H), ∀ v ∈ Fge m, GL.toLinearEquivHom K n h.1 v ∈ Fge m := by
    intro m h v hv i hi
    change ∑ j : n, h.1.val i j * v j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hw : w i < w j
    · rw [hH h.1 h.2 i j hw, zero_mul]
    · rw [hv j (by omega), mul_zero]
  have hFgt_inv : ∀ (m : ℤ) (h : H), ∀ v ∈ Fgt m, GL.toLinearEquivHom K n h.1 v ∈ Fgt m := by
    intro m h v hv i hi
    change ∑ j : n, h.1.val i j * v j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hw : w i < w j
    · rw [hH h.1 h.2 i j hw, zero_mul]
    · rw [hv j (by omega), mul_zero]
  -- For each `m : ℤ`, by complete reducibility choose an `H`-invariant complement `C_m` of `Fgt m`
  -- in `n → K`, and set `U_m := Fge m ⊓ C_m`. Then `Fge m = Fgt m ⊕ U_m` and `U_m` is `H`-invariant
  have hUm : ∀ m : ℤ, ∃ U : Submodule K (n → K),
      U ≤ Fge m ∧
      Disjoint (Fgt m) U ∧
      Fgt m ⊔ U = Fge m ∧
      ∀ (h : H), ∀ v ∈ U, GL.toLinearEquivHom K n h.1 v ∈ U := by
    intro m
    obtain ⟨C, hC_inv, hC_compl⟩ := hcr (Fgt m) (hFgt_inv m)
    refine ⟨Fge m ⊓ C, inf_le_left, ?_, ?_, ?_⟩
    · exact hC_compl.disjoint.mono_right inf_le_right
    · apply le_antisymm
      · refine sup_le (fun v hv i hi => hv i (le_of_lt hi)) inf_le_left
      · intro v hv
        have htop : v ∈ Fgt m ⊔ C := by rw [hC_compl.sup_eq_top]; trivial
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp htop
        have hb_ge : b ∈ Fge m := by
          have : b = v - a := eq_sub_of_add_eq' hab
          rw [this]
          exact (Fge m).sub_mem hv (fun i hi => ha i (le_of_lt hi))
        rw [← hab]
        exact Submodule.add_mem_sup ha ⟨hb_ge, hb⟩
    · intro h v ⟨hv1, hv2⟩
      exact ⟨hFge_inv m h v hv1, hC_inv h v hv2⟩
  choose U hU_le hU_disj hU_sup hU_inv using hUm
  -- For every basis vector `e_j` (`j : n`), `e_j ∈ Fge (w j) = Fgt (w j) ⊔ U (w j)`, so decompose
  -- `e_j = a_j + u_j` with `a_j ∈ Fgt (w j)` and `u_j ∈ U (w j)`
  -- Define `u : Matrix n n K` whose `j`-th column is `u_j`
  have hdecomp : ∀ j : n, ∃ u_j : n → K,
      u_j ∈ U (w j) ∧ (Pi.single j (1 : K) - u_j) ∈ Fgt (w j) := by
    intro j
    have hej : Pi.single j (1 : K) ∈ Fge (w j) := fun i hi =>
      Pi.single_eq_of_ne (fun h => by subst h; exact lt_irrefl _ hi) 1
    rw [← hU_sup (w j)] at hej
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hej
    refine ⟨b, hb, ?_⟩
    have : Pi.single j (1 : K) - b = a := by rw [← hab, add_sub_cancel_right]
    rwa [this]
  choose ucol hucol_U hucol_diff using hdecomp
  let uMat : Matrix n n K := Matrix.of fun i j => ucol j i
  -- Check `uMat i j = 0` when `w i < w j`, and `uMat i j = δ_{i j}` when `w i = w j`
  have hu_lt : ∀ i j : n, w i < w j → uMat i j = 0 := fun i j hij =>
    hU_le (w j) (hucol_U j) i hij
  have hu_eq : ∀ i j : n, w i = w j → uMat i j = if i = j then 1 else 0 := by
    intro i j hij
    have hdiff := hucol_diff j i (le_of_eq hij)
    simp only [Pi.sub_apply, sub_eq_zero] at hdiff
    change ucol j i = _
    rw [← hdiff, Pi.single_apply]
  -- Hence `uMat` is unitriangular with respect to `w` (all diagonal blocks are `I`), so invertible
  have hu_inj : Function.Injective (Matrix.toLin' uMat) := by
    intro v₁ v₂ h
    rw [← sub_eq_zero]
    have h0 : Matrix.toLin' uMat (v₁ - v₂) = 0 := by rw [map_sub, h, sub_self]
    by_contra hne
    have hex : ∃ i : n, (v₁ - v₂) i ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    let S := Finset.univ.filter fun i : n => (v₁ - v₂) i ≠ 0
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i, hiS, himin⟩ := S.exists_min_image w hSne
    have hvi : (v₁ - v₂) i ≠ 0 := (Finset.mem_filter.mp hiS).2
    have hcoord : (Matrix.toLin' uMat (v₁ - v₂)) i = 0 := congrFun h0 i
    change ∑ j : n, uMat i j * (v₁ - v₂) j = 0 at hcoord
    rw [Finset.sum_eq_single i] at hcoord
    · rw [hu_eq i i rfl] at hcoord
      simp only [↓reduceIte, one_mul] at hcoord
      exact hvi hcoord
    · intro j _ hji
      by_cases hvj : (v₁ - v₂) j = 0
      · rw [hvj, mul_zero]
      · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩
        have hle : w i ≤ w j := himin j hjS
        rcases lt_or_eq_of_le hle with hlt | heq
        · rw [hu_lt i j hlt, zero_mul]
        · rw [hu_eq i j heq]
          simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hu_bij : Function.Bijective (Matrix.toLin' uMat) :=
    ⟨hu_inj, LinearMap.injective_iff_surjective.mp hu_inj⟩
  let uPair := GL.ofLinearEquivMatrix K uMat (LinearEquiv.ofBijective (Matrix.toLin' uMat) hu_bij) rfl
  let u : Matrix.GeneralLinearGroup n K := uPair.1
  have hu_val : u.val = uMat := uPair.2
  refine ⟨u, hu_lt, ?_⟩
  intro h hh i j hne
  let c : n → K := fun a => (u⁻¹ * h * u).val a j
  have hcol_eq : h.val.mulVec (ucol j) = ∑ a : n, c a • ucol a := by
    have h1 : (h.val * u.val).mulVec (Pi.single j (1 : K)) =
        (u.val * (u⁻¹ * h * u).val).mulVec (Pi.single j (1 : K)) := by
      congr 1
      have : (u * (u⁻¹ * h * u)).val = (h * u).val := by
        congr 1; group
      exact this.symm
    have hL : (h.val * u.val).mulVec (Pi.single j (1 : K)) = h.val.mulVec (ucol j) := by
      rw [← Matrix.mulVec_mulVec]
      congr 1
      funext r
      change ∑ k : n, uMat r k * (Pi.single j (1 : K) : n → K) k = ucol j r
      rw [Finset.sum_eq_single j]
      · simp [uMat]
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    have hR : (u.val * (u⁻¹ * h * u).val).mulVec (Pi.single j (1 : K)) =
        ∑ a : n, c a • ucol a := by
      rw [← Matrix.mulVec_mulVec]
      funext r
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hc_a : ((u⁻¹ * h * u).val.mulVec (Pi.single j (1 : K))) a = c a := by
        change ∑ k : n, (u⁻¹ * h * u).val a k * (Pi.single j (1 : K) : n → K) k = c a
        rw [Finset.sum_eq_single j]
        · simp [c]
        · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      change uMat r a * ((u⁻¹ * h * u).val.mulVec (Pi.single j (1 : K))) a = c a * ucol a r
      rw [hc_a, mul_comm]; rfl
    rw [← hL, ← hR, h1]
  -- Since `ucol j ∈ U (w j)` and `U (w j)` is `H`-invariant, `∑ a, c a • ucol a ∈ U (w j)`
  -- Show `c i = 0` whenever `w i ≠ w j` using the direct-sum independence of `U m` (`Fgt m ⊓ U m = ⊥`)
  have hsum_U : (∑ a : n, c a • ucol a) ∈ U (w j) := by
    rw [← hcol_eq]
    exact hU_inv (w j) ⟨h, hh⟩ (ucol j) (hucol_U j)
  -- First, for every `a` with `w a < w j`, `c a = 0` (by taking minimal `w a < w j` with `c a ≠ 0`,
  -- since `∑ a, c a • ucol a ∈ U (w j) ≤ Fge (w j)` vanishes on all coords `< w j`)
  have hc_lt : ∀ a : n, w a < w j → c a = 0 := by
    by_contra hex
    push Not at hex
    let S := Finset.univ.filter fun a : n => w a < w j ∧ c a ≠ 0
    have hSne : S.Nonempty := by
      obtain ⟨a, ha1, ha2⟩ := hex; exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha1, ha2⟩⟩
    obtain ⟨a, haS, hamin⟩ := S.exists_min_image w hSne
    obtain ⟨_, hwa_lt, hca_ne⟩ := Finset.mem_filter.mp haS
    have h0 : (∑ b : n, c b • ucol b) a = 0 := hU_le (w j) hsum_U a hwa_lt
    rw [Finset.sum_apply] at h0
    rw [Finset.sum_eq_single a] at h0
    · simp only [Pi.smul_apply, smul_eq_mul] at h0
      have hua : ucol a a = 1 := by
        have := hu_eq a a rfl; simpa [uMat] using this
      rw [hua, mul_one] at h0
      exact hca_ne h0
    · intro b _ hba
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hcb : c b = 0
      · rw [hcb, zero_mul]
      · have hwb_ge : w a ≤ w b := by
          by_cases hwb_lt : w b < w j
          · exact hamin b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hwb_lt, hcb⟩)
          · omega
        rcases lt_or_eq_of_le hwb_ge with hlt | heq
        · have : ucol b a = 0 := hu_lt a b hlt
          rw [this, mul_zero]
        · have : ucol b a = 0 := by
            have := hu_eq a b heq; simpa [uMat, Ne.symm hba] using this
          rw [this, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  -- Next, split `∑ a, c a • ucol a = (∑_{w a = w j} c a • ucol a) + (∑_{w a > w j} c a • ucol a)`:
  -- The first sum lies in `U (w j)`, the second lies in `Fgt (w j)`, and their sum lies in `U (w j)`
  -- By `Disjoint (Fgt (w j)) (U (w j))`, the second sum `∑_{w a > w j} c a • ucol a = 0`
  have hgt_zero : (∑ a ∈ Finset.univ.filter (fun a : n => w j < w a), c a • ucol a) = 0 := by
    let v_eq := ∑ a ∈ Finset.univ.filter (fun a : n => w a = w j), c a • ucol a
    let v_gt := ∑ a ∈ Finset.univ.filter (fun a : n => w j < w a), c a • ucol a
    have hsplit : (∑ a : n, c a • ucol a) = v_eq + v_gt := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun a _ h1 h2 => by omega)]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
      have hwa : w a < w j := by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        omega
      rw [hc_lt a hwa, zero_smul]
    have hveq_U : v_eq ∈ U (w j) := by
      refine Submodule.sum_mem _ fun a ha => ?_
      have hwa : w a = w j := (Finset.mem_filter.mp ha).2
      exact (U (w j)).smul_mem (c a) (hwa ▸ hucol_U a)
    have hvgt_Fgt : v_gt ∈ Fgt (w j) := by
      refine Submodule.sum_mem _ fun a ha => ?_
      have hwa : w j < w a := (Finset.mem_filter.mp ha).2
      exact (Fgt (w j)).smul_mem (c a) (fun r hr => hU_le (w a) (hucol_U a) r (by omega))
    have hvgt_U : v_gt ∈ U (w j) := by
      have : v_gt = (∑ a : n, c a • ucol a) - v_eq := eq_sub_of_add_eq' hsplit.symm
      rw [this]
      exact (U (w j)).sub_mem hsum_U hveq_U
    exact Submodule.disjoint_def.mp (hU_disj (w j)) v_gt hvgt_Fgt hvgt_U
  -- Since `(ucol a)` are linearly independent (columns of invertible `uMat`), `c a = 0` for `w j < w a`
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hc_lt i hlt
  · -- `w j < w i`: write `v_gt = uMat *ᵥ v'` where `v' a = if w j < w a then c a else 0`
    let v' : n → K := fun a => if w j < w a then c a else 0
    have hv'_mul : Matrix.toLin' uMat v' = 0 := by
      rw [← hgt_zero]
      funext r
      rw [Finset.sum_apply]
      change ∑ a : n, uMat r a * v' a =
        ∑ a ∈ Finset.univ.filter (fun a : n => w j < w a), (c a • ucol a) r
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hwa : w j < w a
      · simp [v', hwa, uMat, mul_comm]
      · simp [v', hwa]
    have hv'0 : v' = 0 := hu_inj (hv'_mul.trans (map_zero _).symm)
    have hvi0 : v' i = 0 := congrFun hv'0 i
    simpa [v', hgt, c] using hvi0

/-- For any field `K`, any finite index type `n`, and any subgroup `H ≤ GL(n, K)`: `H` is
`GL_n`-completely reducible (Serre's definition in the R-parabolic formulation of
`IsGCompletelyReducible`, with cocharacters over `K`) if and only if `K^n` is a completely reducible
`H`-module. -/
theorem GL.isGCompletelyReducible_iff_isLinearlyCompletelyReducible
    (H : Subgroup (Matrix.GeneralLinearGroup n K)) :
    IsGCompletelyReducible K (GLHopf K n) (H.map (GL.ofMatrix K).toMonoidHom) ↔
      GL.IsLinearlyCompletelyReducible H := by
  let HG := H.map (GL.ofMatrix K).toMonoidHom
  constructor
  · -- (⇒) `GL_n`-cr implies linear complete reducibility
    intro hGcr W hW_inv
    -- Choose an arbitrary complement `W₀` of `W` in `n → K`, and build a basis adapted to `W ⊕ W₀`
    obtain ⟨W₀, hW₀⟩ := Submodule.exists_isCompl W
    let eW : (W × W₀) ≃ₗ[K] (n → K) := Submodule.prodEquivOfIsCompl W W₀ hW₀
    let bW := Module.Basis.ofVectorSpace K W
    let bW₀ := Module.Basis.ofVectorSpace K W₀
    let Bsum : Module.Basis
        (Module.Basis.ofVectorSpaceIndex K W ⊕ Module.Basis.ofVectorSpaceIndex K W₀) K (n → K) :=
      (bW.prod bW₀).map eW
    have : Finite (Module.Basis.ofVectorSpaceIndex K W) :=
      Module.Finite.finite_basis bW
    let : Fintype (Module.Basis.ofVectorSpaceIndex K W) := Fintype.ofFinite _
    have : Finite (Module.Basis.ofVectorSpaceIndex K W₀) :=
      Module.Finite.finite_basis bW₀
    let : Fintype (Module.Basis.ofVectorSpaceIndex K W₀) := Fintype.ofFinite _
    have hcard : Fintype.card n =
        Fintype.card (Module.Basis.ofVectorSpaceIndex K W ⊕ Module.Basis.ofVectorSpaceIndex K W₀) := by
      have h1 := Module.finrank_eq_card_basis (Pi.basisFun K n)
      have h2 := Module.finrank_eq_card_basis Bsum
      omega
    let eIdx : n ≃ Module.Basis.ofVectorSpaceIndex K W ⊕ Module.Basis.ofVectorSpaceIndex K W₀ :=
      Fintype.equivOfCardEq hcard
    let B : Module.Basis n K (n → K) := Bsum.reindex eIdx.symm
    let w : n → ℤ := fun i => match eIdx i with | Sum.inl _ => 1 | Sum.inr _ => 0
    let gMat : Matrix n n K := Matrix.of fun i j => B j i
    have hg_lin : Matrix.toLin' gMat = B.equivFun.symm.toLinearMap := by
      apply (Pi.basisFun K n).ext; intro j
      funext i
      simp only [gMat, Pi.basisFun_apply,
        LinearEquiv.coe_toLinearMap, Module.Basis.equivFun_symm_apply, Pi.single_apply,
        ite_smul, one_smul, zero_smul, Finset.sum_apply]
      symm
      rw [Finset.sum_eq_single j]
      · simp
      · intro c _ hcj; simp [hcj]
      · intro h; exact absurd (Finset.mem_univ j) h
    let gPair := GL.ofLinearEquivMatrix K gMat B.equivFun.symm hg_lin
    let g : Matrix.GeneralLinearGroup n K := gPair.1
    let gEquiv : (n → K) ≃ₗ[K] (n → K) := GL.toLinearEquivHom K n g
    let Wstd : Submodule K (n → K) := W.comap gEquiv.toLinearMap
    have heW_apply : ∀ (x : W) (y : W₀), eW (x, y) = (x : n → K) + (y : n → K) :=
      fun _ _ => rfl
    have hWstd_iff : ∀ v : n → K, v ∈ Wstd ↔ ∀ i : n, w i = 0 → v i = 0 := by
      intro v
      have hg_apply : gEquiv v = B.equivFun.symm v := by
        change Matrix.toLin' g.val v = _; rw [gPair.2, hg_lin]; rfl
      have hmem : gEquiv v ∈ W ↔ ∀ i : n, w i = 0 → v i = 0 := by
        rw [hg_apply]
        have hdecomp : B.equivFun.symm v =
            eW (∑ a : Module.Basis.ofVectorSpaceIndex K W, v (eIdx.symm (Sum.inl a)) • bW a,
                ∑ b : Module.Basis.ofVectorSpaceIndex K W₀, v (eIdx.symm (Sum.inr b)) • bW₀ b) := by
          rw [Module.Basis.equivFun_symm_apply]
          simp only [B, Bsum, Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.map_apply]
          rw [← eIdx.symm.sum_comp (fun x => v x • eW ((bW.prod bW₀) (eIdx x)))]
          simp only [Equiv.apply_symm_apply, Fintype.sum_sum_type, ← map_smul, ← map_sum]
          congr 1
          apply Prod.ext
          · simp [Module.Basis.prod_apply, Prod.fst_sum]
          · simp [Module.Basis.prod_apply, Prod.snd_sum]
        rw [hdecomp]
        constructor
        · intro hW i hwi
          rw [heW_apply] at hW
          let pW : W := ∑ a : Module.Basis.ofVectorSpaceIndex K W,
            v (eIdx.symm (Sum.inl a)) • bW a
          let pW₀ : W₀ := ∑ b : Module.Basis.ofVectorSpaceIndex K W₀,
            v (eIdx.symm (Sum.inr b)) • bW₀ b
          have hpart2W : (pW₀ : n → K) ∈ W := by
            have := W.sub_mem hW pW.2; simpa [pW, pW₀] using this
          have hzero : pW₀ = 0 := by
            apply Subtype.ext
            exact Submodule.disjoint_def.mp hW₀.disjoint _ hpart2W pW₀.2
          cases h : eIdx i with
          | inl a => simp [w, h] at hwi
          | inr b =>
            have hcoeff := Fintype.linearIndependent_iff.mp bW₀.linearIndependent
              (fun x => v (eIdx.symm (Sum.inr x))) hzero b
            have hi_eq : eIdx.symm (Sum.inr b) = i := by rw [← h, Equiv.symm_apply_apply]
            rwa [hi_eq] at hcoeff
        · intro hzero
          have h2 : (∑ b : Module.Basis.ofVectorSpaceIndex K W₀,
                v (eIdx.symm (Sum.inr b)) • bW₀ b) = 0 := by
            refine Finset.sum_eq_zero fun b _ => ?_
            have hv0 : v (eIdx.symm (Sum.inr b)) = 0 := hzero _ (by simp [w])
            rw [hv0, zero_smul]
          rw [h2, heW_apply, ZeroMemClass.coe_zero, add_zero]
          exact (∑ a : Module.Basis.ofVectorSpaceIndex K W,
            v (eIdx.symm (Sum.inl a)) • bW a).2
      exact hmem
    -- Now `c := g · cocharOfWeights w` has `P_{GL_n}(c) = Stab(W)`
    let c := Cocharacter.conj K ((baseSpecIsoUnit K).inv ≫ GL.ofMatrix K g)
      (GL.cocharOfWeights K w)
    have hP_eq_stab : ∀ M : Matrix.GeneralLinearGroup n K,
        GL.ofMatrix K M ∈ dynamicParabolic K (GLHopf K n) c ↔
          ∀ v ∈ W, M.val.mulVec v ∈ W := by
      intro M
      rw [mem_dynamicParabolic_conj_iff, ← map_inv, ← map_mul, ← map_mul,
        GL.mem_dynamicParabolic_cocharOfWeights_iff]
      constructor
      · intro hM v hv
        have hvstd : gEquiv.symm v ∈ Wstd := by
          change gEquiv (gEquiv.symm v) ∈ W; simpa using hv
        have hres : (g⁻¹ * M * g).val.mulVec (gEquiv.symm v) ∈ Wstd := by
          rw [hWstd_iff]
          intro i hwi
          change ∑ j : n, (g⁻¹ * M * g).val i j * (gEquiv.symm v) j = 0
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hwj : w j = 0
          · rw [(hWstd_iff _).mp hvstd j hwj, mul_zero]
          · have hlt : w i < w j := by
              rw [hwi]
              cases h : eIdx j with
              | inl _ => simp [w, h]
              | inr _ => simp [w, h] at hwj
            rw [hM i j hlt, zero_mul]
        have hact : gEquiv ((g⁻¹ * M * g).val.mulVec (gEquiv.symm v)) = M.val.mulVec v := by
          change (GL.toLinearEquivHom K n g * GL.toLinearEquivHom K n (g⁻¹ * M * g) *
            (GL.toLinearEquivHom K n g)⁻¹) v = GL.toLinearEquivHom K n M v
          rw [← map_inv, ← map_mul, ← map_mul]
          simp [mul_assoc]
        exact hact ▸ hres
      · intro hM i j hij
        have hwi : w i = 0 := by
          cases hi : eIdx i <;> cases hj : eIdx j <;> simp [w, hi, hj] at hij ⊢
        have hwj : w j = 1 := by
          cases hi : eIdx i <;> cases hj : eIdx j <;> simp [w, hi, hj] at hij ⊢
        have hej : Pi.single j (1 : K) ∈ Wstd := by
          rw [hWstd_iff]
          intro a hwa
          have haj : a ≠ j := fun h => by subst h; omega
          exact Pi.single_eq_of_ne haj 1
        have hact : (g⁻¹ * M * g).val.mulVec (Pi.single j (1 : K)) ∈ Wstd := by
          change gEquiv (GL.toLinearEquivHom K n (g⁻¹ * M * g) (Pi.single j (1 : K))) ∈ W
          have h1 : gEquiv (GL.toLinearEquivHom K n (g⁻¹ * M * g) (Pi.single j (1 : K))) =
              M.val.mulVec (gEquiv (Pi.single j (1 : K))) := by
            change (GL.toLinearEquivHom K n g * GL.toLinearEquivHom K n (g⁻¹ * M * g)) _ =
              (GL.toLinearEquivHom K n M * GL.toLinearEquivHom K n g) _
            rw [← map_mul, ← map_mul]; simp [mul_assoc]
          rw [h1]
          exact hM _ hej
        have h0 := (hWstd_iff _).mp hact i hwi
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h0
    -- Since `W` is `H`-invariant, `HG ≤ P_{GL_n}(c)`
    have hHG_le : HG ≤ dynamicParabolic K (GLHopf K n) c := by
      rintro _ ⟨M, hM, rfl⟩
      exact (hP_eq_stab M).mpr (fun v hv => hW_inv ⟨M, hM⟩ v hv)
    -- By `GL_n`-complete reducibility, there is a cocharacter `c'` with `P(c') = P(c)` and `HG ≤ L(c')`
    obtain ⟨L, ⟨c', hc'_P, rfl⟩, hHG_L⟩ := hGcr c hHG_le
    -- Diagonalise `c' = g' · cocharOfWeights w'`
    obtain ⟨g', w', hc'_eq⟩ := GL.exists_conj_cocharOfWeights K c'
    let g'Equiv : (n → K) ≃ₗ[K] (n → K) := GL.toLinearEquivHom K n g'
    let W'std : Submodule K (n → K) := W.comap g'Equiv.toLinearMap
    -- Verify `P_{GL_n}(w')` stabilises `W'std`
    have hP'_stab : ∀ M : Matrix.GeneralLinearGroup n K,
        (∀ i j : n, w' i < w' j → M.val i j = 0) → ∀ v ∈ W'std, M.val.mulVec v ∈ W'std := by
      intro M hM v hv
      have hconj_in : GL.ofMatrix K (g' * M * g'⁻¹) ∈ dynamicParabolic K (GLHopf K n) c := by
        rw [hc'_P, hc'_eq, mem_dynamicParabolic_conj_iff, ← map_inv, ← map_mul, ← map_mul]
        have : g'⁻¹ * (g' * M * g'⁻¹) * g' = M := by group
        rw [this, GL.mem_dynamicParabolic_cocharOfWeights_iff]
        exact hM
      have hstab := (hP_eq_stab (g' * M * g'⁻¹)).mp hconj_in (g'Equiv v) hv
      change g'Equiv (M.val.mulVec v) ∈ W
      have heq : (g' * M * g'⁻¹).val.mulVec (g'Equiv v) = g'Equiv (M.val.mulVec v) := by
        change (GL.toLinearEquivHom K n (g' * M * g'⁻¹) * GL.toLinearEquivHom K n g') v =
          (GL.toLinearEquivHom K n g' * GL.toLinearEquivHom K n M) v
        rw [← map_mul, ← map_mul]; simp [mul_assoc]
      rwa [← heq]
    -- Apply our elementary-transvection lemma to obtain an `L_{GL_n}(w')`-invariant complement of `W'std`
    obtain ⟨Ustd, hUstd_compl, hUstd_inv⟩ :=
      exists_levi_invariant_compl_of_parabolic_le_stab K w' W'std hP'_stab
    -- Push `Ustd` forward along `g'Equiv` to get an `H`-invariant complement `U` of `W`
    let U : Submodule K (n → K) := Ustd.map g'Equiv.toLinearMap
    refine ⟨U, ?_, ?_⟩
    · intro ⟨h, hh⟩ v hv
      obtain ⟨x, hxU, rfl⟩ := Submodule.mem_map.mp hv
      have hmemL : GL.ofMatrix K h ∈ dynamicLevi K (GLHopf K n) c' :=
        hHG_L ⟨h, hh, rfl⟩
      rw [hc'_eq, mem_dynamicLevi_conj_iff, ← map_inv, ← map_mul, ← map_mul,
        GL.mem_dynamicLevi_cocharOfWeights_iff] at hmemL
      have hx' : (g'⁻¹ * h * g').val.mulVec x ∈ Ustd := hUstd_inv (g'⁻¹ * h * g') hmemL x hxU
      refine Submodule.mem_map.mpr ⟨(g'⁻¹ * h * g').val.mulVec x, hx', ?_⟩
      change (GL.toLinearEquivHom K n g' * GL.toLinearEquivHom K n (g'⁻¹ * h * g')) x =
        (GL.toLinearEquivHom K n h * GL.toLinearEquivHom K n g') x
      rw [← map_mul, ← map_mul]; simp [mul_assoc]
    · -- `g'Equiv` maps `W'std = W.comap g'Equiv` to `W` and `Ustd` to `U`, preserving `IsCompl`
      have hW_eq : W'std.map g'Equiv.toLinearMap = W := by
        ext v; constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hv; exact ⟨g'Equiv.symm v, by change g'Equiv (g'Equiv.symm v) ∈ W; simpa using hv,
            g'Equiv.apply_symm_apply v⟩
      rw [← hW_eq]
      exact (Submodule.orderIsoMapComap g'Equiv).isCompl_iff.mp hUstd_compl
  · -- (⇐) Linear complete reducibility implies `GL_n`-complete reducibility
    intro hcr c hle
    obtain ⟨g, w, rfl⟩ := GL.exists_conj_cocharOfWeights K c
    let H' : Subgroup (Matrix.GeneralLinearGroup n K) := conjSubgroup g⁻¹ H
    have hH'_cr : GL.IsLinearlyCompletelyReducible H' := by
      intro W hW
      let gEquiv : (n → K) ≃ₗ[K] (n → K) := GL.toLinearEquivHom K n g
      let Wg : Submodule K (n → K) := W.map gEquiv.toLinearMap
      have hWg_inv : ∀ h : H, ∀ v ∈ Wg, GL.toLinearEquivHom K n h.1 v ∈ Wg := by
        intro h v hv
        obtain ⟨x, hxW, rfl⟩ := Submodule.mem_map.mp hv
        have hg_h : g⁻¹ * h.1 * g ∈ H' := by
          rw [mem_conjSubgroup_iff, inv_inv]
          simp [mul_assoc]
        have hx' := hW ⟨g⁻¹ * h.1 * g, hg_h⟩ x hxW
        refine Submodule.mem_map.mpr ⟨GL.toLinearEquivHom K n (g⁻¹ * h.1 * g) x, hx', ?_⟩
        change (GL.toLinearEquivHom K n g * GL.toLinearEquivHom K n (g⁻¹ * h.1 * g)) x =
          (GL.toLinearEquivHom K n h.1 * GL.toLinearEquivHom K n g) x
        rw [← map_mul, ← map_mul]; simp [mul_assoc]
      obtain ⟨Ug, hUg_inv, hUg_compl⟩ := hcr Wg hWg_inv
      let U : Submodule K (n → K) := Ug.comap gEquiv.toLinearMap
      refine ⟨U, ?_, ?_⟩
      · intro ⟨h', hh'⟩ x hxU
        have hmem : g * h' * g⁻¹ ∈ H := by
          rw [mem_conjSubgroup_iff, inv_inv] at hh'; exact hh'
        have hx' := hUg_inv ⟨g * h' * g⁻¹, hmem⟩ (gEquiv x) hxU
        change gEquiv (GL.toLinearEquivHom K n h' x) ∈ Ug
        have heq : (GL.toLinearEquivHom K n (g * h' * g⁻¹)) (gEquiv x) =
            gEquiv (GL.toLinearEquivHom K n h' x) := by
          change (GL.toLinearEquivHom K n (g * h' * g⁻¹) * GL.toLinearEquivHom K n g) x =
            (GL.toLinearEquivHom K n g * GL.toLinearEquivHom K n h') x
          rw [← map_mul, ← map_mul]; simp [mul_assoc]
        rwa [← heq]
      · have hW_eq : Wg.map gEquiv.symm.toLinearMap = W := by
          ext x; constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
            have : y = x := by simpa using hxy
            exact this ▸ hy
          · intro hx; exact ⟨gEquiv x, ⟨x, hx, rfl⟩, gEquiv.symm_apply_apply x⟩
        have hU_eq : Ug.map gEquiv.symm.toLinearMap = U := by
          ext x; constructor
          · rintro ⟨y, hy, rfl⟩
            change gEquiv (gEquiv.symm y) ∈ Ug; simpa using hy
          · intro hx; exact ⟨gEquiv x, hx, gEquiv.symm_apply_apply x⟩
        rw [← hW_eq, ← hU_eq]
        exact (Submodule.orderIsoMapComap gEquiv.symm).isCompl_iff.mp hUg_compl
    have hH'_par : ∀ h' ∈ H', ∀ i j : n, w i < w j → h'.val i j = 0 := by
      intro h' hh'
      rw [mem_conjSubgroup_iff, inv_inv] at hh'
      have hmem : GL.ofMatrix K (g * h' * g⁻¹) ∈
          dynamicParabolic K (GLHopf K n)
            (Cocharacter.conj K ((baseSpecIsoUnit K).inv ≫ GL.ofMatrix K g)
              (GL.cocharOfWeights K w)) :=
        hle ⟨g * h' * g⁻¹, hh', rfl⟩
      rw [mem_dynamicParabolic_conj_iff, ← map_inv, ← map_mul, ← map_mul] at hmem
      have : g⁻¹ * (g * h' * g⁻¹) * g = h' := by group
      rw [this, GL.mem_dynamicParabolic_cocharOfWeights_iff] at hmem
      exact hmem
    -- Apply our flag-splitting lemma to obtain `u ∈ P_{GL_n}(w)` with `u⁻¹ H' u ≤ L_{GL_n}(w)`
    obtain ⟨u, hu_par, hu_levi⟩ :=
      exists_parabolic_conj_into_levi_of_linearly_cr K w H' hH'_cr hH'_par
    let c' := Cocharacter.conj K ((baseSpecIsoUnit K).inv ≫ GL.ofMatrix K (g * u))
      (GL.cocharOfWeights K w)
    refine ⟨dynamicLevi K (GLHopf K n) c', ⟨c', ?_, rfl⟩, ?_⟩
    · -- Show `P(g · w) = P((g * u) · w)` since `u ∈ P(w)`
      ext x
      rw [mem_dynamicParabolic_conj_iff, mem_dynamicParabolic_conj_iff]
      have huP : GL.ofMatrix K u ∈ dynamicParabolic K (GLHopf K n) (GL.cocharOfWeights K w) :=
        (GL.mem_dynamicParabolic_cocharOfWeights_iff K w u).mpr hu_par
      have heq : (GL.ofMatrix K (g * u))⁻¹ * x * GL.ofMatrix K (g * u) =
          (GL.ofMatrix K u)⁻¹ * ((GL.ofMatrix K g)⁻¹ * x * GL.ofMatrix K g) * GL.ofMatrix K u := by
        rw [map_mul, mul_inv_rev]; simp only [mul_assoc]
      rw [heq]
      constructor
      · intro h; exact mul_mem (mul_mem (inv_mem huP) h) huP
      · intro h
        have h' := mul_mem (mul_mem huP h) (inv_mem huP)
        simpa [mul_assoc] using h'
    · -- Show `HG ≤ L((g * u) · w)`
      rintro _ ⟨h, hh, rfl⟩
      change GL.ofMatrix K h ∈ dynamicLevi K (GLHopf K n) c'
      rw [mem_dynamicLevi_conj_iff, ← map_inv, ← map_mul, ← map_mul,
        GL.mem_dynamicLevi_cocharOfWeights_iff]
      have hh' : g⁻¹ * h * g ∈ H' := by
        rw [mem_conjSubgroup_iff, inv_inv]; simpa [mul_assoc] using hh
      have heq : (g * u)⁻¹ * h * (g * u) = u⁻¹ * (g⁻¹ * h * g) * u := by group
      rw [heq]
      exact hu_levi (g⁻¹ * h * g) hh'

end GLCompleteReducibility

/-- `X ≤ G(k)` is `G`-completely reducible. This is `IsGCompletelyReducible` for `X` as a group of algebra maps
`A → k` and not of morphisms `Spec k ⟶ Spec A`. -/
def IsGCR {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    (X : Subgroup (GPoints k A)) : Prop :=
  IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)

end GroupScheme

end AlgebraicGeometry
