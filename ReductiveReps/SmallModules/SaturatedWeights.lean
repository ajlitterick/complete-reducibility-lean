/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.SimpleFactors.Components
import ReductiveReps.HighestWeight.Restricted
import ReductiveReps.Weights.Orbits

/-!
# Saturated sets of weights

Let `P` be a finite root datum with character lattice `X`. A subset `S` of `X` is *saturated* if it contains `μ - n α` for every `μ ∈ S`, every root `α` and every
integer `0 ≤ n ≤ ⟨μ, α^∨⟩`. Let `V` be a rational module for a connected reductive group in characteristic `p`.

* `RootPairing.IsSaturatedSet`: the definition.
* `exists_dominant_short`: a reduced root system with a base has a dominant root `θ` with `|⟨θ, β^∨⟩| ≤ 1` for all roots `β ≠ ±θ`. If the root system is irreducible, then
  this is the highest short root (the highest root if all roots have the same length).
* `coroot_le_of_dominant`: then `⟨lam, β^∨⟩ ≤ ⟨lam, θ^∨⟩` for all dominant weights `lam` and all roots `β`.
* `isSaturatedSet_of_coroot_lt`: if `⟨ν, β^∨⟩ < p` for all weights `ν` of `V` and all roots `β`, then the set of weights of `V` is saturated: the binomial coefficients
  `C(m, j)` for `0 ≤ j ≤ m < p` are not zero in `k`. There is no condition on `p` or on the type, and `V` need not be simple.
* `IsHighest.isSaturatedSet_of_lt`: this holds if `V` has highest weight `lam` and `⟨lam, θ^∨⟩ < p`.
* `two_mul_add_one_le_card`: a finite saturated set for an irreducible root system of rank at least two which contains `lam` has at least `2 x + 1` elements, for
  `x = ⟨lam, θ^∨⟩ ≥ 0` and any root `θ`. The `θ`-string through `lam` and its image under a reflection which does not fix the line of `θ` have at most one weight in
  common.
* `IsHighest.two_mul_add_one_le_finrank`: if `V` has highest weight `lam` and `x = ⟨lam, θ^∨⟩ < p` for the highest short root `θ`, then `dim V ≥ 2 x + 1`.

The last bound is close to J. C. Jantzen, *Low dimensional representations of reductive groups are semisimple*, in: Algebraic Groups and Lie Groups, Austral. Math. Soc. Lect.
Ser. 9, Cambridge University Press 1997, 255-266, Lemma 1.2.
-/

namespace RootPairing

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootPairing ι ℤ X Y)

/-- A set `S` of weights is saturated if `μ - n α ∈ S` whenever `μ ∈ S`, `α` is a root and `0 ≤ n ≤ ⟨μ, α^∨⟩`. -/
def IsSaturatedSet (S : Set X) : Prop := ∀ μ ∈ S, ∀ i : ι, ∀ n : ℕ, (n : ℤ) ≤ P.coroot' i μ → μ - n • P.root i ∈ S

variable {P}

variable (P) in
/-- The root `s_b(t)`. -/
theorem exists_refl (b t : ι) : ∃ g : ι, P.root g = P.root t - P.pairing t b • P.root b ∧
    ∀ μ, P.coroot' g μ = P.coroot' t μ - P.pairing b t * P.coroot' b μ := by
  refine ⟨P.reflectionPerm b t, by rw [root_reflectionPerm, reflection_apply_root], fun μ => ?_⟩
  rw [coroot'_reflectionPerm, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, reflection_apply, map_sub, map_smul, root_coroot'_eq_pairing, smul_eq_mul, mul_comm]

end RootPairing

universe u

open CategoryTheory AlgebraicGeometry RootPairing ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme
section Abstract

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y} [Finite ι]

/-! ### The highest short root -/

omit [Finite ι] in
theorem coroot'_nonneg_of_mem_closure (b : P.Base) {lam : X} (hlam : ∀ i ∈ b.support, 0 ≤ P.coroot' i lam) {y : Y}
    (hy : y ∈ AddSubmonoid.closure (P.coroot '' b.support)) : 0 ≤ P.toLinearMap lam y := by
  refine AddSubmonoid.closure_induction (motive := fun y _ => 0 ≤ P.toLinearMap lam y) ?_ (by simp) (fun u v _ _ hu hv => by rw [map_add]; exact add_nonneg hu hv) hy
  rintro _ ⟨i, hi, rfl⟩
  exact hlam i hi

/-- Let `θ` be a dominant root of an irreducible root system such that `|⟨θ, β^∨⟩| ≤ 1` for all roots `β ≠ ±θ`. (This is the highest short root, or
the highest root if all roots have the same length.) Then `⟨lam, β^∨⟩ ≤ ⟨lam, θ^∨⟩` for every dominant weight `lam` and every root `β`. -/
theorem coroot_le_of_dominant (hirr : ∀ i j, rootComp P i = rootComp P j) (b : P.Base) {t : ι} (ht : ∀ i ∈ b.support, 0 ≤ P.pairing t i)
    (hshort : ∀ i, i ≠ t → P.root i ≠ - P.root t → |P.pairing t i| ≤ 1) {lam : X} (hlam : ∀ i ∈ b.support, 0 ≤ P.coroot' i lam) (i : ι) :
    P.coroot' i lam ≤ P.coroot' t lam := by
  classical
  have := Fintype.ofFinite ι
  -- choose `β` with `⟨lam, β^∨⟩` maximal and then `β^∨` of maximal height
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun i => toLex (P.coroot' i lam, b.flip.height i)) ⟨t, Finset.mem_univ t⟩
  have hc1 : ∀ i, P.coroot' i lam ≤ P.coroot' c lam := fun i => by
    rcases Prod.Lex.le_iff.1 (hc i (Finset.mem_univ i)) with h | h
    · exact h.le
    · exact h.1.le
  refine (hc1 i).trans ?_
  have hdom : ∀ j ∈ b.support, 0 ≤ P.pairing j c := fun j hj => by
    by_contra h0
    obtain ⟨g, hg, hg'⟩ : ∃ g : ι, P.coroot g = P.coroot c + (- P.pairing j c) • P.coroot j ∧ ∀ μ, P.coroot' g μ = P.coroot' c μ - P.pairing j c * P.coroot' j μ :=
      ⟨P.reflectionPerm j c, by rw [coroot_reflectionPerm, coreflection_apply_coroot, neg_smul, sub_eq_add_neg], fun μ => by
        rw [coroot'_reflectionPerm, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, reflection_apply, map_sub, map_smul, root_coroot'_eq_pairing, smul_eq_mul,
          mul_comm]⟩
    have h1 : b.flip.height g = b.flip.height c + (- P.pairing j c) • b.flip.height j := b.flip.height_add_zsmul (i := c) (j := j) (k := g) hg
    rw [b.flip.height_one_of_mem_support (i := j) hj, smul_eq_mul, mul_one] at h1
    have h2 := hlam j hj
    have h3 := hg' lam
    rcases Prod.Lex.le_iff.1 (hc g (Finset.mem_univ g)) with h | h
    · change P.coroot' g lam < P.coroot' c lam at h
      have := mul_nonneg (show 0 ≤ - P.pairing j c by omega) h2
      rw [neg_mul] at this
      omega
    · dsimp at h; omega
  -- `θ` is a positive combination of all simple roots, so it is not orthogonal to `β`
  have hpos : b.IsPos t := by
    let := P.indexNeg
    refine (RootPairing.Base.IsPos.or_neg b t).resolve_right fun h => ?_
    obtain ⟨j, hj, hj'⟩ := h.exists_mem_support_pos_pairingIn
    have h1 : P.pairingIn ℤ t j = P.pairing t j := by simpa using P.algebraMap_pairingIn ℤ t j
    have h2 := ht j hj
    simp only [pairingIn_reflectionPerm_self_right, indexNeg_neg, Left.neg_pos_iff] at hj'
    have h3 := (P.pairingIn_lt_zero_iff ℤ).1 hj'
    omega
  have hcoef : ∀ j : b.support, 0 < rootCoeff b t j := fun j =>
    rootCoeff_pos_of_dominant b (C := compOfRoot b t) rfl hpos (fun j => ht j j.2)
      ⟨j, by rw [← compOfRoot_of_mem_support]; exact (rootComp_eq_iff_compOfRoot_eq b).1 (hirr _ _)⟩
  have hsum : ∀ i, P.pairing i c = ∑ j : b.support, rootCoeff b i j * P.pairing j c := fun i => by
    rw [← root_coroot'_eq_pairing, root_eq_sum_rootCoeff b i, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, root_coroot'_eq_pairing, smul_eq_mul]
  have htc : 0 < P.pairing t c := by
    rw [hsum]
    refine Finset.sum_pos' (fun j _ => mul_nonneg (hcoef j).le (hdom j j.2)) ?_
    by_contra! h
    have h0 : ∀ j : b.support, P.pairing j c = 0 := fun j => by
      have h1 := h j (Finset.mem_univ j)
      have h2 := hdom j j.2
      nlinarith [hcoef j]
    have := hsum c
    simp [h0] at this
  by_cases h1 : c = t
  · rw [h1]
  have h2 : P.root c ≠ - P.root t := fun h => by
    have h3 : P.pairing c c = - P.pairing t c := by rw [← root_coroot'_eq_pairing, h, map_neg, root_coroot'_eq_pairing]
    rw [pairing_same] at h3; omega
  have h3 : P.pairing t c = 1 := by have := (abs_le.1 (hshort c h1 h2)).2; omega
  obtain ⟨g, -, hg⟩ := P.exists_refl t c
  rw [h3] at hg
  have h4 : P.coroot' g (P.root t) = -1 := by rw [hg, root_coroot'_eq_pairing, root_coroot'_eq_pairing, pairing_same, h3]; norm_num
  rcases b.coroot_mem_or_neg_mem g with h | h
  · have : 0 ≤ P.coroot' g (P.root t) := coroot'_nonneg_of_mem_closure b (lam := P.root t) (fun i hi => by rw [root_coroot'_eq_pairing]; exact ht i hi) h
    omega
  · have h5 := coroot'_nonneg_of_mem_closure b hlam h
    rw [map_neg] at h5
    have h6 : P.coroot' g lam ≤ 0 := by change P.toLinearMap lam (P.coroot g) ≤ 0; omega
    rw [hg] at h6; omega

/-- A reduced root system with a base contains a dominant root `θ` with `|⟨θ, β^∨⟩| ≤ 1` for all roots `β ≠ ±θ`: the highest root among those of minimal length. -/
theorem exists_dominant_short [P.IsReduced] [Nonempty ι] (b : P.Base) :
    ∃ t, (∀ i ∈ b.support, 0 ≤ P.pairing t i) ∧ ∀ i, i ≠ t → P.root i ≠ - P.root t → |P.pairing t i| ≤ 1 := by
  classical
  have := Fintype.ofFinite ι
  let len : ι → ℤ := fun i => P.RootForm (P.root i) (P.root i)
  obtain ⟨t, -, ht⟩ := Finset.exists_max_image Finset.univ (fun i => toLex (- len i, b.height i)) Finset.univ_nonempty
  have ht1 : ∀ i, len t ≤ len i := fun i => by
    rcases Prod.Lex.le_iff.1 (ht i (Finset.mem_univ i)) with h | h
    · exact (neg_lt_neg_iff.1 h).le
    · exact (neg_injective h.1).ge
  refine ⟨t, fun j hj => ?_, fun i hi hi' => ?_⟩
  · by_contra h0
    have h1 : b.height (P.reflectionPerm j t) = b.height t + (- P.pairing t j) • b.height j :=
      b.height_add_zsmul (by rw [root_reflectionPerm, reflection_apply_root, neg_smul, sub_eq_add_neg])
    have h2 : len (P.reflectionPerm j t) = len t := by
      simp only [len, root_reflectionPerm]; exact P.rootForm_reflection_reflection_apply _ _ _
    rw [b.height_one_of_mem_support hj, smul_eq_mul, mul_one] at h1
    rcases Prod.Lex.le_iff.1 (ht (P.reflectionPerm j t) (Finset.mem_univ _)) with h | h
    · dsimp at h; omega
    · dsimp at h; omega
  · have h1 : P.pairing t i * len i = P.pairing i t * len t := (P.posRootForm ℤ).toInvariantForm.pairing_mul_eq_pairing_mul_swap i t
    have hp : 0 < len t := by
      obtain ⟨s, hs, hseq⟩ := (P.posRootForm ℤ).exists_pos_eq t
      have : len t = s := by simpa [len, RootPairing.posRootForm] using hseq.symm
      omega
    have h2 := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' (i := t) (j := i) (fun h => hi (P.root.injective h).symm) (fun h => hi' (by rw [h, neg_neg]))
    have e1 : P.pairingIn ℤ t i = P.pairing t i := by simpa using P.algebraMap_pairingIn ℤ t i
    have e2 : P.pairingIn ℤ i t = P.pairing i t := by simpa using P.algebraMap_pairingIn ℤ i t
    rw [e1, e2] at h2
    have h3 := ht1 i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h2
    rcases h2 with h | h | h | h | h | h | h | h | h | h | h <;> rw [h.1, h.2] at h1 <;> rw [h.1] <;> first | (exfalso; linarith) | norm_num

/-! ### The linear bound -/

omit [Finite ι] in
/-- In an irreducible root system of rank at least two, for each root `θ` there is a root which is not orthogonal to `θ` and not proportional to `θ`. -/
theorem exists_nonorthogonal_linearIndependent (hirr : ∀ i j, rootComp P i = rootComp P j) (b : P.Base) (h2 : 2 ≤ b.support.card) (t : ι) :
    ∃ i, P.pairing t i ≠ 0 ∧ ∀ u v : ℤ, u • P.root t + v • P.root i = 0 → u = 0 ∧ v = 0 := by
  -- the roots which are proportional to `θ`
  let good : ι → Prop := fun i => ∃ n m : ℤ, n ≠ 0 ∧ n • P.root i = m • P.root t
  have key : ∀ i, ¬ good i → ∀ u v : ℤ, u • P.root t + v • P.root i = 0 → u = 0 ∧ v = 0 := fun i hi u v h => by
    have hv : v = 0 := by
      by_contra hv
      exact hi ⟨v, -u, hv, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h⟩
    refine ⟨?_, hv⟩
    rw [hv, zero_smul, add_zero] at h
    have h1 := congrArg (P.coroot' t) h
    rw [map_smul, root_coroot'_eq_pairing, pairing_same, map_zero, smul_eq_mul] at h1
    omega
  by_contra! h0
  -- a root which is not orthogonal to a root proportional to `θ` is itself proportional to `θ`
  have h1 : ∀ i j, P.pairing i j ≠ 0 → good i → good j := by
    rintro i j hij ⟨n, m, hn, hi⟩
    by_contra hj
    obtain ⟨u, v, h3, h4⟩ := h0 j (fun h => by
      have h2 := congrArg (P.coroot' j) hi
      rw [map_smul, map_smul, root_coroot'_eq_pairing, root_coroot'_eq_pairing, h, smul_zero, smul_eq_mul] at h2
      exact mul_ne_zero hn hij h2)
    exact h4 (key j hj u v h3).1 (key j hj u v h3).2
  have h3 : ∀ i j, Relation.EqvGen (RootNonorth P) i j → (good i ↔ good j) := fun i j h => by
    induction h with
    | rel a c hac => exact ⟨h1 a c hac, h1 c a fun h => hac (P.pairing_eq_zero_iff'.1 h)⟩
    | refl => rfl
    | symm a c _ ih => exact ih.symm
    | trans a c d _ _ ih1 ih2 => exact ih1.trans ih2
  have hall : ∀ i, good i := fun i => (h3 t i (rootComp_eq_iff.1 (hirr t i))).1 ⟨1, 1, one_ne_zero, rfl⟩
  -- two simple roots are linearly independent
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 h2
  obtain ⟨n, m, hn, h3⟩ := hall i
  obtain ⟨n', m', hn', h4⟩ := hall j
  have hli : ∀ u v : ℤ, u • P.root i + v • P.root j = 0 → u = 0 ∧ v = 0 := fun u v h => by
    have h5 := linearIndepOn_iff.1 b.linearIndepOn_root (Finsupp.single i u + Finsupp.single j v)
      (add_mem (Finsupp.single_mem_supported _ _ hi) (Finsupp.single_mem_supported _ _ hj)) (by simpa using h)
    exact ⟨by simpa [hij.symm] using DFunLike.congr_fun h5 i, by simpa [hij] using DFunLike.congr_fun h5 j⟩
  have hm : ∀ {i : ι} {n m : ℤ}, n ≠ 0 → n • P.root i = m • P.root t → m ≠ 0 := fun {i n m} hn h hm => by
    have h6 := congrArg (P.coroot' i) h
    rw [hm, zero_smul, map_zero, map_smul, root_coroot'_eq_pairing, pairing_same, smul_eq_mul] at h6
    omega
  have h5 := (hli (m' * n) (-(m * n')) (by rw [mul_smul, h3, neg_smul, mul_smul, h4, smul_smul, smul_smul, mul_comm m m', add_neg_cancel])).1
  exact mul_ne_zero (hm hn' h4) hn h5

omit [Finite ι] in
/-- A saturated set is stable under the reflections. -/
theorem _root_.RootPairing.IsSaturatedSet.reflection_mem {S : Set X} (hS : P.IsSaturatedSet S) {μ : X} (hμ : μ ∈ S) (i : ι) : P.reflection i μ ∈ S := by
  rw [reflection_apply]
  rcases le_total 0 (P.coroot' i μ) with h | h
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
    have h1 := hS μ hμ i n hn.ge
    rwa [← natCast_zsmul, ← hn] at h1
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
    have h2 : P.coroot' (P.reflectionPerm i i) μ = - P.coroot' i μ := by
      change P.toLinearMap μ (P.coroot (P.reflectionPerm i i)) = _
      rw [coroot_reflectionPerm_self, map_neg]; rfl
    have h1 := hS μ hμ (P.reflectionPerm i i) n (by rw [h2]; exact hn.ge)
    rwa [root_reflectionPerm, reflection_apply_self, smul_neg, ← natCast_zsmul, ← hn, neg_smul, neg_neg] at h1

omit [Finite ι] in
/-- **The linear bound.** Let the root system be irreducible of rank at least two and let `S` be a finite saturated set of weights. If `lam ∈ S` and
`⟨lam, θ^∨⟩ = x ≥ 0` for some root `θ`, then `|S| ≥ 2 x + 1`. -/
theorem two_mul_add_one_le_card (hirr : ∀ i j, rootComp P i = rootComp P j) (b : P.Base) (h2 : 2 ≤ b.support.card) {S : Finset X}
    (hS : P.IsSaturatedSet (S : Set X)) {lam : X} (hl : lam ∈ S) {t : ι} {x : ℕ} (hx : P.coroot' t lam = x) : 2 * x + 1 ≤ S.card := by
  classical
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  obtain ⟨i, hti, hind⟩ := exists_nonorthogonal_linearIndependent hirr b h2 t
  -- the string and its image
  let L : Finset X := (Finset.range (x + 1)).image fun n => lam - n • P.root t
  have hLS : L ⊆ S := Finset.image_subset_iff.2 fun n hn => hS _ hl t n (by rw [hx]; have := Finset.mem_range.1 hn; omega)
  have hL : L.card = x + 1 := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro m n h
    have h3 : m • P.root t = n • P.root t := sub_right_injective h
    have := (hind ((m : ℤ) - n) 0 (by rw [zero_smul, add_zero, sub_smul, natCast_zsmul, natCast_zsmul, h3, sub_self])).1
    omega
  let M : Finset X := L.image (P.reflection i)
  have hM : M.card = x + 1 := by rw [Finset.card_image_of_injective _ (P.reflection i).injective, hL]
  have hMS : M ⊆ S := Finset.image_subset_iff.2 fun μ hμ => hS.reflection_mem (hLS hμ) i
  have hLM : (L ∩ M).card ≤ 1 := Finset.card_le_one.2 fun y hy z hz => by
    obtain ⟨hy1, hy2⟩ := Finset.mem_inter.1 hy
    obtain ⟨hz1, hz2⟩ := Finset.mem_inter.1 hz
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hy1
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hz1
    obtain ⟨_, hy3, hy4⟩ := Finset.mem_image.1 hy2
    obtain ⟨_, hz3, hz4⟩ := Finset.mem_image.1 hz2
    obtain ⟨m', -, rfl⟩ := Finset.mem_image.1 hy3
    obtain ⟨n', -, rfl⟩ := Finset.mem_image.1 hz3
    have h3 := congrArg₂ (· - ·) hy4 hz4
    simp only [map_sub, map_nsmul, reflection_apply_root] at h3
    obtain ⟨h4, h5⟩ := hind ((m : ℤ) - n - (m' - n')) (((m' : ℤ) - n') * P.pairing t i) (by
      rw [← sub_eq_zero] at h3
      rw [← h3]; simp only [← natCast_zsmul]; module)
    have h6 := (mul_eq_zero.1 h5).resolve_right hti
    rw [show m = n by omega]
  have h3 := Finset.card_le_card (Finset.union_subset hLS hMS)
  have h4 := Finset.card_union_add_card_inter L M
  omega

end Abstract

/-! ### Weights of modules -/

section Group

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

/-- **Modules with small weights have saturated weights.** Let `V` be a rational module such that `⟨ν, β^∨⟩ < p` for all weights `ν` and all roots `β`.
Then the set of weights of `V` is saturated. -/
theorem isSaturatedSet_of_coroot_lt (p : ℕ) [Fact p.Prime] [CharP k p] (hρ : IsRational ρ)
    (hlt : ∀ ν, wt I ρ ν ≠ ⊥ → ∀ β ∈ rootSet I hT.isTorus, (weylRootDatum I hred hT).coroot β ν < p) :
    (reductiveRootDatum I hred hT).IsSaturatedSet {μ | wt I ρ μ ≠ ⊥} := by
  classical
  rintro μ hμ ⟨α, hα⟩ n hn
  change (n : ℤ) ≤ (weylRootDatum I hred hT).coroot α μ at hn
  change wt I ρ (μ - n • α) ≠ ⊥
  have hc : ∀ i : ℕ, (weylRootDatum I hred hT).coroot α (μ + i • α) = (weylRootDatum I hred hT).coroot α μ + 2 * i := fun i => by
    rw [map_add, map_nsmul, (weylRootDatum I hred hT).coroot_self hα, nsmul_eq_mul]; ring
  -- the top of the string
  let P : ℕ → Prop := fun i => wt I ρ (μ + i • α) ≠ ⊥
  have hP0 : P 0 := by change wt I ρ (μ + 0 • α) ≠ ⊥; rwa [zero_nsmul, add_zero]
  have hPb : ∀ i, P i → i ≤ p := fun i hi => by have := hlt _ hi α hα; rw [hc] at this; omega
  set i := Nat.findGreatest P p with hi
  have h1 : P i := Nat.findGreatest_spec (P := P) (Nat.zero_le p) hP0
  have h2 : ∀ l : ℕ, 1 ≤ l → wt I ρ (μ + i • α + l • α) = ⊥ := fun l hl => by
    by_contra h
    rw [add_assoc, ← add_nsmul] at h
    have := Nat.le_findGreatest (P := P) (hPb _ h) h
    omega
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (weylRootDatum I hred hT).coroot α (μ + i • α) by rw [hc]; omega)
  have h3 : m < p := by have := hlt _ h1 α hα; rw [hm] at this; exact_mod_cast this
  have h4 : i + n ≤ m := by rw [hc] at hm; omega
  have h5 : (m.choose (i + n) : k) ≠ 0 := fun h => by
    have hd := (CharP.cast_eq_zero_iff k p _).1 h
    have := (Fact.out : p.Prime).dvd_factorial.1 (hd.trans (Dvd.intro_left _ (by
      rw [← Nat.choose_mul_factorial_mul_factorial h4]; ring : ((i + n).factorial * (m - (i + n)).factorial) * m.choose (i + n) = m.factorial)))
    omega
  have h6 := wt_sub_smul_ne_bot hred hT hρ hα h1 h2 hm h5
  rwa [show μ + i • α - (i + n) • α = μ - n • α by rw [add_nsmul]; abel] at h6

variable {b : (reductiveRootDatum I hred hT).Base}

/-- Let `lam` be the highest weight of a representation and let `θ` be the highest short root (the highest root if all roots have the same length). Then
`⟨ν, β^∨⟩ ≤ ⟨lam, θ^∨⟩` for all weights `ν` and all roots `β`. -/
theorem IsHighest.coroot_le {lam : CharLattice k I} (h : IsHighest b ρ lam)
    (hirr : ∀ i j, rootComp (reductiveRootDatum I hred hT) i = rootComp (reductiveRootDatum I hred hT) j)
    {t : rootSet I hT.isTorus} (ht : ∀ i ∈ b.support, 0 ≤ (reductiveRootDatum I hred hT).pairing t i)
    (hshort : ∀ i, i ≠ t → (reductiveRootDatum I hred hT).root i ≠ - (reductiveRootDatum I hred hT).root t → |(reductiveRootDatum I hred hT).pairing t i| ≤ 1)
    {ν : CharLattice k I} (hν : wt I ρ ν ≠ ⊥) {β : CharLattice k I} (hβ : β ∈ rootSet I hT.isTorus) :
    (weylRootDatum I hred hT).coroot β ν ≤ (weylRootDatum I hred hT).coroot t.1 lam := by
  have := finite_rootSet_subtype I hT
  have := finite_weylGroup I hT.isTorus
  have := moduleFinite_charLattice I hT.isTorus
  have := free_charLattice I hT.isTorus
  obtain ⟨w, hw⟩ := exists_dominant_smul b ν
  have h1 := coroot_le_of_dominant (P := reductiveRootDatum I hred hT) hirr b ht hshort (lam := w • ν) (fun i hi => hw i hi)
    ⟨w • β, (weylRootDatum I hred hT).smul_mem w hβ⟩
  change (weylRootDatum I hred hT).coroot (w • β) (w • ν) ≤ (weylRootDatum I hred hT).coroot t.1 (w • ν) at h1
  rw [(weylRootDatum I hred hT).coroot_smul_eq w hβ, inv_smul_smul] at h1
  refine h1.trans ?_
  have h2 : ∀ μ ∈ posCone b, 0 ≤ (weylRootDatum I hred hT).coroot t.1 μ := fun μ hμ => by
    induction hμ using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      have h3 : 0 ≤ (reductiveRootDatum I hred hT).pairingIn ℤ t i := by
        have := (reductiveRootDatum I hred hT).algebraMap_pairingIn ℤ t i
        simp only [algebraMap_int_eq, eq_intCast, Int.cast_id] at this
        rw [this]; exact ht i hi
      have h4 := not_lt.1 fun h => absurd ((reductiveRootDatum I hred hT).pairingIn_lt_zero_iff (i := i) (j := t) ℤ |>.1 h) (not_lt.2 h3)
      have h5 := (reductiveRootDatum I hred hT).algebraMap_pairingIn ℤ i t
      simp only [algebraMap_int_eq, eq_intCast, Int.cast_id] at h5
      rw [h5] at h4; exact h4
    | zero => rw [map_zero]
    | add u v _ _ hu hv => rw [map_add]; exact add_nonneg hu hv
  have h3 := h2 _ (h.sub_mem _ (wt_smul_ne_bot w hν))
  rw [map_sub] at h3
  omega

/-- **Saturation for small highest weights.** Let `V` be a rational module with highest weight `lam`, for a connected reductive group with irreducible root system.
If `⟨lam, θ^∨⟩ < p` for the highest short root `θ`, then the set of weights of `V` is saturated. -/
theorem IsHighest.isSaturatedSet_of_lt (p : ℕ) [Fact p.Prime] [CharP k p] (hρ : IsRational ρ) {lam : CharLattice k I} (h : IsHighest b ρ lam)
    (hirr : ∀ i j, rootComp (reductiveRootDatum I hred hT) i = rootComp (reductiveRootDatum I hred hT) j)
    {t : rootSet I hT.isTorus} (ht : ∀ i ∈ b.support, 0 ≤ (reductiveRootDatum I hred hT).pairing t i)
    (hshort : ∀ i, i ≠ t → (reductiveRootDatum I hred hT).root i ≠ - (reductiveRootDatum I hred hT).root t → |(reductiveRootDatum I hred hT).pairing t i| ≤ 1)
    (hlt : (weylRootDatum I hred hT).coroot t.1 lam < p) : (reductiveRootDatum I hred hT).IsSaturatedSet {μ | wt I ρ μ ≠ ⊥} :=
  isSaturatedSet_of_coroot_lt p hρ fun _ hν _ hβ => (h.coroot_le hirr ht hshort hν hβ).trans_lt hlt

/-- **The linear bound for the dimension.** Let `G` be connected reductive with irreducible root system of rank at least two, and let `θ` be the highest short root.
If `V` has highest weight `lam` and `x = ⟨lam, θ^∨⟩ < p`, then `dim V ≥ 2 x + 1`. -/
theorem IsHighest.two_mul_add_one_le_finrank (p : ℕ) [Fact p.Prime] [CharP k p] (hρ : IsRational ρ) {lam : CharLattice k I} (h : IsHighest b ρ lam)
    (hirr : ∀ i j, rootComp (reductiveRootDatum I hred hT) i = rootComp (reductiveRootDatum I hred hT) j) (h2 : 2 ≤ b.support.card)
    {t : rootSet I hT.isTorus} (ht : ∀ i ∈ b.support, 0 ≤ (reductiveRootDatum I hred hT).pairing t i)
    (hshort : ∀ i, i ≠ t → (reductiveRootDatum I hred hT).root i ≠ - (reductiveRootDatum I hred hT).root t → |(reductiveRootDatum I hred hT).pairing t i| ≤ 1)
    {x : ℕ} (hx : (weylRootDatum I hred hT).coroot t.1 lam = x) (hxp : x < p) : 2 * x + 1 ≤ Module.finrank k V := by
  have := finite_rootSet_subtype I hT
  have hfin : {μ | wt I ρ μ ≠ ⊥}.Finite := finite_weights hT ρ
  have hS := h.isSaturatedSet_of_lt p hρ hirr ht hshort (by rw [hx]; exact_mod_cast hxp)
  exact (two_mul_add_one_le_card hirr b h2 (S := hfin.toFinset) (by rwa [hfin.coe_toFinset]) (hfin.mem_toFinset.2 h.ne_bot) hx).trans
    (card_le_finrank hT _ fun μ hμ => hfin.mem_toFinset.1 hμ)

end Group
end GroupScheme
end AlgebraicGeometry
