/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.DominantBase

/-!
# Root systems with the same root lines

Let `Φ` and `Φ'` be finite reduced crystallographic root systems in the same rational vector space `V`, such that each root of `Φ` is a rational multiple of a root of
`Φ'` and conversely. This is the relation between the root systems of two isogenous reductive groups.

* `VectorModel P V`: an embedding of the lattice `X` of a root datum `P` into a rational vector space `V`, with extensions of the coroots to linear forms on `V`.
* `VectorModel.coroot_eq`: if `α = q α'` with `α ∈ Φ` and `α' ∈ Φ'` then the coroots of `α` and `α'` satisfy `α'^∨ = q α^∨` on the span of the roots. So the
  Weyl groups are equal.
* `VectorModel.mem_support_of_smul`: if a linear form is positive on bases `b` of `Φ` and `b'` of `Φ'`, then the multiples in `Φ'` of the simple roots of `b` are the
  simple roots of `b'`.
* `VectorModel.exists_base_cartanMatrix_eq`: if `Φ` is simply laced then `Φ'` has the same Cartan matrix.
-/

open RootPairing

namespace AlgebraicGeometry
namespace GroupScheme

variable {ι ι' X Y X' Y' V : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup V] [Module ℚ V]

/-- An embedding of the lattice `X` of a root datum into a rational vector space, with extensions of the coroots to linear forms. -/
structure VectorModel (P : RootDatum ι X Y) (V : Type*) [AddCommGroup V] [Module ℚ V] where
  /-- The embedding of the lattice. -/
  emb : X →+ V
  injective : Function.Injective emb
  /-- The extensions of the coroots. -/
  coroot : ι → V →ₗ[ℚ] ℚ
  coroot_emb : ∀ i x, coroot i (emb x) = P.coroot' i x

namespace VectorModel

variable {P : RootDatum ι X Y} {P' : RootDatum ι' X' Y'} (E : VectorModel P V) (E' : VectorModel P' V)

/-- The roots, as vectors of `V`. -/
def r (i : ι) : V := E.emb (P.root i)

lemma r_ne_zero (i : ι) : E.r i ≠ 0 := fun h => P.ne_zero i (E.injective (by rw [map_zero]; exact h))

lemma coroot_r (i j : ι) : E.coroot i (E.r j) = P.pairing j i := by
  rw [r, coroot_emb]; rfl

lemma coroot_self (i : ι) : E.coroot i (E.r i) = 2 := by
  rw [coroot_r, P.pairing_same]; norm_num

lemma r_reflectionPerm (i j : ι) : E.r (P.reflectionPerm i j) = E.r j - E.coroot i (E.r j) • E.r i := by
  rw [coroot_r, r, P.root_reflectionPerm, P.reflection_apply, map_sub, map_zsmul, Int.cast_smul_eq_zsmul]
  rfl

lemma r_neg (i : ι) : E.r (P.reflectionPerm i i) = -E.r i := by
  rw [r_reflectionPerm, coroot_self, two_smul]; abel

/-- The positive multiples of the roots are stable under reflections. -/
lemma exists_smul_reflection (i : ι) {v : V} (hv : ∃ x : ℚ, 0 < x ∧ ∃ m, v = x • E.r m) : ∃ x : ℚ, 0 < x ∧ ∃ m, v - E.coroot i v • E.r i = x • E.r m := by
  obtain ⟨x, hx, m, rfl⟩ := hv
  exact ⟨x, hx, P.reflectionPerm i m, by rw [r_reflectionPerm, map_smul, smul_sub, smul_eq_mul, mul_smul]⟩

section Lines

variable [Finite ι] (h1 : ∀ i, ∃ i', ∃ q : ℚ, 0 < q ∧ E.r i = q • E'.r i') (h2 : ∀ i', ∃ i, ∃ q : ℚ, 0 < q ∧ E'.r i' = q • E.r i)

include h1 h2

/-- **The coroots are rescaled by the inverse factor.** -/
theorem coroot_eq {i : ι} {i' : ι'} {q : ℚ} (hq : 0 < q) (hi : E.r i = q • E'.r i') (m : ι) : E'.coroot i' (E.r m) = q * E.coroot i (E.r m) := by
  -- the linear form `d` defines the reflection in `Φ'`
  let d : V →ₗ[ℚ] ℚ := q⁻¹ • E'.coroot i'
  have hd : ∀ v, d v • E.r i = E'.coroot i' v • E'.r i' := fun v => by
    change (q⁻¹ * E'.coroot i' v) • E.r i = _
    rw [hi, smul_smul]; congr 1; field_simp
  have hd2 : d (E.r i) = 2 := by
    change q⁻¹ * E'.coroot i' (E.r i) = 2
    rw [hi, map_smul, coroot_self, smul_eq_mul]; field_simp
  by_contra hne
  set e := d (E.r m) - E.coroot i (E.r m) with he
  have he0 : e ≠ 0 := fun h0 => hne (by
    have h3 : q⁻¹ * E'.coroot i' (E.r m) = E.coroot i (E.r m) := sub_eq_zero.1 h0
    rw [← h3]; field_simp)
  let S : V → Prop := fun v => ∃ x : ℚ, 0 < x ∧ ∃ m, v = x • E.r m
  have hS' : ∀ v, S v → S (v - d v • E.r i) := by
    rintro v ⟨x, hx, m, rfl⟩
    obtain ⟨m', y, hy, hm⟩ := h1 m
    obtain ⟨z, hz, n', hn⟩ := E'.exists_smul_reflection i' (v := x • E.r m) ⟨x * y, mul_pos hx hy, m', by rw [hm, smul_smul]⟩
    obtain ⟨n, w, hw, hn'⟩ := h2 n'
    exact ⟨z * w, mul_pos hz hw, n, by rw [hd, hn, hn', smul_smul]⟩
  -- the orbit of a root under the product of the two reflections
  have hk : ∀ k : ℕ, S (E.r m - ((k : ℚ) * e) • E.r i) := fun k => by
    induction k with
    | zero => exact ⟨1, one_pos, m, by simp⟩
    | succ k ih =>
      have h3 := hS' _ (E.exists_smul_reflection i ih)
      convert h3 using 1
      simp only [map_sub, map_smul, hd2, coroot_self, smul_eq_mul]
      rw [show d (E.r m) = e + E.coroot i (E.r m) by rw [he]; ring]
      push_cast
      module
  choose x hx n hn using hk
  obtain ⟨k, l, hkl, hnkl⟩ := Finite.exists_ne_map_eq_of_infinite n
  have h3 : (x l - x k) • E.r m = ((x l * k - x k * l) * e) • E.r i := by
    have h4 : x l • (E.r m - ((k : ℚ) * e) • E.r i) = x k • (E.r m - ((l : ℚ) * e) • E.r i) := by
      rw [hn k, hn l, hnkl, smul_smul, smul_smul, mul_comm]
    have h5 : (x l - x k) • E.r m - ((x l * k - x k * l) * e) • E.r i = x l • (E.r m - ((k : ℚ) * e) • E.r i) - x k • (E.r m - ((l : ℚ) * e) • E.r i) := by module
    exact sub_eq_zero.1 (by rw [h5, h4, sub_self])
  have h4 := congrArg (fun v => d v - E.coroot i v) h3
  simp only [map_smul, hd2, coroot_self, smul_eq_mul, sub_self] at h4
  have h5 : x l = x k := by
    have : (x l - x k) * e = 0 := by rw [he]; linear_combination h4
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right he0)
  rw [h5, sub_self, zero_smul] at h3
  have h6 := (smul_eq_zero.1 h3.symm).resolve_right (E.r_ne_zero i)
  have h7 : x k * ((k : ℚ) - l) = 0 := by linear_combination (mul_eq_zero.1 h6).resolve_right he0
  exact hkl (by exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left (hx k).ne'))

/-- The pairings of the two root systems. -/
theorem pairing_eq {i j : ι} {i' j' : ι'} {q s : ℚ} (hq : 0 < q) (hi : E.r i = q • E'.r i') (hj : E.r j = s • E'.r j') :
    s * P'.pairing j' i' = q * P.pairing j i := by
  rw [← E'.coroot_r, ← E.coroot_r, ← coroot_eq E E' h1 h2 hq hi, hj, map_smul, smul_eq_mul]

end Lines

section Base

variable [Finite ι] (b : P.Base)

omit [Finite ι] in
/-- The simple roots are linearly independent over `ℚ`. -/
lemma linearIndependent_r : LinearIndependent ℚ fun j : b.support => E.r j := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
  exact b.linearIndepOn_root.map' E.emb.toIntLinearMap (LinearMap.ker_eq_bot.2 E.injective)

/-- Express the image of a root in the images of the simple roots. The finiteness
argument is retained for compatibility with the original theorem. -/
lemma r_eq_sum {ι X Y V : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup V]
    [Module ℚ V] {P : RootDatum ι X Y} (E : VectorModel P V) [Finite ι] (b : P.Base) (i : ι) :
    E.r i = ∑ j : b.support, (rootCoeff b i j : ℚ) • E.r j := by
  conv_lhs => rw [r, root_eq_sum_rootCoeff b i, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, Int.cast_smul_eq_zsmul]; rfl

/-- If the linear form `h` is positive on the simple roots, then a root on which `h` is nonnegative has nonnegative coefficients. -/
lemma rootCoeff_nonneg {h : V →ₗ[ℚ] ℚ} (hb : ∀ j ∈ b.support, 0 < h (E.r j)) {i : ι} (hi : 0 ≤ h (E.r i)) (j : b.support) : 0 ≤ rootCoeff b i j := by
  let _ := P.indexNeg
  rcases RootPairing.Base.IsPos.or_neg b i with h1 | h1
  · exact rootCoeff_nonneg_of_isPos b h1 j
  exfalso
  have h2 : 0 ≤ h (E.r (P.reflectionPerm i i)) := by
    rw [E.r_eq_sum b, map_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (by exact_mod_cast rootCoeff_nonneg_of_isPos b h1 j) (hb j j.2).le
  rw [r_neg, map_neg] at h2
  have h3 : ∑ j : b.support, (rootCoeff b (P.reflectionPerm i i) j : ℚ) * h (E.r j) = 0 := by
    have h4 : h (E.r (P.reflectionPerm i i)) = 0 := by rw [r_neg, map_neg]; linarith
    rw [E.r_eq_sum b, map_sum] at h4
    simpa using h4
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun (j : b.support) _ => mul_nonneg (by exact_mod_cast rootCoeff_nonneg_of_isPos b h1 j) (hb j j.2).le).1 h3
  refine E.r_ne_zero (P.reflectionPerm i i) ?_
  rw [E.r_eq_sum b]
  exact Finset.sum_eq_zero fun j hj => by rw [(mul_eq_zero.1 (h5 j hj)).resolve_right (hb j j.2).ne', zero_smul]

/-- **Simple roots correspond to simple roots.** -/
theorem mem_support_of_smul [Finite ι'] [P'.IsReduced] (h2 : ∀ i', ∃ i, ∃ q : ℚ, 0 < q ∧ E'.r i' = q • E.r i) (b' : P'.Base) {h : V →ₗ[ℚ] ℚ}
    (hb : ∀ j ∈ b.support, 0 < h (E.r j)) (hb' : ∀ j ∈ b'.support, 0 < h (E'.r j)) {i : ι} (hi : i ∈ b.support) {i' : ι'} {q : ℚ} (hq : 0 < q)
    (hii : E.r i = q • E'.r i') : i' ∈ b'.support := by
  classical
  have hpos : 0 < h (E'.r i') := by
    have := hb i hi
    rw [hii, map_smul, smul_eq_mul] at this
    exact pos_of_mul_pos_right this hq.le
  have hc := fun j => E'.rootCoeff_nonneg b' hb' hpos.le j
  obtain ⟨m, hm⟩ : ∃ m, rootCoeff b' i' m ≠ 0 := by
    by_contra! h0
    exact E'.r_ne_zero i' (by rw [E'.r_eq_sum b']; exact Finset.sum_eq_zero fun j _ => by rw [h0, Int.cast_zero, zero_smul])
  choose g x hx hg using fun m : b'.support => h2 m
  have hgc : ∀ m j, 0 ≤ rootCoeff b (g m) j := fun m j => E.rootCoeff_nonneg b hb (by
    have := hb' m m.2
    rw [hg, map_smul, smul_eq_mul] at this
    exact (pos_of_mul_pos_right this (hx m).le).le) j
  -- compare the coefficients of `α = q α'`
  have hlin : ∀ j : b.support, j ≠ ⟨i, hi⟩ → ∑ m : b'.support, q * rootCoeff b' i' m * x m * rootCoeff b (g m) j = 0 := by
    have h3 : ∑ j : b.support, (∑ m : b'.support, q * rootCoeff b' i' m * x m * rootCoeff b (g m) j) • E.r j = ∑ j : b.support, (if j = ⟨i, hi⟩ then (1 : ℚ) else 0) • E.r j := by
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hii, E'.r_eq_sum b', Finset.smul_sum]
      simp only [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hg m, E.r_eq_sum b (g m), Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [smul_smul]; ring_nf
    intro j hj
    have h4 := (Fintype.linearIndependent_iff.1 (E.linearIndependent_r b)) (fun j => (∑ m : b'.support, q * rootCoeff b' i' m * x m * rootCoeff b (g m) j) -
      if j = ⟨i, hi⟩ then (1 : ℚ) else 0) (by simp only [sub_smul, Finset.sum_sub_distrib]; rw [h3, sub_self]) j
    rwa [ite_eq_right hj, sub_zero] at h4
  have hcq : ∀ m, (0 : ℚ) ≤ rootCoeff b' i' m := fun m => by exact_mod_cast hc m
  have hgq : ∀ m j, (0 : ℚ) ≤ rootCoeff b (g m) j := fun m j => by exact_mod_cast hgc m j
  have hm0 : ∀ j : b.support, j ≠ ⟨i, hi⟩ → (rootCoeff b (g m) j : ℚ) = 0 := fun j hj => by
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => mul_nonneg (mul_nonneg (mul_nonneg hq.le (hcq m)) (hx m).le) (hgq m j)).1 (hlin j hj) m (Finset.mem_univ _)
    exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero (mul_ne_zero hq.ne' (by exact_mod_cast hm)) (hx m).ne')
  have h4 : E.r (g m) = (rootCoeff b (g m) ⟨i, hi⟩ : ℚ) • E.r i := by
    rw [E.r_eq_sum b (g m), Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj => by rw [hm0 j hj, zero_smul]) (by simp)]
  -- so the simple root `m` of `b'` is a multiple of `α'`
  have h5 : E'.r m = (x m * rootCoeff b (g m) ⟨i, hi⟩ * q) • E'.r i' := by rw [hg, h4, hii, smul_smul, smul_smul]
  set y := x m * rootCoeff b (g m) ⟨i, hi⟩ * q with hy
  have hli : ¬ LinearIndependent ℤ ![P'.root m, P'.root i'] := fun hli => by
    have h6 : (y.den : ℤ) • P'.root m + (-y.num) • P'.root i' = 0 := by
      apply E'.injective
      rw [map_zero, map_add, map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ]
      change _ • E'.r m + _ • E'.r i' = 0
      rw [h5, smul_smul, ← add_smul]
      push_cast
      rw [Rat.den_mul_eq_num, add_neg_cancel, zero_smul]
    exact y.den_ne_zero (by exact_mod_cast (LinearIndependent.pair_iff.1 hli _ _ h6).1)
  rcases RootPairing.IsReduced.eq_or_eq_neg _ _ hli with h6 | h6
  · rw [← P'.root.injective h6]; exact m.2
  · exfalso
    have h7 : E'.r m = -E'.r i' := by rw [r, h6, map_neg]; rfl
    have h8 := hb' m m.2
    rw [h7, map_neg] at h8
    linarith

/-- **Rescaling a simply laced root system does not change the Cartan matrix.** Let `h` be a linear form on `V` which is positive on the simple roots of `Φ` and takes integral values
on the lattice of `Φ'`. -/
theorem exists_base_cartanMatrix_eq [Finite ι'] [P.IsReduced] [P'.IsReduced] (h1 : ∀ i, ∃ i', ∃ q : ℚ, 0 < q ∧ E.r i = q • E'.r i')
    (h2 : ∀ i', ∃ i, ∃ q : ℚ, 0 < q ∧ E'.r i' = q • E.r i) {h : V →ₗ[ℚ] ℚ} (hb : ∀ j ∈ b.support, 0 < h (E.r j)) (f : X' →+ ℤ) (hf : ∀ x, h (E'.emb x) = f x)
    (hsl : ∀ i ∈ b.support, ∀ j ∈ b.support, i ≠ j → P.pairing i j = 0 ∨ P.pairing i j = -1 ∧ P.pairing j i = -1) :
    ∃ (b' : P'.Base) (e : b.support ≃ b'.support), ∀ i j, P'.pairing (e i) (e j) = P.pairing i j := by
  classical
  have hne : ∀ i, h (E.r i) ≠ 0 := fun i h0 => by
    refine E.r_ne_zero i ?_
    rw [E.r_eq_sum b]
    have h3 := fun j => E.rootCoeff_nonneg b hb h0.ge j
    have h4 : ∑ j : b.support, (rootCoeff b i j : ℚ) * h (E.r j) = 0 := by
      rw [E.r_eq_sum b, map_sum] at h0
      simpa using h0
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun (j : b.support) _ => mul_nonneg (by exact_mod_cast h3 j) (hb j j.2).le).1 h4
    exact Finset.sum_eq_zero fun j hj => by rw [(mul_eq_zero.1 (h5 j hj)).resolve_right (hb j j.2).ne', zero_smul]
  obtain ⟨b', hb'⟩ := RootDatum.exists_base_pos_of_regular P' f fun i' h0 => by
    obtain ⟨i, q, hq, hi⟩ := h2 i'
    have h3 : h (E'.r i') = 0 := by rw [r, hf, h0, Int.cast_zero]
    rw [hi, map_smul, smul_eq_mul] at h3
    exact hne i ((mul_eq_zero.1 h3).resolve_left hq.ne')
  have hb'' : ∀ j ∈ b'.support, 0 < h (E'.r j) := fun j hj => by rw [r, hf]; exact_mod_cast hb' j hj
  choose σ q hq hσ using h1
  have hinj : Function.Injective fun i : b.support => (⟨σ i, mem_support_of_smul E E' b h2 b' hb hb'' i.2 (hq i) (hσ i)⟩ : b'.support) := fun i j hij => by
    have h3 : σ i = σ j := congrArg Subtype.val hij
    have h4 : q j • E.r i - q i • E.r j = 0 := by rw [hσ i, hσ j, h3, smul_smul, smul_smul, mul_comm, sub_self]
    by_contra hne
    have h5 := Fintype.linearIndependent_iff.1 (E.linearIndependent_r b) (fun m => (if m = i then q j else 0) - if m = j then q i else 0)
      (by simp only [sub_smul, ite_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; exact h4) i
    rw [ite_eq_left rfl, ite_eq_right hne, sub_zero] at h5
    exact (hq j).ne' h5
  have hsurj : Function.Surjective fun i : b.support => (⟨σ i, mem_support_of_smul E E' b h2 b' hb hb'' i.2 (hq i) (hσ i)⟩ : b'.support) := fun i' => by
    obtain ⟨i, x, hx, hi⟩ := h2 i'
    have hi1 := mem_support_of_smul E' E b' (fun i => ⟨σ i, q i, hq i, hσ i⟩) b hb'' hb i'.2 hx hi
    refine ⟨⟨i, hi1⟩, Subtype.ext ?_⟩
    have h3 : E'.r i' = (x * q i) • E'.r (σ i) := by rw [hi, hσ i, smul_smul]
    have h4 := mem_support_of_smul E E' b h2 b' hb hb'' hi1 (hq i) (hσ i)
    by_contra hne
    have h5 := Fintype.linearIndependent_iff.1 (E'.linearIndependent_r b') (fun m => (if m = i' then (1 : ℚ) else 0) - if m = ⟨σ i, h4⟩ then x * q i else 0)
      (by simp only [sub_smul, ite_smul, zero_smul, one_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rw [h3, sub_self]) i'
    rw [ite_eq_left rfl, ite_eq_right fun h6 => hne (congrArg Subtype.val h6).symm, sub_zero] at h5
    exact one_ne_zero h5
  refine ⟨b', Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun i j => ?_⟩
  change P'.pairing (σ i) (σ j) = P.pairing i j
  by_cases hij : i = j
  · rw [hij, P.pairing_same, P'.pairing_same]
  have h3 := pairing_eq E E' (fun i => ⟨σ i, q i, hq i, hσ i⟩) h2 (hq j) (hσ j) (hσ i)
  have h4 := pairing_eq E E' (fun i => ⟨σ i, q i, hq i, hσ i⟩) h2 (hq i) (hσ i) (hσ j)
  have hi0 := hq i
  have hj0 := hq j
  rcases hsl i i.2 j j.2 fun h5 => hij (Subtype.ext h5) with h5 | ⟨h5, h6⟩
  · rw [h5, Int.cast_zero, mul_zero] at h3
    rw [h5]
    exact_mod_cast (mul_eq_zero.1 h3).resolve_left hi0.ne'
  · rw [h5] at h3 ⊢
    rw [h6] at h4
    have h7 : (P'.pairing (σ i) (σ j) : ℚ) * P'.pairing (σ j) (σ i) = 1 := by
      have : (q i * q j) * ((P'.pairing (σ i) (σ j) : ℚ) * P'.pairing (σ j) (σ i) - 1) = 0 := by
        push_cast at h3 h4
        linear_combination (q j * P'.pairing (σ j) (σ i)) * h3 - q j * h4
      linarith [(mul_eq_zero.1 this).resolve_left (mul_pos hi0 hj0).ne']
    have h8 : P'.pairing (σ i) (σ j) < 0 := by
      have : q i * (P'.pairing (σ i) (σ j) : ℚ) < 0 := by rw [h3]; push_cast; linarith
      exact_mod_cast neg_of_mul_neg_right this hi0.le
    have h9 : P'.pairing (σ i) (σ j) * P'.pairing (σ j) (σ i) = 1 := by exact_mod_cast h7
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h9 with h10 | h10 <;> omega

end Base

end VectorModel

end GroupScheme
end AlgebraicGeometry
