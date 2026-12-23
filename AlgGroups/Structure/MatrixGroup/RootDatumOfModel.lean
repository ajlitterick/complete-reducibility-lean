/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.RootDatum.CorootOfRoots
import AlgGroups.Structure.RootDatum.SimplyConnected
import AlgGroups.RootData.ClassicalRoots

/-!
# The root datum of a group whose roots match a lattice model

Let `G = Spec A` be a connected reductive group with maximal torus `T = Spec (A ⧸ I)`, and suppose
that under some isomorphism `φ : X(T) ≃ ℤ^n` the root set of `(G, T)` is carried onto the root set
`Φ_B`, `Φ_C` or `Φ_D` of `ClassicalRoots`.  Then, without computing any Weyl group action:

* the coroots of `reductiveRootDatum` are the model coroots,
  `α^∨ (x) = φ x ⬝ coroot (φ α)` (`reductiveRootDatum_coroot_eq_dot`), by uniqueness of coroots
  (`reductiveRootDatum_coroot_eq_of_mapsTo`);
* `IsOfDynkinType` holds for the matching type, using the standard simple roots and Mathlib's
  `RootPairing.Base.mkOfPairwiseLEZero`;
* `IsSimplyConnected` holds as soon as the model coroots span `ℤ^n`.

This is proved for a `LatticeModel n t`, in which the coroots are part of the data. The classical models are packaged as
`ClassicalRoots.Model n t`, with `Model.toLatticeModel`.  Instances: `Model.B n`, `Model.C n`,
`Model.D n` (`4 ≤ n`).

Neither `IsOfDynkinType` nor `IsSimplyConnected` depends on a choice of maximal torus in the sense
that matters here: both are statements about `reductiveRootDatum I hred hT` for the given torus
ideal `I`, and the theorems below hold for any `(I, hT)` whose root set matches the model.  Any two
maximal tori are conjugate, so the root data are isomorphic, but this is not used.
-/

open Matrix Finset AlgebraicGeometry.GroupScheme

universe u

/-! ### The model side -/

namespace ClassicalRoots

variable {n : ℕ}

lemma epsN_eq_eps (i : Fin n) : epsN n i = eps i := by
  funext m
  simp [epsN, eps, Pi.single_apply, Fin.ext_iff, eq_comm]

lemma sum_smul_eps (v : Fin n → ℤ) : ∑ k, v k • eps k = v := by
  funext m
  simp [eps, Finset.sum_apply, Pi.single_apply]

section Lattice

variable (L : Submodule ℤ (Fin n → ℤ))

lemma epsN_sub_mem_aux (h : ∀ i : Fin n, i.val + 1 < n → epsN n i - epsN n (i.val + 1) ∈ L) :
    ∀ a d : ℕ, a + d < n → epsN n a - epsN n (a + d) ∈ L := by
  intro a d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hlt
    have h1 := ih (by omega)
    have h2 := h ⟨a + d, by omega⟩ (by simp; omega)
    have := L.add_mem h1 h2
    simpa [← add_assoc] using this

lemma eps_sub_mem (h : ∀ i : Fin n, i.val + 1 < n → epsN n i - epsN n (i.val + 1) ∈ L)
    (i j : Fin n) : eps i - eps j ∈ L := by
  rcases le_total i.val j.val with hij | hij
  · have := epsN_sub_mem_aux L h i.val (j.val - i.val) (by omega)
    rwa [show i.val + (j.val - i.val) = j.val by omega, epsN_eq_eps, epsN_eq_eps] at this
  · have := L.neg_mem (epsN_sub_mem_aux L h j.val (i.val - j.val) (by omega))
    rwa [show j.val + (i.val - j.val) = i.val by omega, epsN_eq_eps, epsN_eq_eps, neg_sub] at this

lemma mem_of_all_eps (he : ∀ i, eps i ∈ L) (v : Fin n → ℤ) : v ∈ L := by
  rw [← sum_smul_eps v]
  exact L.sum_mem fun k _ => L.smul_mem _ (he k)

lemma long_mem (hd : ∀ i j, eps i - eps j ∈ L) (hp : ∀ i j, i ≠ j → eps i + eps j ∈ L)
    {v : Fin n → ℤ} (hv : IsLong v) : v ∈ L := by
  obtain ⟨i, j, hij, s, t, hs, ht, rfl⟩ := hv
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · simpa using hp i j hij
  · simpa [sub_eq_add_neg] using hd i j
  · simpa [sub_eq_add_neg, add_comm] using hd j i
  · have := L.neg_mem (hp i j hij)
    convert this using 1
    module

lemma double_mem (h2 : ∀ i, (2 : ℤ) • eps i ∈ L) {v : Fin n → ℤ} (hv : IsDouble v) : v ∈ L := by
  obtain ⟨i, s, hs, rfl⟩ := hv
  rcases hs with rfl | rfl
  · simpa using h2 i
  · simpa using L.neg_mem (h2 i)

lemma short_mem (he : ∀ i, eps i ∈ L) {v : Fin n → ℤ} (hv : IsShort v) : v ∈ L := by
  obtain ⟨i, s, hs, rfl⟩ := hv
  exact L.smul_mem _ (he i)

end Lattice

/-- `pairing v v = 2` for the roots of `B_n`, `C_n`, `D_n`. -/
lemma pairing_self_of_isLong {v : Fin n → ℤ} (hv : IsLong v) : pairing v v = 2 := by
  obtain ⟨i, j, hij, s, t, hs, ht, rfl⟩ := hv
  rw [pairing, coroot_long hij hs ht, dot_long hij hs ht]

lemma pairing_self_of_isShort {v : Fin n → ℤ} (hv : IsShort v) : pairing v v = 2 := by
  obtain ⟨i, s, hs, rfl⟩ := hv
  rw [pairing, coroot_short i hs, smul_dotProduct, dotProduct_smul, eps_dot_eps]
  have := sq_of_isSign hs
  simp only [ite_true, smul_eq_mul]
  linear_combination 2 * this

lemma pairing_self_of_isDouble {v : Fin n → ℤ} (hv : IsDouble v) : pairing v v = 2 := by
  obtain ⟨i, s, hs, rfl⟩ := hv
  rw [pairing, coroot_double i hs, smul_dotProduct, dotProduct_smul, eps_dot_eps]
  have := sq_of_isSign hs
  simp only [ite_true, smul_eq_mul]
  linear_combination 2 * this

/-- Linear independence of the simple roots from the nonvanishing of the Cartan determinant. -/
lemma linearIndependent_of_det {simple : Fin n → Fin n → ℤ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hdet : M.det ≠ 0) (h : ∀ i j, pairing (simple i) (simple j) = M i j) :
    LinearIndependent ℤ simple := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have : g ᵥ* M = 0 := by
    funext j
    have h1 : (∑ i, g i • simple i) ⬝ᵥ coroot (simple j) = 0 := by rw [hg]; simp
    show g ⬝ᵥ (fun i => M i j) = 0
    rw [← h1]
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := h i j
    rw [pairing, dotProduct] at this
    rw [← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  exact fun i => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet this) i

/-- The combinatorial data of a classical root system inside `ℤ^n`, as needed to build a base of
a root datum with these roots. -/
structure Model (n : ℕ) (t : SimpleDynkinType) where
  /-- The root set. -/
  Φ : Set (Fin n → ℤ)
  /-- The simple roots. -/
  simple : Fin n → Fin n → ℤ
  /-- The indexing of the simple roots by the nodes of the Dynkin diagram of `t`. -/
  e : Fin t.rank ≃ Fin n
  refl_mem : ∀ v ∈ Φ, ∀ x ∈ Φ, reflect v x ∈ Φ
  pairing_self : ∀ v ∈ Φ, pairing v v = 2
  two_eps_mem : ∀ i, (2 : ℤ) • eps i ∈ Submodule.span ℤ Φ
  simple_mem : ∀ i, simple i ∈ Φ
  simple_li : LinearIndependent ℤ simple
  pairing_simple_le : ∀ i j, i ≠ j → pairing (simple i) (simple j) ≤ 0
  mem_span_simple : ∀ v ∈ Φ, v ∈ Submodule.span ℤ (Set.range simple)
  coroot_mem_span : ∀ v ∈ Φ,
    coroot v ∈ Submodule.span ℤ (Set.range fun i => coroot (simple i))
  cartan : ∀ i j, pairing (simple (e i)) (simple (e j)) = t.cartanMatrix i j

/-! #### Type `B` -/

section TypeB

lemma simpleB_succ (i : Fin n) (hi : i.val + 1 < n) :
    simpleB n i = epsN n i - epsN n (i.val + 1) := by simp [simpleB, hi]

lemma simpleB_last (i : Fin n) (hi : ¬ i.val + 1 < n) : simpleB n i = epsN n i := by
  simp [simpleB, hi]

lemma simpleC_succ (i : Fin n) (hi : i.val + 1 < n) :
    simpleC n i = epsN n i - epsN n (i.val + 1) := by simp [simpleC, hi]

lemma simpleC_last (i : Fin n) (hi : ¬ i.val + 1 < n) : simpleC n i = (2 : ℤ) • epsN n i := by
  simp [simpleC, hi]

lemma simpleD_succ (i : Fin n) (hi : i.val + 1 < n) :
    simpleD n i = epsN n i - epsN n (i.val + 1) := by simp [simpleD, hi]

lemma simpleD_last (i : Fin n) (hi : ¬ i.val + 1 < n) :
    simpleD n i = epsN n (n - 2) + epsN n (n - 1) := by simp [simpleD, hi]

/-- An index in `Fin n` for `n - 1`, given a witness. -/
def lastIdx (i : Fin n) : Fin n := ⟨n - 1, by have := i.pos; omega⟩

lemma not_lt_lastIdx (i : Fin n) : ¬ (lastIdx i).val + 1 < n := by simp [lastIdx]; omega

lemma span_mem_simpleB (v : Fin n → ℤ) : v ∈ Submodule.span ℤ (Set.range (simpleB n)) := by
  set L := Submodule.span ℤ (Set.range (simpleB n))
  have hs : ∀ i : Fin n, i.val + 1 < n → epsN n i - epsN n (i.val + 1) ∈ L := fun i hi => by
    rw [← simpleB_succ i hi]; exact Submodule.subset_span ⟨i, rfl⟩
  have hd := eps_sub_mem L hs
  refine mem_of_all_eps L (fun i => ?_) v
  have hl : eps (lastIdx i) ∈ L := by
    rw [← epsN_eq_eps, ← simpleB_last _ (not_lt_lastIdx i)]
    exact Submodule.subset_span ⟨_, rfl⟩
  simpa using L.add_mem (hd i (lastIdx i)) hl

lemma span_coroot_simpleB {v : Fin n → ℤ} (hv : v ∈ PhiB n) :
    coroot v ∈ Submodule.span ℤ (Set.range fun i => coroot (simpleB n i)) := by
  set L := Submodule.span ℤ (Set.range fun i => coroot (simpleB n i))
  have hs : ∀ i : Fin n, i.val + 1 < n → epsN n i - epsN n (i.val + 1) ∈ L := fun i hi => by
    have : coroot (simpleB n i) ∈ L := Submodule.subset_span ⟨i, rfl⟩
    rw [coroot_simpleB, simpleCorootB] at this
    simpa [hi] using this
  have hd := eps_sub_mem L hs
  have h2 : ∀ i, (2 : ℤ) • eps i ∈ L := fun i => by
    have hl : (2 : ℤ) • eps (lastIdx i) ∈ L := by
      have : coroot (simpleB n (lastIdx i)) ∈ L := Submodule.subset_span ⟨_, rfl⟩
      rw [coroot_simpleB, simpleCorootB] at this
      simpa [not_lt_lastIdx i, epsN_eq_eps] using this
    have := L.add_mem (L.smul_mem 2 (hd i (lastIdx i))) hl
    convert this using 1
    module
  have hp : ∀ i j, i ≠ j → eps i + eps j ∈ L := fun i j _ => by
    have := L.add_mem (hd i j) (h2 j)
    convert this using 1
    module
  rw [mem_PhiB] at hv
  rcases hv with hv | ⟨i, s, hs', rfl⟩
  · obtain ⟨i, j, hij, s, t, hs', ht, rfl⟩ := hv
    rw [coroot_long hij hs' ht]
    exact long_mem L hd hp ⟨i, j, hij, s, t, hs', ht, rfl⟩
  · rw [coroot_short i hs']
    have := L.smul_mem s (h2 i)
    convert this using 1
    module

end TypeB


/-! #### Type `C` -/

section TypeC

lemma span_mem_simpleC {v : Fin n → ℤ} (hv : v ∈ PhiC n) :
    v ∈ Submodule.span ℤ (Set.range (simpleC n)) := by
  set L := Submodule.span ℤ (Set.range (simpleC n))
  have hs : ∀ i : Fin n, i.val + 1 < n → epsN n i - epsN n (i.val + 1) ∈ L := fun i hi => by
    rw [← simpleC_succ i hi]; exact Submodule.subset_span ⟨i, rfl⟩
  have hd := eps_sub_mem L hs
  have h2 : ∀ i, (2 : ℤ) • eps i ∈ L := fun i => by
    have hl : (2 : ℤ) • eps (lastIdx i) ∈ L := by
      have : simpleC n (lastIdx i) ∈ L := Submodule.subset_span ⟨_, rfl⟩
      rwa [simpleC_last _ (not_lt_lastIdx i), epsN_eq_eps] at this
    have := L.add_mem (L.smul_mem 2 (hd i (lastIdx i))) hl
    convert this using 1
    module
  have hp : ∀ i j, i ≠ j → eps i + eps j ∈ L := fun i j _ => by
    have := L.add_mem (hd i j) (h2 j)
    convert this using 1
    module
  rw [mem_PhiC] at hv
  rcases hv with hv | hv
  · exact long_mem L hd hp hv
  · exact double_mem L h2 hv

lemma span_coroot_simpleC (v : Fin n → ℤ) :
    coroot v ∈ Submodule.span ℤ (Set.range fun i => coroot (simpleC n i)) := by
  set L := Submodule.span ℤ (Set.range fun i => coroot (simpleC n i))
  have hs : ∀ i : Fin n, i.val + 1 < n → epsN n i - epsN n (i.val + 1) ∈ L := fun i hi => by
    have : coroot (simpleC n i) ∈ L := Submodule.subset_span ⟨i, rfl⟩
    rw [coroot_simpleC, simpleCorootC] at this
    simpa [hi] using this
  have hd := eps_sub_mem L hs
  refine mem_of_all_eps L (fun i => ?_) _
  have hl : eps (lastIdx i) ∈ L := by
    have : coroot (simpleC n (lastIdx i)) ∈ L := Submodule.subset_span ⟨_, rfl⟩
    rw [coroot_simpleC, simpleCorootC] at this
    simpa [not_lt_lastIdx i, epsN_eq_eps] using this
  simpa using L.add_mem (hd i (lastIdx i)) hl

end TypeC

/-! #### Type `D` -/

section TypeD

lemma span_mem_simpleD (hn : 2 ≤ n) {v : Fin n → ℤ} (hv : IsLong v) :
    v ∈ Submodule.span ℤ (Set.range (simpleD n)) := by
  set L := Submodule.span ℤ (Set.range (simpleD n))
  have hs : ∀ i : Fin n, i.val + 1 < n → epsN n i - epsN n (i.val + 1) ∈ L := fun i hi => by
    rw [← simpleD_succ i hi]; exact Submodule.subset_span ⟨i, rfl⟩
  have hd := eps_sub_mem L hs
  let a : Fin n := ⟨n - 2, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hab : eps a + eps b ∈ L := by
    have : simpleD n b ∈ L := Submodule.subset_span ⟨_, rfl⟩
    rw [simpleD_last b (by simp [b]; omega)] at this
    have e1 : epsN n (n - 2) = eps a := epsN_eq_eps a
    have e2 : epsN n (n - 1) = eps b := epsN_eq_eps b
    rwa [e1, e2] at this
  have hp : ∀ i j, i ≠ j → eps i + eps j ∈ L := fun i j _ => by
    have := L.add_mem (L.add_mem (hd i a) (hd j b)) hab
    convert this using 1
    module
  exact long_mem L hd hp hv

lemma coroot_simpleD' (hn : 2 ≤ n) (i : Fin n) : coroot (simpleD n i) = simpleD n i := by
  rw [coroot_simpleD hn, simpleCorootD]

end TypeD

/-! #### The models -/

/-- The model of type `B_n` (`1 ≤ n`). -/
def Model.B (n : ℕ) (hn : 1 ≤ n) : Model n (SimpleDynkinType.B n) where
  Φ := (PhiB n : Set (Fin n → ℤ))
  simple := simpleB n
  e := Equiv.refl _
  refl_mem v hv x hx := reflect_mem_PhiB hv hx
  pairing_self v hv := by
    rcases mem_PhiB.1 hv with h | h
    · exact pairing_self_of_isLong h
    · exact pairing_self_of_isShort h
  two_eps_mem i := by
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact mem_PhiB.2 (Or.inr ⟨i, 1, Or.inl rfl, by simp⟩)
  simple_mem i := by
    by_cases hi : i.val + 1 < n
    · rw [Finset.mem_coe, mem_PhiB, simpleB_succ i hi, epsN_eq_eps]
      refine Or.inl ⟨i, ⟨i.val + 1, hi⟩, ?_, 1, -1, Or.inl rfl, Or.inr rfl, ?_⟩
      · intro h; have := congrArg Fin.val h; simp at this
      · rw [← epsN_eq_eps ⟨i.val + 1, hi⟩]; simp [sub_eq_add_neg]
    · rw [Finset.mem_coe, mem_PhiB, simpleB_last i hi, epsN_eq_eps]
      exact Or.inr ⟨i, 1, Or.inl rfl, by simp⟩
  simple_li := linearIndependent_of_det (CartanMatrix.B n) (by rw [det_B hn]; norm_num)
    (pairing_simpleB)
  pairing_simple_le i j hij := by
    rw [pairing_simpleB]; exact (isFiniteCartan_B n).offDiag_nonpos i j hij
  mem_span_simple v _ := span_mem_simpleB v
  coroot_mem_span v hv := span_coroot_simpleB (Finset.mem_coe.1 hv)
  cartan i j := pairing_simpleB _ _

/-- The model of type `C_n` (`1 ≤ n`). -/
def Model.C (n : ℕ) (hn : 1 ≤ n) : Model n (SimpleDynkinType.C n) where
  Φ := (PhiC n : Set (Fin n → ℤ))
  simple := simpleC n
  e := Equiv.refl _
  refl_mem v hv x hx := reflect_mem_PhiC hv hx
  pairing_self v hv := by
    rcases mem_PhiC.1 hv with h | h
    · exact pairing_self_of_isLong h
    · exact pairing_self_of_isDouble h
  two_eps_mem i := by
    refine Submodule.subset_span ?_
    exact mem_PhiC.2 (Or.inr ⟨i, 1, Or.inl rfl, by simp⟩)
  simple_mem i := by
    by_cases hi : i.val + 1 < n
    · rw [Finset.mem_coe, mem_PhiC, simpleC_succ i hi, epsN_eq_eps]
      refine Or.inl ⟨i, ⟨i.val + 1, hi⟩, ?_, 1, -1, Or.inl rfl, Or.inr rfl, ?_⟩
      · intro h; have := congrArg Fin.val h; simp at this
      · rw [← epsN_eq_eps ⟨i.val + 1, hi⟩]; simp [sub_eq_add_neg]
    · rw [Finset.mem_coe, mem_PhiC, simpleC_last i hi, epsN_eq_eps]
      exact Or.inr ⟨i, 1, Or.inl rfl, by simp⟩
  simple_li := linearIndependent_of_det (CartanMatrix.C n) (by rw [det_C hn]; norm_num)
    (pairing_simpleC)
  pairing_simple_le i j hij := by
    rw [pairing_simpleC]; exact (isFiniteCartan_C n).offDiag_nonpos i j hij
  mem_span_simple v hv := span_mem_simpleC (Finset.mem_coe.1 hv)
  coroot_mem_span v _ := span_coroot_simpleC v
  cartan i j := pairing_simpleC _ _

/-- The model of type `D_n` for `n ≥ 2`, given that the Cartan matrix is nonsingular. For `n = 2` the
root system is `A₁ × A₁`, and for `n = 3` it is `A₃`. -/
def Model.ofD (n : ℕ) (hn : 2 ≤ n) (hdet : (CartanMatrix.DBourbaki n).det ≠ 0) :
    Model n (SimpleDynkinType.D n) where
  Φ := (PhiD n : Set (Fin n → ℤ))
  simple := simpleD n
  e := Equiv.refl _
  refl_mem v hv x hx := reflect_mem_PhiD hv hx
  pairing_self v hv := pairing_self_of_isLong (mem_PhiD.1 hv)
  two_eps_mem i := by
    let j : Fin n := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hij : i ≠ j := by
      by_cases h : i.val = 0 <;> simp [j, h, Fin.ext_iff]
    have h1 : eps i + eps j ∈ (PhiD n : Set (Fin n → ℤ)) := by
      rw [Finset.mem_coe, mem_PhiD]; exact ⟨i, j, hij, 1, 1, Or.inl rfl, Or.inl rfl, by simp⟩
    have h2 : eps i - eps j ∈ (PhiD n : Set (Fin n → ℤ)) := by
      rw [Finset.mem_coe, mem_PhiD]
      exact ⟨i, j, hij, 1, -1, Or.inl rfl, Or.inr rfl, by simp [sub_eq_add_neg]⟩
    have := Submodule.add_mem (Submodule.span ℤ (PhiD n : Set (Fin n → ℤ))) (Submodule.subset_span h1) (Submodule.subset_span h2)
    convert this using 1
    module
  simple_mem i := by
    by_cases hi : i.val + 1 < n
    · rw [Finset.mem_coe, mem_PhiD, simpleD_succ i hi, epsN_eq_eps]
      refine ⟨i, ⟨i.val + 1, hi⟩, ?_, 1, -1, Or.inl rfl, Or.inr rfl, ?_⟩
      · intro h; have := congrArg Fin.val h; simp at this
      · rw [← epsN_eq_eps ⟨i.val + 1, hi⟩]; simp [sub_eq_add_neg]
    · rw [Finset.mem_coe, mem_PhiD, simpleD_last i hi]
      refine ⟨⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩, ?_, 1, 1, Or.inl rfl, Or.inl rfl, ?_⟩
      · intro h; have := congrArg Fin.val h; simp at this; omega
      · rw [← epsN_eq_eps ⟨n - 2, by omega⟩, ← epsN_eq_eps ⟨n - 1, by omega⟩]; simp
  simple_li := linearIndependent_of_det (CartanMatrix.DBourbaki n)
    hdet (pairing_simpleD (by omega))
  pairing_simple_le i j hij := by
    rw [pairing_simpleD (by omega)]; exact (isFiniteCartan_D n).offDiag_nonpos i j hij
  mem_span_simple v hv := span_mem_simpleD (by omega) (mem_PhiD.1 (Finset.mem_coe.1 hv))
  coroot_mem_span v hv := by
    have := span_mem_simpleD (by omega) (mem_PhiD.1 (Finset.mem_coe.1 hv))
    have h1 : coroot v = v := by
      obtain ⟨i, j, hij, s, t, hs, ht, rfl⟩ := mem_PhiD.1 (Finset.mem_coe.1 hv)
      exact coroot_long hij hs ht
    have h2 : (fun i => coroot (simpleD n i)) = simpleD n := funext (coroot_simpleD' (by omega))
    rw [h1, h2]; exact this
  cartan i j := pairing_simpleD (by omega) _ _

/-- The model of type `D_n` (`4 ≤ n`). -/
def Model.D (n : ℕ) (hn : 4 ≤ n) : Model n (SimpleDynkinType.D n) :=
  Model.ofD n (by omega) (by rw [det_D hn]; norm_num)

end ClassicalRoots

/-! ### The transfer to the group level -/

namespace AlgebraicGeometry
namespace GroupScheme

open CategoryTheory ClassicalRoots

set_option linter.unusedSectionVars false

section Transfer

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
variable {n : ℕ} {t : SimpleDynkinType}

/-- The cocharacter `x ↦ φ x ⬝ w` of `T`, for a vector `w ∈ ℤ^n`. -/
def dotChar (φ : CharLattice k I ≃+ (Fin n → ℤ)) (w : Fin n → ℤ) : CharLattice k I →+ ℤ :=
  AddMonoidHom.mk' (fun x => φ x ⬝ᵥ w) (fun x y => by simp [add_dotProduct])

@[simp] lemma dotChar_apply (φ : CharLattice k I ≃+ (Fin n → ℤ)) (w : Fin n → ℤ)
    (x : CharLattice k I) : dotChar I φ w x = φ x ⬝ᵥ w := rfl

lemma symm_mem_span (φ : CharLattice k I ≃+ (Fin n → ℤ)) {T : Set (Fin n → ℤ)}
    {S : Set (CharLattice k I)} (h : ∀ w ∈ T, φ.symm w ∈ Submodule.span ℤ S) :
    ∀ w ∈ Submodule.span ℤ T, φ.symm w ∈ Submodule.span ℤ S := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul m a _ ha =>
    have : φ.symm (m • a) = m • φ.symm a := map_zsmul φ.symm m a
    rw [show φ.symm (m • a) = m • φ.symm a from this]
    exact Submodule.smul_mem _ m ha

lemma dotChar_mem_span (φ : CharLattice k I ≃+ (Fin n → ℤ)) {T : Set (Fin n → ℤ)}
    {S : Set (CharLattice k I →+ ℤ)} (h : ∀ w ∈ T, dotChar I φ w ∈ Submodule.span ℤ S) :
    ∀ w ∈ Submodule.span ℤ T, dotChar I φ w ∈ Submodule.span ℤ S := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero =>
    have : dotChar I φ 0 = 0 := by refine AddMonoidHom.ext fun x => ?_; simp
    rw [this]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    have : dotChar I φ (a + b) = dotChar I φ a + dotChar I φ b := by
      refine AddMonoidHom.ext fun x => ?_; simp [dotProduct_add]
    rw [this]; exact Submodule.add_mem _ ha hb
  | smul m a _ ha =>
    have : dotChar I φ (m • a) = m • dotChar I φ a := by
      refine AddMonoidHom.ext fun x => ?_
      show φ x ⬝ᵥ (m • a) = m • (φ x ⬝ᵥ a)
      rw [dotProduct_smul]
    rw [this]; exact Submodule.smul_mem _ m ha

section LatticeModel

/-- A finite root system in `ℤ^n` with a base of type `t`. -/
structure LatticeModel (n : ℕ) (t : SimpleDynkinType) where
  /-- The root set. -/
  Φ : Set (Fin n → ℤ)
  /-- The coroots, as vectors for the dot product. -/
  cor : (Fin n → ℤ) → Fin n → ℤ
  /-- The simple roots. -/
  simple : Fin n → Fin n → ℤ
  /-- The indexing of the simple roots by the nodes of the Dynkin diagram of `t`. -/
  e : Fin t.rank ≃ Fin n
  refl_mem : ∀ v ∈ Φ, ∀ x ∈ Φ, x - (x ⬝ᵥ cor v) • v ∈ Φ
  pairing_self : ∀ v ∈ Φ, v ⬝ᵥ cor v = 2
  span : ∀ x : Fin n → ℤ, ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ Submodule.span ℤ Φ
  simple_mem : ∀ i, simple i ∈ Φ
  simple_li : LinearIndependent ℤ simple
  pairing_simple_le : ∀ i j, i ≠ j → simple i ⬝ᵥ cor (simple j) ≤ 0
  mem_span_simple : ∀ v ∈ Φ, v ∈ Submodule.span ℤ (Set.range simple)
  coroot_mem_span : ∀ v ∈ Φ, cor v ∈ Submodule.span ℤ (Set.range fun i => cor (simple i))
  cartan : ∀ i j, simple (e i) ⬝ᵥ cor (simple (e j)) = t.cartanMatrix i j

variable (M : LatticeModel n t) (φ : CharLattice k I ≃+ (Fin n → ℤ))

/-- If `φ` carries the root set onto the model, the root set is the preimage of the model. -/
lemma LatticeModel.rootSet_eq_preimage_of_image_eq (hΦ : φ '' rootSet I hT.isTorus = M.Φ) :
    rootSet I hT.isTorus = φ ⁻¹' M.Φ := by
  rw [← hΦ]; exact (φ.injective.preimage_image _).symm

/-- **The coroots of `reductiveRootDatum` are the model coroots.**  If an isomorphism
`φ : X(T) ≃ ℤ^n` carries the root set of `(G, T)` onto the root set of the model `M`, then
`α^∨(x) = φ x ⬝ coroot (φ α)`. -/
theorem LatticeModel.reductiveRootDatum_coroot_eq_dot (hΦ : φ '' rootSet I hT.isTorus = M.Φ)
    (α : rootSet I hT.isTorus) :
    (reductiveRootDatum I hred hT).coroot α = dotChar I φ (M.cor (φ α.1)) := by
  have hpre := LatticeModel.rootSet_eq_preimage_of_image_eq I hT M φ hΦ
  have hαΦ : φ α.1 ∈ M.Φ := by rw [← hΦ]; exact ⟨α.1, α.2, rfl⟩
  have hspan : ∀ x : CharLattice k I, ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ Submodule.span ℤ (φ ⁻¹' M.Φ) := by
    intro x
    obtain ⟨m, hm, h2⟩ := M.span (φ x)
    refine ⟨m, hm, ?_⟩
    have := symm_mem_span I φ (S := φ ⁻¹' M.Φ) (T := M.Φ)
      (fun w hw => Submodule.subset_span (by simpa using hw)) _ h2
    have e : φ.symm (m • φ x) = m • x := by rw [map_zsmul, AddEquiv.symm_apply_apply]
    rwa [e] at this
  have ha : dotChar I φ (M.cor (φ α.1)) α.1 = 2 := M.pairing_self _ hαΦ
  have hma : Set.MapsTo (fun x => x - dotChar I φ (M.cor (φ α.1)) x • α.1)
      (φ ⁻¹' M.Φ) (φ ⁻¹' M.Φ) := by
    intro x hx
    have : φ (x - dotChar I φ (M.cor (φ α.1)) x • α.1) = φ x - (φ x ⬝ᵥ M.cor (φ α.1)) • φ α.1 := by
      simp [map_zsmul]
    show φ _ ∈ M.Φ
    rw [this]
    exact M.refl_mem _ hαΦ _ hx
  exact (reductiveRootDatum_coroot_eq_of_mapsTo I hred hT (φ ⁻¹' M.Φ) hpre hspan
    (α := α.1) (a := dotChar I φ (M.cor (φ α.1))) hαΦ ha hma).symm

/-- The pairing of `reductiveRootDatum` is the model pairing. -/
theorem LatticeModel.reductiveRootDatum_pairing_eq_model (hΦ : φ '' rootSet I hT.isTorus = M.Φ)
    (α β : rootSet I hT.isTorus) :
    (reductiveRootDatum I hred hT).pairing α β = φ α.1 ⬝ᵥ M.cor (φ β.1) := by
  rw [reductiveRootDatum_pairing_eq_coroot_root, LatticeModel.reductiveRootDatum_coroot_eq_dot I hred hT M φ hΦ]
  rfl

/-- **Dynkin type from a model.**  If `φ : X(T) ≃ ℤ^n` carries the root set of `(G, T)` onto the root
set of a model `M` of type `t`, then `(G, T)` is of Dynkin type `t`. -/
theorem LatticeModel.isOfDynkinType_of_model (hΦ : φ '' rootSet I hT.isTorus = M.Φ) :
    IsOfDynkinType I hred hT t := by
  classical
  have : (reductiveRootDatum I hred hT).IsCrystallographic :=
    isCrystallographic_reductiveRootDatum I hred hT
  have : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  set P := reductiveRootDatum I hred hT with hP
  have hpre := LatticeModel.rootSet_eq_preimage_of_image_eq I hT M φ hΦ
  have hmem : ∀ i, φ.symm (M.simple i) ∈ rootSet I hT.isTorus := fun i => by
    rw [hpre]; show φ (φ.symm _) ∈ M.Φ
    rw [AddEquiv.apply_symm_apply]; exact M.simple_mem i
  let sIdx : Fin n → rootSet I hT.isTorus := fun i => ⟨φ.symm (M.simple i), hmem i⟩
  have hinj : Function.Injective sIdx := fun a b h => M.simple_li.injective
    (φ.symm.injective (congrArg Subtype.val h))
  have hφs : ∀ i, φ (sIdx i).1 = M.simple i := fun i => AddEquiv.apply_symm_apply φ _
  let s : Finset (rootSet I hT.isTorus) := Finset.univ.image sIdx
  have hscoe : (s : Set (rootSet I hT.isTorus)) = sIdx '' Set.univ := by simp [s]
  have hroot : ∀ α : rootSet I hT.isTorus, P.root α = α.1 := fun _ => rfl
  have hα : ∀ α : rootSet I hT.isTorus, φ α.1 ∈ M.Φ := fun α => by
    rw [← hΦ]; exact ⟨α.1, α.2, rfl⟩
  -- the four hypotheses of `mkOfPairwiseLEZero`
  have h₀ : LinearIndepOn ℤ P.root (s : Set (rootSet I hT.isTorus)) := by
    rw [hscoe]
    refine LinearIndepOn.image_of_comp sIdx P.root ?_
    have : LinearIndependent ℤ (P.root ∘ sIdx) :=
      M.simple_li.map' φ.symm.toIntLinearEquiv.toLinearMap (LinearEquiv.ker _)
    exact this.linearIndepOn_univ
  have h₁ : (s : Set (rootSet I hT.isTorus)).Pairwise fun i j => P.pairingIn ℤ i j ≤ 0 := by
    intro i hi j hj hij
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hi)
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hj)
    have hab : a ≠ b := fun h => hij (by rw [h])
    have h1 : P.pairingIn ℤ (sIdx a) (sIdx b) = P.pairing (sIdx a) (sIdx b) := by
      have := P.algebraMap_pairingIn ℤ (sIdx a) (sIdx b)
      simpa using this
    rw [h1, LatticeModel.reductiveRootDatum_pairing_eq_model I hred hT M φ hΦ, hφs, hφs]
    exact M.pairing_simple_le a b hab
  have h₂ : ∀ i, P.coroot i ∈ Submodule.span ℤ (P.coroot '' (s : Set (rootSet I hT.isTorus))) := by
    intro i
    rw [LatticeModel.reductiveRootDatum_coroot_eq_dot I hred hT M φ hΦ]
    refine dotChar_mem_span I φ ?_ _ (M.coroot_mem_span _ (hα i))
    rintro _ ⟨a, rfl⟩
    refine Submodule.subset_span ⟨sIdx a, by simp [s], ?_⟩
    rw [LatticeModel.reductiveRootDatum_coroot_eq_dot I hred hT M φ hΦ, hφs]
  have h₃ : ∀ i, P.root i ∈ Submodule.span ℤ (P.root '' (s : Set (rootSet I hT.isTorus))) := by
    intro i
    have := symm_mem_span I φ (T := Set.range M.simple)
      (S := P.root '' (s : Set (rootSet I hT.isTorus))) ?_ _ (M.mem_span_simple _ (hα i))
    · rwa [AddEquiv.symm_apply_apply, ← hroot] at this
    · rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span ⟨sIdx a, by simp [s], rfl⟩
  let b := RootPairing.Base.mkOfPairwiseLEZero P h₀ h₁ h₂ h₃
  have hb : b.support = s := RootPairing.Base.mkOfPairwiseLEZero_support P h₀ h₁ h₂ h₃
  let f : Fin n → b.support := fun a => ⟨sIdx a, by rw [hb]; simp [s]⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a c h => hinj (congrArg Subtype.val h), fun x => ?_⟩
    have hx : x.1 ∈ s := hb ▸ x.2
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hx
    exact ⟨a, Subtype.ext ha⟩
  refine ⟨b, M.e.trans (Equiv.ofBijective f hf), ?_⟩
  ext i j
  simp only [Matrix.submatrix_apply, Equiv.trans_apply, Equiv.ofBijective_apply]
  rw [← M.cartan i j]
  change P.pairingIn ℤ (sIdx (M.e i)) (sIdx (M.e j)) = _
  have h1 : P.pairingIn ℤ (sIdx (M.e i)) (sIdx (M.e j)) =
      P.pairing (sIdx (M.e i)) (sIdx (M.e j)) := by
    have := P.algebraMap_pairingIn ℤ (sIdx (M.e i)) (sIdx (M.e j))
    simpa using this
  rw [h1, LatticeModel.reductiveRootDatum_pairing_eq_model I hred hT M φ hΦ, hφs, hφs]

/-- **Simple connectedness from a model.**  Under the hypotheses of `LatticeModel.isOfDynkinType_of_model`, if
the model coroots span `ℤ^n` then `G` is simply connected. -/
theorem LatticeModel.isSimplyConnected_of_model (hΦ : φ '' rootSet I hT.isTorus = M.Φ)
    (hcor : Submodule.span ℤ (M.cor '' M.Φ) = ⊤) : IsSimplyConnected I hred hT := by
  unfold IsSimplyConnected
  rw [eq_top_iff]
  intro y _
  set w : Fin n → ℤ := fun i => y (φ.symm (eps i)) with hw
  have hy : y = dotChar I φ w := by
    refine AddMonoidHom.ext fun x => ?_
    have hx : x = φ.symm (∑ i, φ x i • eps i) := by rw [sum_smul_eps]; simp
    show y x = φ x ⬝ᵥ w
    calc y x = y (φ.symm (∑ i, φ x i • eps i)) := by rw [← hx]
      _ = ∑ i, φ x i * w i := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul, map_zsmul, smul_eq_mul]
      _ = φ x ⬝ᵥ w := rfl
  rw [hy]
  refine dotChar_mem_span I φ ?_ w (by rw [hcor]; trivial)
  rintro _ ⟨β, hβ, rfl⟩
  have hαmem : φ.symm β ∈ rootSet I hT.isTorus := by
    rw [LatticeModel.rootSet_eq_preimage_of_image_eq I hT M φ hΦ]
    show φ (φ.symm β) ∈ M.Φ
    rwa [AddEquiv.apply_symm_apply]
  have := LatticeModel.reductiveRootDatum_coroot_eq_dot I hred hT M φ hΦ ⟨φ.symm β, hαmem⟩
  simp only [AddEquiv.apply_symm_apply] at this
  rw [← this]
  exact Submodule.subset_span ⟨_, rfl⟩

end LatticeModel

/-- A classical model, as a lattice model with the coroots of `ClassicalRoots`. -/
def _root_.ClassicalRoots.Model.toLatticeModel (M : ClassicalRoots.Model n t) : LatticeModel n t where
  Φ := M.Φ
  cor := coroot
  simple := M.simple
  e := M.e
  refl_mem := M.refl_mem
  pairing_self := M.pairing_self
  span x := by
    refine ⟨2, two_ne_zero, ?_⟩
    rw [← sum_smul_eps x, Finset.smul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have := Submodule.smul_mem (Submodule.span ℤ M.Φ) (x i) (M.two_eps_mem i)
    convert this using 1
    module
  simple_mem := M.simple_mem
  simple_li := M.simple_li
  pairing_simple_le := M.pairing_simple_le
  mem_span_simple := M.mem_span_simple
  coroot_mem_span := M.coroot_mem_span
  cartan := M.cartan

variable (M : ClassicalRoots.Model n t) (φ : CharLattice k I ≃+ (Fin n → ℤ))

/-- If `φ` carries the root set onto the model, the root set is the preimage of the model. -/
lemma rootSet_eq_preimage_of_image_eq (hΦ : φ '' rootSet I hT.isTorus = M.Φ) :
    rootSet I hT.isTorus = φ ⁻¹' M.Φ :=
  LatticeModel.rootSet_eq_preimage_of_image_eq I hT M.toLatticeModel φ hΦ

/-- **The coroots of `reductiveRootDatum` are the model coroots.**  If an isomorphism
`φ : X(T) ≃ ℤ^n` carries the root set of `(G, T)` onto the root set of the classical model `M`, then
`α^∨(x) = φ x ⬝ coroot (φ α)`. -/
theorem reductiveRootDatum_coroot_eq_dot (hΦ : φ '' rootSet I hT.isTorus = M.Φ)
    (α : rootSet I hT.isTorus) :
    (reductiveRootDatum I hred hT).coroot α = dotChar I φ (coroot (φ α.1)) :=
  LatticeModel.reductiveRootDatum_coroot_eq_dot I hred hT M.toLatticeModel φ hΦ α

/-- The pairing of `reductiveRootDatum` is the model pairing. -/
theorem reductiveRootDatum_pairing_eq_model (hΦ : φ '' rootSet I hT.isTorus = M.Φ)
    (α β : rootSet I hT.isTorus) :
    (reductiveRootDatum I hred hT).pairing α β = pairing (φ α.1) (φ β.1) :=
  LatticeModel.reductiveRootDatum_pairing_eq_model I hred hT M.toLatticeModel φ hΦ α β

/-- **Dynkin type from a model.**  If `φ : X(T) ≃ ℤ^n` carries the root set of `(G, T)` onto the root
set of a classical model `M` of type `t`, then `(G, T)` is of Dynkin type `t`. -/
theorem isOfDynkinType_of_model (hΦ : φ '' rootSet I hT.isTorus = M.Φ) :
    IsOfDynkinType I hred hT t :=
  LatticeModel.isOfDynkinType_of_model I hred hT M.toLatticeModel φ hΦ

/-- **Simple connectedness from a model.**  Under the hypotheses of `isOfDynkinType_of_model`, if
the model coroots span `ℤ^n` then `G` is simply connected. -/
theorem isSimplyConnected_of_model (hΦ : φ '' rootSet I hT.isTorus = M.Φ)
    (hcor : Submodule.span ℤ (coroot '' M.Φ) = ⊤) : IsSimplyConnected I hred hT :=
  LatticeModel.isSimplyConnected_of_model I hred hT M.toLatticeModel φ hΦ hcor

/-- Type `B_n`: if `φ : X(T) ≃ ℤ^n` carries the root set onto `Φ_B`, then `(G, T)` has type `B_n`. -/
theorem isOfDynkinType_B_of_rootSet (hn : 1 ≤ n) (φ : CharLattice k I ≃+ (Fin n → ℤ))
    (hΦ : φ '' rootSet I hT.isTorus = (PhiB n : Set (Fin n → ℤ))) :
    IsOfDynkinType I hred hT (SimpleDynkinType.B n) :=
  isOfDynkinType_of_model I hred hT (Model.B n hn) φ hΦ

/-- Type `C_n`: if `φ` carries the root set onto `Φ_C`, then `(G, T)` has type `C_n` and `G` is
simply connected. -/
theorem isOfDynkinType_C_of_rootSet (hn : 1 ≤ n) (φ : CharLattice k I ≃+ (Fin n → ℤ))
    (hΦ : φ '' rootSet I hT.isTorus = (PhiC n : Set (Fin n → ℤ))) :
    IsOfDynkinType I hred hT (SimpleDynkinType.C n) :=
  isOfDynkinType_of_model I hred hT (Model.C n hn) φ hΦ

theorem isSimplyConnected_C_of_rootSet (hn : 1 ≤ n) (φ : CharLattice k I ≃+ (Fin n → ℤ))
    (hΦ : φ '' rootSet I hT.isTorus = (PhiC n : Set (Fin n → ℤ))) :
    IsSimplyConnected I hred hT :=
  isSimplyConnected_of_model I hred hT (Model.C n hn) φ hΦ span_coroot_PhiC

/-- Type `D_n` (`4 ≤ n`): if `φ` carries the root set onto `Φ_D`, then `(G, T)` has type `D_n`. -/
theorem isOfDynkinType_D_of_rootSet (hn : 4 ≤ n) (φ : CharLattice k I ≃+ (Fin n → ℤ))
    (hΦ : φ '' rootSet I hT.isTorus = (PhiD n : Set (Fin n → ℤ))) :
    IsOfDynkinType I hred hT (SimpleDynkinType.D n) :=
  isOfDynkinType_of_model I hred hT (Model.D n hn) φ hΦ

end Transfer

end GroupScheme
end AlgebraicGeometry
