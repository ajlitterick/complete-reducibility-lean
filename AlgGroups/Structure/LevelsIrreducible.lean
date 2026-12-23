import AlgGroups.Structure.Lie.SubtorusWeights
import AlgGroups.Structure.LeviParabolic
import AlgGroups.Structure.LeviNormalizer
import AlgGroups.Structure.RootDatumBridge
import AlgGroups.Structure.RootSubgroups.WeylAction

/-!
# Irreducibility of the levels of a maximal parabolic subgroup (simply laced case)

Let `G = Spec A` be a connected reductive group over an algebraically closed field `k`, with maximal torus `T = Spec (A ⧸ I)`.
Let `c` be a cocharacter of `T`, let `L = L_G(c)` be its centraliser and let `Lie(G)_n` be the weight space of `c` on `Lie G` for
the weight `n ≠ 0`. This is an `L`-module, the sum of the root spaces for the roots `β` with `⟨β, c⟩ = n`.

Suppose that the root system is simply laced, that is, `⟨α, β^∨⟩ = ⟨β, α^∨⟩` for all roots `α`, `β`. If any two roots of level `n`
differ by an integral combination of roots of `L`, then the Weyl group of `L` is transitive on the roots of level `n` and
`Lie(G)_n` is an irreducible `L`-module, in every characteristic. The condition holds for all `n ≠ 0` when `L` is a Levi subgroup
of a maximal parabolic subgroup. It cannot be omitted: if `L = T` then `Lie(G)_n` is irreducible only if there is at most one root
of level `n`.

This is the simply laced case of Azad, Barry and Seitz, *On the structure of parabolic subgroups*, Comm. Algebra 18 (1990),
Theorem 2. The proof here is elementary.

## Main results

* `RootPairing.induction_on_level`: the statement on root systems: a property of roots of level `n` which is stable under the
  reflections in the roots of level `0` passes from `β` to `β'` if `β - β'` is a sum of roots of level `0`.
* `torusWeightProj_mem_of_stable`: a `T(k)`-stable subspace of `Lie G` contains the weight components of its elements.
* `dynWeightSpace_eq_span_rootDer`: `Lie(G)_n` is spanned by the root vectors of level `n`, for `n ≠ 0`.
* `eq_bot_or_eq_dynWeightSpace`: irreducibility of `Lie(G)_n` under the condition above.
* `eq_bot_or_eq_dynWeightSpace_of_base`: irreducibility of `Lie(G)_n` for a maximal parabolic subgroup.
-/

open CategoryTheory AlgebraicGeometry

universe u

/-! ### Simply laced root systems -/

namespace RootPairing

variable {Φ M N : Type*} [Finite Φ] [AddCommGroup M] [AddCommGroup N] (P : RootPairing Φ ℤ M N)
  [Module.IsTorsionFree ℤ M]

/-- If the Cartan integers are symmetric, then `⟨α, β^∨⟩ ≤ 1` for distinct roots `α`, `β`. -/
theorem pairing_le_one_of_symm (hs : ∀ i j, P.pairing i j = P.pairing j i) {i j : Φ} (h1 : i ≠ j) :
    P.pairing i j ≤ 1 := by
  have h := P.coxeterWeightIn_mem_set_of_isCrystallographic i j
  have e1 : P.pairingIn ℤ i j = P.pairing i j := by simpa using P.algebraMap_pairingIn ℤ i j
  have e2 : P.pairingIn ℤ j i = P.pairing j i := by simpa using P.algebraMap_pairingIn ℤ j i
  have h2 := P.pairingIn_two_two_iff ℤ i j
  rw [e1, e2, ← hs i j] at h2
  rw [coxeterWeightIn, e1, e2, ← hs i j] at h
  have h3 : P.pairing i j ≠ 2 := fun h => h1 (h2.1 ⟨h, h⟩)
  by_contra hc
  have : 3 ≤ P.pairing i j := by omega
  have h4 : 9 ≤ P.pairing i j * P.pairing i j := by nlinarith
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  omega

/-- If the Cartan integers are symmetric, then `-1 ≤ ⟨α, β^∨⟩` for roots `α ≠ -β`. -/
theorem neg_one_le_pairing_of_symm (hs : ∀ i j, P.pairing i j = P.pairing j i) {i j : Φ} (h1 : P.root i ≠ -P.root j) :
    -1 ≤ P.pairing i j := by
  have h2 : i ≠ P.reflectionPerm j j := fun h => h1 (by rw [h, P.root_reflectionPerm, P.reflection_apply_self])
  have h3 := P.pairing_le_one_of_symm hs h2
  rw [P.pairing_reflectionPerm_self_right] at h3
  omega

/-- **Transitivity on a level.** Let the Cartan integers be symmetric and let `y` be an additive function on the lattice. Let `p`
be a property of roots which is stable, on the roots with `y = n ≠ 0`, under the reflections in the roots with `y = 0`. If
`y(β) = n` and `β - β'` is the sum of a list of roots with `y = 0`, then `p β` implies `p β'`. -/
theorem induction_on_level_list (hs : ∀ i j, P.pairing i j = P.pairing j i) (y : M →+ ℤ) {n : ℤ} (hn : n ≠ 0) (p : Φ → Prop)
    (hp : ∀ a b, y (P.root a) = 0 → y (P.root b) = n → p b → p (P.reflectionPerm a b)) (β' : Φ) (hβ' : y (P.root β') = n) :
    ∀ (r : ℕ) (l : List Φ), l.length = r → (∀ a ∈ l, y (P.root a) = 0) → ∀ β, P.root β = P.root β' + (l.map P.root).sum →
      p β → p β' := by
  classical
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro l hl hl0 β hβ hpβ
  cases l with
  | nil => rwa [← P.root.injective (show P.root β = P.root β' by simpa using hβ)]
  | cons a l =>
    have ha0 := hl0 a (by simp)
    have hrefl : ∀ b, P.root (P.reflectionPerm a b) = P.root b - P.pairing b a • P.root a := fun b => by
      rw [P.root_reflectionPerm, P.reflection_apply_root]
    simp only [List.length_cons] at hl
    simp only [List.map_cons, List.sum_cons] at hβ
    by_cases hneg : ∃ b ∈ l, P.pairing b a < 0
    · obtain ⟨b, hb, hba⟩ := hneg
      have hb0 := hl0 b (by simp [hb])
      have hsum : (l.map P.root).sum = P.root b + ((l.erase b).map P.root).sum := by
        rw [← List.sum_cons, ← List.map_cons]
        exact ((List.perm_cons_erase hb).map _).sum_eq
      have hlen := List.length_erase_add_one hb
      by_cases hab : P.root b = -P.root a
      · refine ih (l.erase b).length (by omega) _ rfl (fun x hx => hl0 x (by simp [List.mem_of_mem_erase hx])) β ?_ hpβ
        rw [hβ, hsum, hab]; abel
      · have h1 := P.neg_one_le_pairing_of_symm hs hab
        have h2 : P.pairing b a = -1 := by omega
        have h3 : P.root (P.reflectionPerm a b) = P.root b + P.root a := by rw [hrefl, h2]; simp
        refine ih (P.reflectionPerm a b :: l.erase b).length (by simp only [List.length_cons]; omega) _ rfl ?_ β ?_ hpβ
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · rw [h3, map_add, hb0, ha0, add_zero]
          · exact hl0 x (by simp [List.mem_of_mem_erase hx])
        · rw [List.map_cons, List.sum_cons, h3, hβ, hsum]; abel
    · push Not at hneg
      have hl0' : ∀ x ∈ l, y (P.root x) = 0 := fun x hx => hl0 x (by simp [hx])
      have hsum0 : ∀ l' : List Φ, (∀ x ∈ l', y (P.root x) = 0) → y (l'.map P.root).sum = 0 := by
        intro l' h
        induction l' with
        | nil => simp
        | cons x l' ih' => simp [h x (by simp), ih' fun z hz => h z (by simp [hz])]
      have hpos : ∀ l' : List Φ, (∀ x ∈ l', 0 ≤ P.pairing x a) → 0 ≤ P.toLinearMap (l'.map P.root).sum (P.coroot a) := by
        intro l' h
        induction l' with
        | nil => simp
        | cons x l' ih' =>
          rw [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply, P.root_coroot_eq_pairing]
          exact add_nonneg (h x (by simp)) (ih' fun z hz => h z (by simp [hz]))
      have hyβ : y (P.root β) = n := by rw [hβ, map_add, map_add, ha0, hsum0 l hl0', hβ']; simp
      have h1 : P.pairing β a = P.pairing β' a + (2 + P.toLinearMap (l.map P.root).sum (P.coroot a)) := by
        have := congrArg (fun x => P.toLinearMap x (P.coroot a)) hβ
        simpa only [map_add, LinearMap.add_apply, P.root_coroot_eq_pairing, P.pairing_same] using this
      have h2 := hpos l hneg
      have h3 := P.pairing_le_one_of_symm hs (i := β) (j := a) (by rintro rfl; exact hn (hyβ.symm.trans ha0))
      have h4 := P.neg_one_le_pairing_of_symm hs (i := β') (j := a) (fun h => hn (by rw [← hβ', h, map_neg, ha0, neg_zero]))
      refine ih l.length (by omega) l rfl hl0' (P.reflectionPerm a β) ?_ (hp a β ha0 hyβ hpβ)
      rw [hrefl, show P.pairing β a = 1 by omega, hβ]; simp only [one_smul]; abel

/-- **Transitivity on a level**, with the condition on `β - β'` stated in terms of the subgroup generated by the roots with
`y = 0`. -/
theorem induction_on_level (hs : ∀ i j, P.pairing i j = P.pairing j i) (y : M →+ ℤ) {n : ℤ} (hn : n ≠ 0) (p : Φ → Prop)
    (hp : ∀ a b, y (P.root a) = 0 → y (P.root b) = n → p b → p (P.reflectionPerm a b)) {β β' : Φ} (hβ' : y (P.root β') = n)
    (hd : P.root β - P.root β' ∈ AddSubgroup.closure {x | ∃ a, P.root a = x ∧ y x = 0}) (hβ : p β) : p β' := by
  have key : ∀ x ∈ AddSubgroup.closure {x | ∃ a, P.root a = x ∧ y x = 0},
      ∃ l : List Φ, (∀ a ∈ l, y (P.root a) = 0) ∧ x = (l.map P.root).sum := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨a, rfl, h⟩ := hx; exact ⟨[a], by simpa using h, by simp⟩
    | zero => exact ⟨[], by simp, by simp⟩
    | add x z _ _ hx hz =>
      obtain ⟨l, h1, h2⟩ := hx; obtain ⟨l', h1', h2'⟩ := hz
      refine ⟨l ++ l', fun a ha => ?_, by simp [h2, h2']⟩
      rcases List.mem_append.1 ha with h | h
      exacts [h1 a h, h1' a h]
    | neg x hx' hx =>
      obtain ⟨l, h1, rfl⟩ := hx
      clear hx'
      have hr : ∀ a, P.root (P.reflectionPerm a a) = -P.root a := fun a => by
        rw [P.root_reflectionPerm, P.reflection_apply_self]
      refine ⟨l.map fun a => P.reflectionPerm a a, fun a ha => ?_, ?_⟩
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        rw [hr, map_neg, h1 b hb, neg_zero]
      · clear h1
        induction l with
        | nil => simp
        | cons b l ih => simp only [List.map_cons, List.sum_cons, hr, neg_add] at ih ⊢; rw [ih]
  obtain ⟨l, h1, h2⟩ := key _ hd
  exact P.induction_on_level_list hs y hn p hp β' hβ' l.length l rfl h1 β (by rw [← h2]; abel) hβ

omit [Finite Φ] [Module.IsTorsionFree ℤ M] in
/-- If `y` vanishes on all simple roots but `α_j`, and not on `α_j`, then two roots with the same value of `y` differ by an
integral combination of roots with `y = 0`. -/
theorem sub_mem_closure_of_base (Δ : P.Base) (j : Φ) (y : M →+ ℤ) (hj : y (P.root j) ≠ 0)
    (hl : ∀ l ∈ Δ.support, l ≠ j → y (P.root l) = 0) {β β' : Φ} (h : y (P.root β) = y (P.root β')) :
    P.root β - P.root β' ∈ AddSubgroup.closure {x | ∃ a, P.root a = x ∧ y x = 0} := by
  set C := AddSubgroup.closure {x | ∃ a, P.root a = x ∧ y x = 0} with hC
  have hC0 : ∀ x ∈ C, y x = 0 := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => exact hx.choose_spec.2
    | zero => simp
    | add x z _ _ hx hz => rw [map_add, hx, hz, add_zero]
    | neg x _ hx => rw [map_neg, hx, neg_zero]
  have h1 : ∀ x ∈ AddSubmonoid.closure (P.root '' Δ.support), ∃ m : ℤ, x - m • P.root j ∈ C := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨l, hl', rfl⟩ := hx
      by_cases hlj : l = j
      · exact ⟨1, by rw [hlj, one_smul, sub_self]; exact C.zero_mem⟩
      · exact ⟨0, by rw [zero_smul, sub_zero]; exact AddSubgroup.subset_closure ⟨l, rfl, hl l hl' hlj⟩⟩
    | zero => exact ⟨0, by simp⟩
    | add x z _ _ hx hz =>
      obtain ⟨m, hm⟩ := hx; obtain ⟨m', hm'⟩ := hz
      exact ⟨m + m', by convert C.add_mem hm hm' using 1; rw [add_smul]; abel⟩
  have h2 : ∀ γ, ∃ m : ℤ, P.root γ - m • P.root j ∈ C := by
    intro γ
    rcases Δ.root_mem_or_neg_mem γ with h | h
    · exact h1 _ h
    · obtain ⟨m, hm⟩ := h1 _ h
      exact ⟨-m, by convert C.neg_mem hm using 1; rw [neg_smul]; abel⟩
  obtain ⟨m, hm⟩ := h2 β
  obtain ⟨m', hm'⟩ := h2 β'
  have e1 := hC0 _ hm
  have e2 := hC0 _ hm'
  rw [map_sub, map_zsmul, smul_eq_mul, sub_eq_zero] at e1 e2
  have e3 : m = m' := mul_right_cancel₀ hj (by rw [← e1, ← e2, h])
  subst e3
  convert C.sub_mem hm hm' using 1
  abel

end RootPairing

/-! ### Levels of a cocharacter -/

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

omit [Algebra.FiniteType k A] in
/-- Distinct characters of a torus `T` are separated by a point of `T(k)`. -/
theorem exists_torusPtChar_ne [IsDomain A] (I : Ideal A) [I.IsHopfIdeal k] (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    {α β : CharLattice k I} (h : α ≠ β) :
    ∃ (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0),
      torusPtChar I t ht (Multiplicative.ofAdd α) ≠ torusPtChar I t ht (Multiplicative.ofAdd β) := by
  classical
  have _ : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  obtain ⟨t, ht, hts⟩ := exists_torusPtChar_eq I hT (sub_ne_zero.2 h) (Units.mk0 x hx.1)
  refine ⟨t, ht, fun he => hx.2 ?_⟩
  set f := torusPtChar I t ht
  have h1 : f (Multiplicative.ofAdd α) = x * f (Multiplicative.ofAdd β) := by
    rw [show x = f (Multiplicative.ofAdd (α - β)) from hts.symm, ← map_mul, ← ofAdd_add, sub_add_cancel]
  have h2 : f (Multiplicative.ofAdd β) ≠ 0 := by
    have : f (Multiplicative.ofAdd β) * f (Multiplicative.ofAdd β)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    exact left_ne_zero_of_mul_eq_one this
  exact mul_right_cancel₀ h2 (by rw [← h1, he, one_mul])

/-- If a subspace of `Lie G` is stable under `T(k)`, it contains the terms of any sum of weight vectors in it. -/
theorem mem_of_sum_mem_of_stable [IsDomain A] (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) (W : Submodule k (PointDerivation k A))
    (hW : ∀ t : WithConv (A →ₐ[k] k), KillsIdeal k A I t → ∀ x ∈ W, Ad t x ∈ W) (S : Finset (CharLattice k I)) :
    ∀ x : CharLattice k I → PointDerivation k A, (∀ α ∈ S, x α ∈ pdWeightSpace I hT α) → ∑ α ∈ S, x α ∈ W →
      ∀ α ∈ S, x α ∈ W := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert γ S hγ ih =>
    intro x hx hsum
    have h1 : ∀ α ∈ S, x α ∈ W := by
      intro α hα
      obtain ⟨t, ht, hne⟩ := exists_torusPtChar_ne I hT (show α ≠ γ by rintro rfl; exact hγ hα)
      set f := torusPtChar I t ht with hf
      have h2 : ∑ β ∈ S, (f (Multiplicative.ofAdd β) - f (Multiplicative.ofAdd γ)) • x β ∈ W := by
        have h3 := W.sub_mem (hW t ht _ hsum) (W.smul_mem (f (Multiplicative.ofAdd γ)) hsum)
        convert h3 using 1
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hγ,
          Ad_of_mem_pdWeightSpace I hT t ht (hx γ (Finset.mem_insert_self _ _)), sub_self, zero_add]
        refine Finset.sum_congr rfl fun β hβ => ?_
        rw [Ad_of_mem_pdWeightSpace I hT t ht (hx β (Finset.mem_insert_of_mem hβ)), sub_smul]
      have h4 := ih (fun β => (f (Multiplicative.ofAdd β) - f (Multiplicative.ofAdd γ)) • x β)
        (fun β hβ => Submodule.smul_mem _ _ (hx β (Finset.mem_insert_of_mem hβ))) h2 α hα
      exact (W.smul_mem_iff (sub_ne_zero.2 hne)).1 h4
    intro α hα
    rcases Finset.mem_insert.1 hα with rfl | hα
    · rw [Finset.sum_insert hγ] at hsum
      exact (W.add_mem_iff_left (W.sum_mem h1)).1 hsum
    · exact h1 α hα

/-- **A `T(k)`-stable subspace of `Lie G` contains the weight components of its elements.** -/
theorem torusWeightProj_mem_of_stable [IsDomain A] (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) (W : Submodule k (PointDerivation k A))
    (hW : ∀ t : WithConv (A →ₐ[k] k), KillsIdeal k A I t → ∀ x ∈ W, Ad t x ∈ W) {x : PointDerivation k A} (hx : x ∈ W)
    (α : CharLattice k I) : torusWeightProj I hT α x ∈ W := by
  obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I hT
  by_cases hα : α ∈ S
  · exact mem_of_sum_mem_of_stable I hT W hW S (fun α => torusWeightProj I hT α x)
      (fun α _ => torusWeightProj_mem_pdWeightSpace I hT α x) (by rwa [torusWeightProj_sum I hT hS]) α hα
  · rw [hS x α hα]; exact W.zero_mem

variable [IsDomain A] (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
  (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)

/-- For `n ≠ 0`, the `n`-weight space of the cocharacter `c` of `T` on `Lie G` is spanned by the root vectors for the roots `β`
with `⟨β, c⟩ = n`. -/
theorem dynWeightSpace_eq_span_rootDer {n : ℤ} (hn : n ≠ 0) :
    dynWeightSpace c n = Submodule.span k (Set.range fun β : {β : rootSet I hT.isTorus // cocharLatticeOf I c hc β.1 = n} =>
      rootDer I hred hT β.1.2) := by
  apply le_antisymm
  · intro D hD
    rw [← (mem_dynWeightSpace_iff _ _ _).1 hD]
    clear hD
    have hD : D ∈ ⨆ α, pdWeightSpace I hT.isTorus α := by rw [iSup_pdWeightSpace]; trivial
    induction hD using Submodule.iSup_induction' with
    | mem α x hx =>
      rw [pdWeightProj_of_mem_dynWeightSpace (mem_dynWeightSpace_of_mem_pdWeightSpace I hT.isTorus c hc hx)]
      split_ifs with h
      · by_cases hx0 : x = 0
        · rw [hx0]; exact Submodule.zero_mem _
        · have hα : α ∈ rootSet I hT.isTorus := by
            refine ⟨?_, fun h' => hx0 (by rw [h'] at hx; exact (Submodule.mem_bot k).1 hx)⟩
            rintro rfl; apply hn; rw [h, map_zero]
          rw [pdWeightSpace_eq_span_rootDer I hred hT hα] at hx
          obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1 hx
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨⟨α, hα⟩, h.symm⟩, rfl⟩)
      · exact Submodule.zero_mem _
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · rw [Submodule.span_le]
    rintro _ ⟨β, rfl⟩
    have := mem_dynWeightSpace_of_mem_pdWeightSpace I hT.isTorus c hc (rootDer_mem_pdWeightSpace I hred hT β.1.2)
    rwa [β.2] at this

/-- If a subspace of `Lie G` is stable under `L(k)`, where `L` is the centraliser of the cocharacter `c` of `T`, and contains the
root space for `β`, then it contains the root space for `s_α(β)`, for each root `α` of `L`. -/
theorem pdWeightSpace_reflection_le (W : Submodule k (PointDerivation k A))
    (hW : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicLeviIdeal k A c) g → ∀ x ∈ W, Ad g x ∈ W)
    (α β : rootSet I hT.isTorus) (hα : cocharLatticeOf I c hc α.1 = 0) (hβ : pdWeightSpace I hT.isTorus β.1 ≤ W) :
    pdWeightSpace I hT.isTorus ((reductiveRootDatum I hred hT).reflectionPerm α β).1 ≤ W := by
  obtain ⟨-, hs⟩ := weylRootDatum_s_smul I hred hT α.2
  set s := (weylRootDatum I hred hT).s α.1
  have h1 : s ∈ leviWeyl k I (dynamicLeviIdeal k A c) := by
    rw [leviWeyl_dynamicLeviIdeal_eq_stab I hT.isTorus c hc]
    intro x
    rw [hs, map_sub, map_zsmul, hα, smul_zero, sub_zero]
  have h2 : ((reductiveRootDatum I hred hT).reflectionPerm α β).1 = s • β.1 := by
    rw [hs]
    exact (reductiveRootDatum I hred hT).root_reflectionPerm α β
  obtain ⟨g, hg, hgs⟩ := h1
  have hg' : KillsIdeal k A (dynamicLeviIdeal k A c) g.1 := (mem_killSubgroup_iff _ g.1).1 (Subgroup.mem_subgroupOf.1 hg)
  have h3 : (QuotientGroup.mk g : WeylGroup k I) = s := hgs
  rw [h2, ← h3, ← map_Ad_pdWeightSpace_smul I hred hT β.2 g, Submodule.map_le_iff_le_comap]
  exact fun x hx => hW g.1 hg' x (hβ hx)

/-- **Irreducibility of a level, simply laced case.** Let `G` be a connected reductive group with maximal torus `T` and simply
laced root system, let `c` be a cocharacter of `T` with centraliser `L`, and let `n ≠ 0`. Suppose that any two roots `β`, `β'` with
`⟨β, c⟩ = ⟨β', c⟩ = n` differ by an integral combination of roots of `L`. Then each `L(k)`-stable subspace of the `n`-weight space
of `c` on `Lie G` is zero or the whole weight space. -/
theorem eq_bot_or_eq_dynWeightSpace
    (hs : ∀ α β, (reductiveRootDatum I hred hT).pairing α β = (reductiveRootDatum I hred hT).pairing β α) {n : ℤ} (hn : n ≠ 0)
    (hd : ∀ β ∈ rootSet I hT.isTorus, ∀ β' ∈ rootSet I hT.isTorus, cocharLatticeOf I c hc β = n → cocharLatticeOf I c hc β' = n →
      β - β' ∈ AddSubgroup.closure {α | α ∈ rootSet I hT.isTorus ∧ cocharLatticeOf I c hc α = 0})
    (W : Submodule k (PointDerivation k A)) (hWle : W ≤ dynWeightSpace c n)
    (hW : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicLeviIdeal k A c) g → ∀ x ∈ W, Ad g x ∈ W) :
    W = ⊥ ∨ W = dynWeightSpace c n := by
  have := finite_rootSet_subtype I hT
  let _ : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  let _ : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  refine or_iff_not_imp_left.2 fun h0 => le_antisymm hWle ?_
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hWT : ∀ t : WithConv (A →ₐ[k] k), KillsIdeal k A I t → ∀ x ∈ W, Ad t x ∈ W := fun t ht =>
    hW t fun a ha => ht a (dynamicLeviIdeal_le_of_cocharFactorsThrough hT.toIsTorusIdeal hc ha)
  -- some weight component of `x` is nonzero, and it is a root vector of level `n`
  obtain ⟨β, hβ⟩ : ∃ β, torusWeightProj I hT.isTorus β x ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (ext_torusWeightProj I hT.isTorus fun α => by rw [h α, map_zero])
  have hβW := torusWeightProj_mem_of_stable I hT.isTorus W hWT hx β
  have hβm := torusWeightProj_mem_pdWeightSpace I hT.isTorus β x
  have hβn : cocharLatticeOf I c hc β = n := by
    by_contra h
    have h1 := pdWeightProj_of_mem_dynWeightSpace (mem_dynWeightSpace_of_mem_pdWeightSpace I hT.isTorus c hc hβm) n
    rw [ite_eq_right (fun h' => h h'.symm), (mem_dynWeightSpace_iff _ _ _).1 (hWle hβW)] at h1
    exact hβ h1
  have hβr : β ∈ rootSet I hT.isTorus := by
    refine ⟨?_, fun h' => hβ (by rw [h'] at hβm; exact (Submodule.mem_bot k).1 hβm)⟩
    rintro rfl; exact hn (by rw [← hβn, map_zero])
  have hstart : pdWeightSpace I hT.isTorus β ≤ W := by
    rw [pdWeightSpace_eq_span_rootDer I hred hT hβr] at hβm ⊢
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 hβm
    rw [Submodule.span_singleton_le_iff_mem]
    have hz0 : z ≠ 0 := by rintro rfl; exact hβ (by rw [← hz, zero_smul])
    exact (W.smul_mem_iff hz0).1 (by rw [hz]; exact hβW)
  rw [dynWeightSpace_eq_span_rootDer I hred hT c hc hn, Submodule.span_le]
  rintro _ ⟨β', rfl⟩
  refine (reductiveRootDatum I hred hT).induction_on_level hs (cocharLatticeOf I c hc) hn
    (fun γ => pdWeightSpace I hT.isTorus γ.1 ≤ W) (fun a b ha _ hb => pdWeightSpace_reflection_le I hred hT c hc W hW a b ha hb)
    (β := ⟨β, hβr⟩) (β' := β'.1) β'.2 ?_ hstart (rootDer_mem_pdWeightSpace I hred hT β'.1.2)
  refine AddSubgroup.closure_mono ?_ (hd β hβr β'.1.1 β'.1.2 hβn β'.2)
  exact fun α hα => ⟨⟨α, hα.1⟩, rfl, hα.2⟩

/-- **The levels of a maximal parabolic subgroup are irreducible, simply laced case.** Let `G` be a connected reductive group with
maximal torus `T`, simply laced root system and base `Δ`, and let `α_j` be a simple root. Let `c` be a cocharacter of `T` which is
nonzero on `α_j` and zero on the other simple roots, and let `L` be its centraliser. If `n ≠ 0` then each `L(k)`-stable subspace of
the `n`-weight space of `c` on `Lie G` is zero or the whole weight space. (If `n` is not the value of `c` on a root then the weight
space is zero.) -/
theorem eq_bot_or_eq_dynWeightSpace_of_base
    (hs : ∀ α β, (reductiveRootDatum I hred hT).pairing α β = (reductiveRootDatum I hred hT).pairing β α)
    (Δ : (reductiveRootDatum I hred hT).Base) (j : rootSet I hT.isTorus) (hj : cocharLatticeOf I c hc j.1 ≠ 0)
    (hl : ∀ l ∈ Δ.support, l ≠ j → cocharLatticeOf I c hc l.1 = 0) {n : ℤ} (hn : n ≠ 0)
    (W : Submodule k (PointDerivation k A)) (hWle : W ≤ dynWeightSpace c n)
    (hW : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicLeviIdeal k A c) g → ∀ x ∈ W, Ad g x ∈ W) :
    W = ⊥ ∨ W = dynWeightSpace c n := by
  refine eq_bot_or_eq_dynWeightSpace I hred hT c hc hs hn (fun β hβ β' hβ' h h' => ?_) W hWle hW
  refine AddSubgroup.closure_mono ?_ ((reductiveRootDatum I hred hT).sub_mem_closure_of_base Δ j (cocharLatticeOf I c hc) hj hl
    (β := ⟨β, hβ⟩) (β' := ⟨β', hβ'⟩) (h.trans h'.symm))
  rintro _ ⟨a, rfl, ha⟩
  exact ⟨a.2, ha⟩

end GroupScheme
end AlgebraicGeometry
