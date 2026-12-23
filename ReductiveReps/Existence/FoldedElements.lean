/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Existence.DiagramAutomorphism
import ReductiveReps.Weights.RootOperators
import ReductiveReps.HighestWeight.Premet

/-!
# Fixed root elements of a diagram automorphism

Let `σ` be the diagram automorphism of the simply connected group `G` attached to `D`. The simple roots are partitioned into orbits by a map `q`, and distinct roots
in an orbit are assumed to be orthogonal (`IsFold`).

* `orbitProd`: products over an orbit of pairwise commuting elements; `IsFold.fixed_orbitProd`: they are fixed by `σ` if the factors are permuted by `σ`.
* `foldX`, `foldY`: the elements `∏ x_α(a)` and `∏ y_α(a)`, the product over an orbit.
* `foldN`: the product of the `n_α` over an orbit; `foldN_smul`: it acts on `X(T)` as `χ ↦ χ - ∑ ⟨χ, α^∨⟩ α`; `foldN_eq`: it is `foldX 1 * foldY (-1) * foldX 1`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme

theorem orbit_pairwise {ι κ Γ : Type*} [Fintype ι] [DecidableEq κ] [Monoid Γ] (q : ι → κ) (c : κ) (f : ι → Γ)
    (hf : ∀ i j, q i = q j → i ≠ j → Commute (f i) (f j)) :
    ((Finset.univ.filter fun i => q i = c : Finset ι) : Set ι).Pairwise (Function.onFun Commute f) := fun i hi j hj hij =>
  hf i j ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm) hij

/-- The product over the fibre of `q` at `c` of pairwise commuting elements. -/
noncomputable def orbitProd {ι κ Γ : Type*} [Fintype ι] [DecidableEq κ] [Monoid Γ] (q : ι → κ) (c : κ) (f : ι → Γ)
    (hf : ∀ i j, q i = q j → i ≠ j → Commute (f i) (f j)) : Γ :=
  (Finset.univ.filter fun i => q i = c).noncommProd f (orbit_pairwise q c f hf)

section OrbitProd

variable {ι κ Γ Γ' : Type*} [Fintype ι] [DecidableEq κ] [Group Γ] [Group Γ'] {q : ι → κ} {c : κ} {f g : ι → Γ}
  (hf : ∀ i j, q i = q j → i ≠ j → Commute (f i) (f j)) (hg : ∀ i j, q i = q j → i ≠ j → Commute (g i) (g j))

theorem map_orbitProd (φ : Γ →* Γ') (hf' : ∀ i j, q i = q j → i ≠ j → Commute (φ (f i)) (φ (f j))) :
    φ (orbitProd q c f hf) = orbitProd q c (fun i => φ (f i)) hf' := Finset.map_noncommProd _ _ _ φ

theorem orbitProd_congr (h : ∀ i, q i = c → f i = g i) : orbitProd q c f hf = orbitProd q c g hg :=
  Finset.noncommProd_congr rfl (fun i hi => h i (Finset.mem_filter.1 hi).2) _

/-- Reindexing by a permutation preserving the fibres. -/
theorem orbitProd_comp (e : ι ≃ ι) (he : ∀ i, q (e i) = q i) (hf' : ∀ i j, q i = q j → i ≠ j → Commute (f (e i)) (f (e j))) :
    orbitProd q c (fun i => f (e i)) hf' = orbitProd q c f hf := by
  classical
  have h : (Finset.univ.filter fun i => q i = c).val.map e = (Finset.univ.filter fun i => q i = c).val := by
    have h1 : (Finset.univ.filter fun i => q i = c).map e.toEmbedding = Finset.univ.filter fun i => q i = c := by
      ext j
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, hj⟩ => by rw [← hj]; exact (he i).trans hi, fun hj => ⟨e.symm j, by rw [← he, Equiv.apply_symm_apply, hj], e.apply_symm_apply j⟩⟩
    exact congrArg Finset.val h1
  have h2 : (Finset.univ.filter fun i => q i = c).val.map (fun i => f (e i)) = (Finset.univ.filter fun i => q i = c).val.map f := by
    exact (Multiset.map_map f e _).symm.trans (congrArg (Multiset.map f) h)
  unfold orbitProd Finset.noncommProd
  congr 1

theorem orbitProd_mul (hgf : ∀ i j, q i = q j → i ≠ j → Commute (g i) (f j)) (hfg : ∀ i j, q i = q j → i ≠ j → Commute (f i * g i) (f j * g j)) :
    orbitProd q c (fun i => f i * g i) hfg = orbitProd q c f hf * orbitProd q c g hg :=
  Finset.noncommProd_mul_distrib f g _ _ fun i hi j hj hij =>
    hgf i j ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm) hij

/-- Changing one factor. -/
theorem orbitProd_mul_inv [DecidableEq ι] (i : ι) (hi : q i = c) (h : ∀ j, q j = c → j ≠ i → f j = g j) :
    orbitProd q c f hf * (orbitProd q c g hg)⁻¹ = f i * (g i)⁻¹ := by
  have hm : i ∈ Finset.univ.filter fun i => q i = c := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
  have h1 := Finset.mul_noncommProd_erase _ hm f (orbit_pairwise q c f hf)
  have h2 := Finset.mul_noncommProd_erase _ hm g (orbit_pairwise q c g hg)
  have h3 := Finset.noncommProd_congr (s₁ := (Finset.univ.filter fun i => q i = c).erase i) rfl
    (fun j hj => h j (Finset.mem_filter.1 (Finset.mem_of_mem_erase hj)).2 (Finset.ne_of_mem_erase hj))
    ((orbit_pairwise q c f hf).mono fun j hj => Finset.mem_of_mem_erase hj)
  unfold orbitProd
  rw [← h1, ← h2, h3]
  group

theorem orbitProd_mem (K : Subgroup Γ) (h : ∀ i, q i = c → f i ∈ K) : orbitProd q c f hf ∈ K :=
  Finset.noncommProd_induction _ _ _ (· ∈ K) (fun _ _ => K.mul_mem) K.one_mem fun i hi => h i (Finset.mem_filter.1 hi).2

end OrbitProd

variable {k : Type u} [Field k] [IsAlgClosed k]
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hred hT).Base}

/-- The fibres of `q` are the orbits of `D` on the simple roots, and distinct roots in an orbit are orthogonal. -/
structure IsFold (D : BaseIso b b) {κ : Type*} (q : b.support → κ) : Prop where
  surj : Function.Surjective q
  q_e : ∀ i, q (D.e i) = q i
  trans : ∀ i j, q i = q j → ∃ n : ℕ, D.e^[n] i = j
  orth : ∀ i j, q i = q j → i ≠ j → (weylRootDatum I hred hT).coroot j.1.1 i.1.1 = 0

namespace IsFold

variable {D : BaseIso b b} {κ : Type*} {q : b.support → κ} (hq : IsFold D q) (P : Pinning b)
include hq

omit P in
theorem add_notMem {i j : b.support} (h : q i = q j) (hij : i ≠ j) : i.1.1 + j.1.1 ∉ rootSet I hT.isTorus := fun hmem => by
  have h1 := smul_mem_rootSet I hT.isTorus ((weylRootDatum I hred hT).s j.1.1) hmem
  rw [(weylRootDatum_s_smul I hred hT j.1.2).2, map_add, hq.orth i j h hij, (weylRootDatum_s_smul I hred hT j.1.2).1, zero_add] at h1
  refine sub_notMem_rootSet i.2 j.2 (fun h' => hij (Subtype.ext h')) one_pos one_pos ?_
  convert h1 using 1
  push_cast; module

omit P in
theorem commute_rootPt {i j : b.support} (h : q i = q j) (hij : i ≠ j) (r s : k) : Commute (rootPt I hred hT i.1.2 r) (rootPt I hred hT j.1.2 s) :=
  commute_rootPt_of_orthogonal I hred hT i.1.2 j.1.2 (hq.orth i j h hij) (hq.add_notMem h hij) r s

omit P in
theorem commute_rootPt_neg {i j : b.support} (h : q i = q j) (hij : i ≠ j) (r s : k) :
    Commute (rootPt I hred hT (neg_mem_rootSet I hred hT i.1.2) r) (rootPt I hred hT (neg_mem_rootSet I hred hT j.1.2) s) := by
  have hs : (weylRootDatum I hred hT).coroot (-j.1.1) = -(weylRootDatum I hred hT).coroot j.1.1 := AddMonoidHom.ext fun ν => coroot_neg_apply j.1.2 ν
  refine commute_rootPt_of_orthogonal I hred hT _ _ ?_ (fun hm => ?_) r s
  · rw [hs, AddMonoidHom.neg_apply, map_neg, hq.orth i j h hij]; simp
  · have h1 := neg_mem_rootSet I hred hT hm
    rw [← neg_add, neg_neg] at h1
    exact hq.add_notMem h hij h1

theorem comm_x (r s : b.support → k) (i j : b.support) (h : q i = q j) (hij : i ≠ j) : Commute (P.x i (r i)) (P.x j (s j)) := hq.commute_rootPt h hij _ _

theorem comm_y (r s : b.support → k) (i j : b.support) (h : q i = q j) (hij : i ≠ j) : Commute (P.y i (r i)) (P.y j (s j)) := hq.commute_rootPt_neg h hij _ _

omit hq in
theorem comm_xy (r s : b.support → k) (i j : b.support) (hij : i ≠ j) : Commute (P.x i (r i)) (P.y j (s j)) := P.comm i j _ _ hij

theorem comm_n (i j : b.support) (h : q i = q j) (hij : i ≠ j) : Commute (P.n i) (P.n j) := by
  have h1 := hq.comm_x P (fun _ => 1) (fun _ => 1) i j h hij
  have h2 := hq.comm_y P (fun _ => -1) (fun _ => -1) i j h hij
  have h3 := comm_xy P (fun _ => 1) (fun _ => -1) i j hij
  have h4 := (comm_xy P (fun _ => 1) (fun _ => -1) j i hij.symm).symm
  refine Subtype.ext ?_
  change (P.n i).1 * (P.n j).1 = (P.n j).1 * (P.n i).1
  rw [P.n_eq, P.n_eq]
  exact ((h1.mul_right h3).mul_right h1 |>.mul_left ((h4.mul_right h2).mul_right h4)).mul_left ((h1.mul_right h3).mul_right h1)

variable [DecidableEq κ]

/-- `∏ x_α(a_α)` over an orbit. -/
noncomputable def foldX (c : κ) (a : b.support → k) : WithConv (A →ₐ[k] k) := orbitProd q c (fun i => P.x i (a i)) (hq.comm_x P a a)

/-- `∏ y_α(a_α)` over an orbit. -/
noncomputable def foldY (c : κ) (a : b.support → k) : WithConv (A →ₐ[k] k) := orbitProd q c (fun i => P.y i (a i)) (hq.comm_y P a a)

/-- `∏ n_α` over an orbit. -/
noncomputable def foldN (c : κ) : normaliserPoints k I := orbitProd q c P.n (hq.comm_n P)

theorem foldN_eq (c : κ) : (hq.foldN P c).1 = hq.foldX P c (fun _ => 1) * hq.foldY P c (fun _ => -1) * hq.foldX P c (fun _ => 1) := by
  have h1 := hq.comm_x P (fun _ => 1) (fun _ => 1)
  have h2 := hq.comm_y P (fun _ => -1) (fun _ => -1)
  have h3 := comm_xy P (fun _ => 1) (fun _ => -1)
  have h12 : ∀ i j, q i = q j → i ≠ j → Commute (P.x i 1 * P.y i (-1)) (P.x j 1 * P.y j (-1)) := fun i j h hij =>
    ((h1 i j h hij).mul_right (h3 i j hij)).mul_left (((h3 j i hij.symm).symm).mul_right (h2 i j h hij))
  have h123 : ∀ i j, q i = q j → i ≠ j → Commute (P.x i 1 * P.y i (-1) * P.x i 1) (P.x j 1 * P.y j (-1) * P.x j 1) := fun i j h hij => by
    have := congrArg Subtype.val (hq.comm_n P i j h hij).eq
    change (P.n i).1 * (P.n j).1 = (P.n j).1 * (P.n i).1 at this
    rwa [P.n_eq, P.n_eq] at this
  change (normaliserPoints k I).subtype (orbitProd q c P.n (hq.comm_n P)) = _
  refine (map_orbitProd _ _ fun i j h hij => (hq.comm_n P i j h hij).map _).trans ?_
  refine (orbitProd_congr _ h123 fun i _ => P.n_eq i).trans ?_
  rw [orbitProd_mul h12 h1 (fun i j h hij => (h1 i j h hij).mul_right (h3 i j hij)) h123,
    orbitProd_mul h1 h2 (fun i j h hij => (h3 j i hij.symm).symm) h12]
  rfl

/-- The action on characters. -/
theorem foldN_smul (c : κ) (χ : CharLattice k I) : (QuotientGroup.mk (hq.foldN P c) : WeylGroup k I) • χ =
    χ - ∑ i ∈ Finset.univ.filter (fun i => q i = c), (weylRootDatum I hred hT).coroot i.1.1 χ • i.1.1 := by
  classical
  have key : ∀ (s : Finset b.support) (hs : ∀ i ∈ s, q i = c) (hc : (s : Set b.support).Pairwise fun i j => Commute (P.n i) (P.n j)),
      (QuotientGroup.mk (s.noncommProd P.n hc) : WeylGroup k I) • χ = χ - ∑ i ∈ s, (weylRootDatum I hred hT).coroot i.1.1 χ • i.1.1 := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _ _; rw [Finset.noncommProd_empty, Finset.sum_empty, sub_zero]; exact one_smul (WeylGroup k I) χ
    | insert a s ha ih =>
      intro hs hc
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Finset.sum_insert ha]
      change ((QuotientGroup.mk (P.n a) : WeylGroup k I) * QuotientGroup.mk _) • χ = _
      rw [mul_smul, ih (fun i hi => hs i (Finset.mem_insert_of_mem hi)),
        show (QuotientGroup.mk (P.n a) : WeylGroup k I) = (weylRootDatum I hred hT).s a.1.1 from P.mk_eq a, (weylRootDatum_s_smul I hred hT a.1.2).2]
      have h0 : (weylRootDatum I hred hT).coroot a.1.1 (∑ i ∈ s, (weylRootDatum I hred hT).coroot i.1.1 χ • i.1.1) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [map_zsmul, hq.orth i a ((hs i (Finset.mem_insert_of_mem hi)).trans (hs a (Finset.mem_insert_self _ _)).symm) fun h => ha (h ▸ hi), smul_zero]
      rw [map_sub, h0, sub_zero]
      abel
  exact key _ (fun i hi => (Finset.mem_filter.1 hi).2) (orbit_pairwise q c P.n (hq.comm_n P))

/-- Conjugation by a point of the torus. -/
theorem conj_foldX (c : κ) (a : b.support → k) {t : WithConv (A →ₐ[k] k)} (ht : ∀ a ∈ I, t.ofConv a = 0) :
    t * hq.foldX P c a * t⁻¹ = hq.foldX P c fun i => torusPtChar I t ht (Multiplicative.ofAdd i.1.1) * a i := by
  have h := map_orbitProd (q := q) (c := c) (hq.comm_x P a a) (MulAut.conj t).toMonoidHom fun i j h hij => (hq.comm_x P a a i j h hij).map _
  exact h.trans (orbitProd_congr _ _ fun i _ => P.conj_x ht i (a i))

theorem conj_foldY (c : κ) (a : b.support → k) {t : WithConv (A →ₐ[k] k)} (ht : ∀ a ∈ I, t.ofConv a = 0) :
    t * hq.foldY P c a * t⁻¹ = hq.foldY P c fun i => (torusPtChar I t ht (Multiplicative.ofAdd i.1.1))⁻¹ * a i := by
  have h := map_orbitProd (q := q) (c := c) (hq.comm_y P a a) (MulAut.conj t).toMonoidHom fun i j h hij => (hq.comm_y P a a i j h hij).map _
  exact h.trans (orbitProd_congr _ _ fun i _ => P.conj_y ht i (a i))

theorem foldX_add (c : κ) (a a' : b.support → k) : hq.foldX P c (a + a') = hq.foldX P c a * hq.foldX P c a' :=
  (orbitProd_congr _ (fun i j h hij => by
    have h1 := hq.comm_x P (a + a') (a + a') i j h hij
    simp only [Pi.add_apply, P.x_add] at h1
    exact h1) fun i _ => P.x_add i _ _).trans
    (orbitProd_mul _ _ (hq.comm_x P a' a) _)

theorem foldY_add (c : κ) (a a' : b.support → k) : hq.foldY P c (a + a') = hq.foldY P c a * hq.foldY P c a' :=
  (orbitProd_congr _ (fun i j h hij => by
    have h1 := hq.comm_y P (a + a') (a + a') i j h hij
    simp only [Pi.add_apply, P.y_add] at h1
    exact h1) fun i _ => P.y_add i _ _).trans
    (orbitProd_mul _ _ (hq.comm_y P a' a) _)

theorem foldX_fixed {σ : A →ₐc[k] A} (hσ : IsGraphAut P D σ) (c : κ) (a : k) : pointsPullHom σ k (hq.foldX P c fun _ => a) = hq.foldX P c fun _ => a := by
  refine (map_orbitProd _ (pointsPullHom σ k) fun i j h hij => (hq.comm_x P (fun _ => a) (fun _ => a) i j h hij).map _).trans ?_
  have h1 : ∀ i j, q i = q j → i ≠ j → Commute (P.x (D.e i) a) (P.x (D.e j) a) := fun i j h hij =>
    hq.comm_x P (fun _ => a) (fun _ => a) _ _ (by rw [hq.q_e, hq.q_e, h]) fun h' => hij (D.e.injective h')
  exact (orbitProd_congr _ h1 fun i _ => hσ.x i a).trans (orbitProd_comp (f := fun i => P.x i a) _ D.e hq.q_e h1)

theorem foldY_fixed {σ : A →ₐc[k] A} (hσ : IsGraphAut P D σ) (c : κ) (a : k) : pointsPullHom σ k (hq.foldY P c fun _ => a) = hq.foldY P c fun _ => a := by
  refine (map_orbitProd _ (pointsPullHom σ k) fun i j h hij => (hq.comm_y P (fun _ => a) (fun _ => a) i j h hij).map _).trans ?_
  have h1 : ∀ i j, q i = q j → i ≠ j → Commute (P.y (D.e i) a) (P.y (D.e j) a) := fun i j h hij =>
    hq.comm_y P (fun _ => a) (fun _ => a) _ _ (by rw [hq.q_e, hq.q_e, h]) fun h' => hij (D.e.injective h')
  exact (orbitProd_congr _ h1 fun i _ => hσ.y i a).trans (orbitProd_comp (f := fun i => P.y i a) _ D.e hq.q_e h1)

/-- Conjugation by `γ_α(s)` changes only the factor at `α`. -/
theorem commutator_foldX {c : κ} {i : b.support} (hi : q i = c) (s : kˣ) :
    cocharEval (k := k) (P.γ i) s * hq.foldX P c (fun _ => 1) * (cocharEval (k := k) (P.γ i) s)⁻¹ * (hq.foldX P c fun _ => 1)⁻¹ = P.x i ((s : k) ^ 2 - 1) := by
  classical
  rw [hq.conj_foldX P c _ (cocharEval_kills I (P.γ i) (P.hγ i) s)]
  refine (orbitProd_mul_inv _ _ i hi fun j hj hji => ?_).trans ?_
  · beta_reduce; rw [P.torusPtChar_γ, hq.orth j i (hj.trans hi.symm) hji, zpow_zero, one_mul]
  · beta_reduce; rw [P.torusPtChar_γ, (weylRootDatum_s_smul I hred hT i.1.2).1, mul_inv_eq_iff_eq_mul, ← P.x_add]
    congr 1; norm_cast; ring

theorem commutator_foldY {c : κ} {i : b.support} (hi : q i = c) (s : kˣ) :
    cocharEval (k := k) (P.γ i) s * hq.foldY P c (fun _ => 1) * (cocharEval (k := k) (P.γ i) s)⁻¹ * (hq.foldY P c fun _ => 1)⁻¹ =
      P.y i (((s : k) ^ 2)⁻¹ - 1) := by
  classical
  rw [hq.conj_foldY P c _ (cocharEval_kills I (P.γ i) (P.hγ i) s)]
  refine (orbitProd_mul_inv _ _ i hi fun j hj hji => ?_).trans ?_
  · beta_reduce; rw [P.torusPtChar_γ, hq.orth j i (hj.trans hi.symm) hji, zpow_zero, inv_one, one_mul]
  · beta_reduce; rw [P.torusPtChar_γ, (weylRootDatum_s_smul I hred hT i.1.2).1, mul_inv_eq_iff_eq_mul, ← P.y_add]
    congr 1; norm_cast; ring

end IsFold

end GroupScheme
end AlgebraicGeometry
