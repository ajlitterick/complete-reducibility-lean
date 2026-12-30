import Papers.OnRelativeCompleteReducibility.Opposition.Overgroups
import Papers.OnRelativeCompleteReducibility.Parabolics.Centralizer

/-!
# Simultaneous weights for conjugation on the coordinate algebra

A finite family of functions homogeneous for two commuting cocharacters
tests their parabolics and those of their integral combinations. The tests
use the signs of weights on functions nonzero at the point in question.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

open CommutingCocharacters

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {c d e : Cocharacter k (Spec[k] A)} {a : A} {i j : ℤ}

/-- A coordinate function of weight i under conjugation by c. -/
def IsConjugationWeight (c : Cocharacter k (Spec[k] A)) (i : ℤ) (a : A) : Prop :=
  dynCoeff k c i a = a

theorem isConjugationWeight_dynCoeff (c : Cocharacter k (Spec[k] A)) (i : ℤ) (a : A) :
    IsConjugationWeight c i (dynCoeff k c i a) := by
  rw [IsConjugationWeight, dynCoeff_dynCoeff, ite_eq_left rfl]

theorem IsConjugationWeight.coeff (h : IsConjugationWeight c i a) (j : ℤ) :
    dynCoeff k c j a = if j = i then a else 0 := by
  unfold IsConjugationWeight at h
  simpa only [h] using dynCoeff_dynCoeff c j i a

theorem IsConjugationWeight.neg (h : IsConjugationWeight c i a) :
    IsConjugationWeight c.neg (-i) a := by
  rw [IsConjugationWeight, dynCoeff_neg, neg_neg]
  exact h

/-- Only the negative weight generators need vanish. -/
theorem mem_dynamicParabolic_iff_weights {S : Set A} (hS : Algebra.adjoin k S = ⊤)
    {w : A → ℤ} (h : ∀ a ∈ S, IsConjugationWeight c (w a) a)
    (g : WithConv (A →ₐ[k] k)) :
    Spec.mapMulEquiv g ∈ dynamicParabolic k A c ↔ ∀ a ∈ S, g.ofConv a ≠ 0 → 0 ≤ w a := by
  rw [mem_dynamicParabolic_mapMulEquiv_iff, mem_parSubgroup_iff]
  constructor
  · intro hg a ha hn
    by_contra! hw
    have h0 := hg a _ hw
    rw [show dynCoeff k c (w a) a = a from h a ha] at h0
    exact hn h0
  · intro hg
    apply cone_mem k (dynCoeff k c) (dynCoeff_add k c)
      (fun p hp r => by rw [dynCoeff_algebraMap, ite_eq_right hp])
      (mulMem_dynCoeff k c) {p | p < 0} (lt_irrefl (0 : ℤ))
      (fun p q => show p + q < 0 → p < 0 ∨ q < 0 from by omega)
      (RingHom.ker g.ofConv.toRingHom) S hS
    intro a ha p hp
    change g.ofConv (dynCoeff k c p a) = 0
    rw [(h a ha).coeff]
    split
    · subst p
      by_contra hn
      exact (hg a ha hn).not_gt hp
    · exact map_zero _

/-- A Levi is detected by vanishing of all nonzero weight generators. -/
theorem mem_dynamicLevi_iff_weights {S : Set A} (hS : Algebra.adjoin k S = ⊤)
    {w : A → ℤ} (h : ∀ a ∈ S, IsConjugationWeight c (w a) a)
    (g : WithConv (A →ₐ[k] k)) :
    Spec.mapMulEquiv g ∈ dynamicLevi k A c ↔ ∀ a ∈ S, g.ofConv a ≠ 0 → w a = 0 := by
  rw [← dynamicParabolic_inter_neg, Subgroup.mem_inf,
    mem_dynamicParabolic_iff_weights hS h,
    mem_dynamicParabolic_iff_weights hS (w := fun a => -w a) (fun a ha => (h a ha).neg)]
  exact ⟨fun H a ha hn => le_antisymm (neg_nonneg.mp (H.2 a ha hn)) (H.1 a ha hn),
    fun H => ⟨fun a ha hn => (H a ha hn).ge, fun a ha hn => neg_nonneg.mpr (H a ha hn).le⟩⟩

variable [IsAlgClosed k] [_root_.IsReduced A] [Algebra.FiniteType k A]

theorem IsConjugationWeight.conj (h : IsConjugationWeight c i a) (t : kˣ) :
    conjAlgEquiv (cocharEval (k := k) c t) a = (t : k) ^ i • a := by
  simpa only [show dynCoeff k c i a = a from h] using conjAlgEquiv_cocharEval_dynCoeff c t i a

theorem isConjugationWeight_of_conj
    (h : ∀ t : kˣ, conjAlgEquiv (cocharEval (k := k) c t) a = (t : k) ^ i • a) :
    IsConjugationWeight c i a := by
  have h0 (j : ℤ) (hj : j ≠ i) : dynCoeff k c j a = 0 := by
    by_contra hn
    apply hj
    refine eq_of_forall_zpow_eq (k := k) fun t => smul_left_injective k hn ?_
    dsimp only
    rw [← conjAlgEquiv_cocharEval_dynCoeff, ← dynCoeff_conjAlgEquiv (mem_leviSubgroup_cocharEval c t),
      h t, dynCoeff_smul]
  have hs := sum_dynSupport_dynCoeff c a
  rw [Finset.sum_eq_single i (fun j _ => h0 j) (fun h' => dynCoeff_eq_zero_of_notMem h')] at hs
  exact hs

theorem IsConjugationWeight.component (h : IsConjugationWeight c i a)
    (hc : CocharFactorsThrough (dynamicLeviIdeal k A d) c) (j : ℤ) :
    IsConjugationWeight c i (dynCoeff k d j a) := by
  apply isConjugationWeight_of_conj
  intro t
  have ht := (killsIdeal_levi_iff k _).mp ((cocharFactorsThrough_iff_forall_cocharEval _ c).mp hc t)
  rw [← dynCoeff_conjAlgEquiv ht, h.conj, dynCoeff_smul]

/-- The coordinate ring has simultaneous homogeneous generators for two commuting cocharacters.
No choice of a faithful matrix representation is needed. -/
theorem exists_joint_generators (hd : CocharFactorsThrough (dynamicLeviIdeal k A c) d) :
    ∃ (S : Finset A) (w v : A → ℤ), Algebra.adjoin k (S : Set A) = ⊤ ∧
      (∀ a ∈ S, IsConjugationWeight c (w a) a) ∧ ∀ a ∈ S, IsConjugationWeight d (v a) a := by
  classical
  obtain ⟨B, hB⟩ := Algebra.FiniteType.out (R := k) (A := A)
  let part (b : A) (i j : ℤ) := dynCoeff k d j (dynCoeff k c i b)
  let S := B.biUnion fun b => (dynSupport c b).biUnion fun i =>
    (dynSupport d (dynCoeff k c i b)).image (part b i)
  have hS : Algebra.adjoin k (S : Set A) = ⊤ := by
    apply top_unique
    rw [← hB]
    apply Algebra.adjoin_le
    intro b hb
    rw [← sum_dynSupport_dynCoeff c b]
    refine Subalgebra.sum_mem _ fun i hi => ?_
    rw [← sum_dynSupport_dynCoeff d (dynCoeff k c i b)]
    refine Subalgebra.sum_mem _ fun j hj => Algebra.subset_adjoin ?_
    exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_biUnion.mpr
      ⟨i, hi, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩⟩
  have hh : ∀ a ∈ S, ∃ i j, IsConjugationWeight c i a ∧ IsConjugationWeight d j a := by
    intro a ha
    obtain ⟨b, -, h⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨i, -, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
    exact ⟨i, j, (isConjugationWeight_dynCoeff c i b).component hd.levi_symm j,
      isConjugationWeight_dynCoeff d j _⟩
  choose! w v hw hv using hh
  exact ⟨S, w, v, hS, hw, hv⟩

/-- A simultaneous weight is linear on integral combinations. -/
theorem IsConjugationWeight.combine (hc : IsConjugationWeight c i a)
    (hd : IsConjugationWeight d j a) {m n : ℤ}
    (he : ∀ t : kˣ, cocharEval (k := k) e t =
      cocharEval (k := k) c (t ^ m) * cocharEval (k := k) d (t ^ n)) :
    IsConjugationWeight e (m * i + n * j) a := by
  apply isConjugationWeight_of_conj
  intro t
  rw [he, conjAlgEquiv_mul_eq_trans, AlgEquiv.trans_apply, hc.conj, map_smul, hd.conj,
    smul_smul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, ← zpow_mul,
    ← zpow_mul, zpow_add₀ t.ne_zero]

section Combinations

variable {R : Type u} [CommRing R] {B : Type u} [CommRing B] [HopfAlgebra R B]

/-- Integer scaling in the cocharacter group of a commutative subgroup
amounts to precomposing by the corresponding power map on units. -/
theorem evalPoints_zsmul (T : ClosedSubgroupScheme (Spec[R] B)) [IsCommMonObj T.carrier]
    (b : Cocharacter R T.carrier) (m : ℤ) (S : Type u) [CommRing S] [Algebra R S] (t : Sˣ) :
    Cocharacter.evalPoints R (m • b) S t = Cocharacter.evalPoints R b S (t ^ m) := by
  let f : Cocharacter R T.carrier →+ Additive (Points T.carrier (Spec[R] S)) :=
    { toFun := fun b => Additive.ofMul (Cocharacter.evalPoints R b S t)
      map_zero' := evalPoints_zero T S t
      map_add' := fun b d => evalPoints_add T b d S t }
  rw [map_zpow]
  exact map_zsmul f m b

omit [_root_.IsReduced A] [Algebra.FiniteType k A] in
/-- Commuting cocharacters from K permit all integral combinations in G,
and the resulting cocharacter again comes from K. -/
theorem exists_relative_cocharacter_combination {K : ClosedSubgroupScheme (Spec[k] A)}
    (b f : Cocharacter k K.carrier)
    (hf : CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k b)) (K.cocharacter k f))
    (m n : ℤ) :
    ∃ u : Cocharacter k K.carrier,
      CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k b)) (K.cocharacter k u) ∧
      ∀ t : kˣ, cocharEval (k := k) (K.cocharacter k u) t =
        cocharEval (k := k) (K.cocharacter k b) (t ^ m) *
        cocharEval (k := k) (K.cocharacter k f) (t ^ n) := by
  have hcomm := (cocharFactorsThrough_iff_forall_cocharEval _ _).mp hf
  obtain ⟨T, hT, b', f', hb', hf'⟩ := BMR.exists_commutative_subgroup_of_cocharEval_commute
    (K.cocharacter k b) (K.cocharacter k f)
    (fun s t => (killsIdeal_dynamicLeviIdeal_iff_commute _ _).mp (hcomm t) s)
  let u := T.cocharacter k (m • b' + n • f')
  have hu (t : kˣ) : cocharEval (k := k) u t =
      cocharEval (k := k) (K.cocharacter k b) (t ^ m) *
      cocharEval (k := k) (K.cocharacter k f) (t ^ n) := by
    rw [← hb', ← hf']
    simp only [u, ← BMR.cEval_eq_cocharEval, cEval, MonoidHom.coe_comp,
      Function.comp_apply, evalPoints_cocharacter, evalPoints_add, evalPoints_zsmul,
      map_mul]
  obtain ⟨v, hv⟩ := K.exists_cocharacter_of_eval_mem u (fun t => by
    rw [hu, map_mul]
    exact mul_mem (mapMulEquiv_cocharEval_mem _ _ _) (mapMulEquiv_cocharEval_mem _ _ _))
  refine ⟨v, ?_⟩
  rw [hv]
  refine ⟨(cocharFactorsThrough_iff_forall_cocharEval _ _).mpr fun t => ?_, hu⟩
  rw [hu, killsIdeal_levi_iff]
  exact mul_mem (mem_leviSubgroup_cocharEval _ _) ((killsIdeal_levi_iff k _).mp (hcomm _))

end Combinations

end AlgebraicGeometry.GroupScheme
