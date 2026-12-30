import AlgGroups.Structure.MatrixGroup.BlockShift
import Papers.OnRelativeCompleteReducibility.GL.Weights.WeightOrder
import Papers.OnRelativeCompleteReducibility.Parabolics.Tori.Reductive
import Papers.OnRelativeCompleteReducibility.Parabolics.Maximal.MaximalObstruction

/-!
# Why maximal proper members do not suffice for disconnected G

Let G be the group preserving or interchanging two two-dimensional
summands. Let K act by diag(s,1,t,t). Every nonzero cocharacter of K
excludes block interchange. The only maximal proper member is the
block-diagonal group, an R-Levi. The upper triangular subgroup in the
first block times the full second block fails relative CR.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

namespace TwoBlocks

variable {k : Type u} [Field k] [IsAlgClosed k]

def label : Fin 4 → Fin 2 := ![0,0,1,1]

noncomputable abbrev J (k : Type u) [Field k] := BlockShift.ideal k label

abbrev A (k : Type u) [Field k] := GLHopf k (Fin 4) ⧸ J k

theorem reductive : IsReductive k (Spec[k] (A k)) := BlockShift.reductive k label

def chars : Fin 4 → Fin 2 → ℤ := ![![1,0], ![0,0], ![0,1], ![0,1]]

lemma spans : AddSubgroup.closure (Set.range chars) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have he : v = v 0 • chars 0 + v 1 • chars 2 := by
    ext i
    fin_cases i <;> simp [chars]
  rw [he]
  exact add_mem (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self 0)) _)
    (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self 2)) _)

noncomputable abbrev I (k : Type u) [Field k] :=
  Ideal.map (Ideal.Quotient.mk (J k)) (wtTorusIdeal k chars)

theorem torus : IsTorusIdeal k (A k) (I k) :=
  isTorusIdeal_map_wtTorusIdeal k spans _ (BlockShift.ideal_le_wtTorusIdeal label spans)

noncomputable def K (k : Type u) [Field k] [IsAlgClosed k] : ClosedSubgroupScheme (Spec[k] (A k)) :=
  let := (torus (k := k)).isHopfIdeal
  ClosedSubgroupScheme.ofHopfIdeal k (A k) (I k)

theorem K_reductive : (K k).IsReductive k := (torus (k := k)).isReductive

def weight (m n : ℤ) : Fin 4 → ℤ := ![m,0,n,n]

lemma weight_eq (y : Fin 2 → ℤ) :
    (fun i => ∑ j, y j * chars i j) = weight (y 0) (y 1) := by
  funext i
  fin_cases i <;> simp [Fin.sum_univ_two, chars, weight]

noncomputable def c (k : Type u) [Field k] [IsAlgClosed k] (m n : ℤ) :=
  cocharOfWeightsWt (w := chars) ![m,n] (weight m n)
    (congrFun (weight_eq ![m,n]).symm) (J k) (BlockShift.ideal_le_wtTorusIdeal label spans)

theorem represents (d : Cocharacter k (K k).carrier) :
    ∃ m n : ℤ, (K k).cocharacter k d = c k m n := by
  have := (torus (k := k)).isHopfIdeal
  obtain ⟨y, he⟩ := FlagParabolics.exists_eq_cocharOfWeightsWt spans (J k)
    (BlockShift.ideal_le_wtTorusIdeal label spans) _ (cocharFactorsThrough_of_le
      (K k) (I k) le_rfl d)
  refine ⟨y 0, y 1, ?_⟩
  rw [he]
  unfold c cocharOfWeightsWt
  simp only [weight_eq]

theorem exists_representative (m n : ℤ) :
    ∃ d : Cocharacter k (K k).carrier, (K k).cocharacter k d = c k m n := by
  have := (torus (k := k)).isHopfIdeal
  apply BMR.exists_cocharacter_of_cocharFactorsThrough (I k)
  change I k ≤ RingHom.ker (cocharAlg k (c k m n)).toRingHom
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  change cocharAlg k (c k m n) (Ideal.Quotient.mk (J k) a) = 0
  rw [c, cocharOfWeightsWt, cocharAlg_cocharRestrict]
  exact cocharFactorsThrough_cocharOfWeights_wt (w := chars) ![m,n] _
    (congrFun (weight_eq ![m,n]).symm) _ le_rfl a ha

noncomputable abbrev P (k : Type u) [Field k] [IsAlgClosed k] (m n : ℤ) :=
  dynamicParabolic k (A k) (c k m n)

noncomputable abbrev Q (k : Type u) [Field k] [IsAlgClosed k] := P k 0 1
noncomputable abbrev H (k : Type u) [Field k] [IsAlgClosed k] := P k 1 0

theorem allowed (m n : ℤ) : IsRelativeRParabolic k (A k) (K k) (P k m n) := by
  obtain ⟨d, he⟩ := exists_representative (k := k) m n
  exact ⟨d, by rw [he]⟩

abbrev Pt (k : Type u) [Field k] := WithConv (A k →ₐ[k] k)

noncomputable def mat (x : Pt k) : Matrix.GeneralLinearGroup (Fin 4) k :=
  GLHopf.pointsEquiv k k _ (kPointsPullHom (k := k)
    (Bialgebra.Quotient.mkBialgHom (J k)) x)

omit [IsAlgClosed k] in
theorem mat_mem (x : Pt k) : mat x ∈ BlockShift.matrices k label :=
  (BlockShift.kills_ideal_iff _).mp (killsIdeal_kPointsPullHom_mk _ _)

omit [IsAlgClosed k] in
theorem exists_mat {g : Matrix.GeneralLinearGroup (Fin 4) k} (hg : g ∈ BlockShift.matrices k label) :
    ∃ x : Pt k, mat x = g := by
  obtain ⟨x, hx⟩ := exists_kPointsPullHom_mk_eq (J k) (killsIdeal_matrixGroupIdeal_of_mem hg)
  refine ⟨x, ?_⟩
  rw [mat, hx, GLHopf.pointsEquiv_glPoint]

theorem mem_P (x : Pt k) (m n : ℤ) :
    Spec.mapMulEquiv x ∈ P k m n ↔
      ∀ i j, weight m n i < weight m n j → (mat x).val i j = 0 := by
  rw [P, ← killsIdeal_parabolic_iff_mem, c, killsIdeal_dynamicParabolicIdeal_wt_iff]
  rfl

theorem mem_L (x : Pt k) (m n : ℤ) :
    Spec.mapMulEquiv x ∈ dynamicLevi k (A k) (c k m n) ↔
      ∀ i j, weight m n i ≠ weight m n j → (mat x).val i j = 0 := by
  rw [← killsIdeal_levi_iff_mem, c, killsIdeal_dynamicLeviIdeal_wt_iff]
  rfl

lemma weight_second (m n : ℤ) (i : Fin 4) (h : label i = 1) : weight m n i = n := by
  fin_cases i <;> simp [label, weight] at *

omit [IsAlgClosed k] in
/-- Each nonzero row and column of the first block meets only the
second block. The parabolic inequalities give opposite bounds on
the first two weights, forcing them both to equal n. -/
theorem zero_of_swap {m n : ℤ} {g : Matrix.GeneralLinearGroup (Fin 4) k}
    (hg : BlockShift.HasShift label g 1)
    (h : ∀ i j, weight m n i < weight m n j → g.val i j = 0) :
    m = 0 ∧ n = 0 := by
  have he (i : Fin 4) (hi : label i = 0) : weight m n i = n := by
    obtain ⟨j, hj⟩ := BlockShift.row_ne_zero g i
    obtain ⟨l, hl⟩ := BlockShift.col_ne_zero g i
    have hj' : label i + 1 = label j := by_contra fun hn => hj (hg i j hn)
    have hl' : label l + 1 = label i := by_contra fun hn => hl (hg l i hn)
    rw [hi, zero_add] at hj'
    rw [hi] at hl'
    have ht : label l = 1 := by
      revert hl'
      generalize label l = r
      fin_cases r <;> decide
    have h₁ := le_of_not_gt (mt (h i j) hj)
    have h₂ := le_of_not_gt (mt (h l i) hl)
    rw [weight_second _ _ _ hj'.symm] at h₁
    rw [weight_second _ _ _ ht] at h₂
    exact le_antisymm h₂ h₁
  have hm : m = n := he 0 rfl
  have hn : 0 = n := he 1 rfl
  exact ⟨hm.trans hn.symm, hn.symm⟩

theorem preserves_of_mem {m n : ℤ} (hne : m ≠ 0 ∨ n ≠ 0)
    {x : Pt k} (hx : Spec.mapMulEquiv x ∈ P k m n) :
    BlockShift.HasShift label (mat x) 0 := by
  obtain ⟨p, hp⟩ := mat_mem x
  fin_cases p
  · exact hp
  · obtain ⟨h1, h2⟩ := zero_of_swap hp ((mem_P x m n).mp hx)
    exact (hne.elim (· h1) (· h2)).elim

theorem mem_P_nonzero (x : Pt k) {m n : ℤ} (hne : m ≠ 0 ∨ n ≠ 0) :
    Spec.mapMulEquiv x ∈ P k m n ↔ BlockShift.HasShift label (mat x) 0 ∧
      (0 < m → (mat x).val 1 0 = 0) ∧ (m < 0 → (mat x).val 0 1 = 0) := by
  constructor
  · intro hx
    have h := (mem_P x m n).mp hx
    exact ⟨preserves_of_mem hne hx, h 1 0, h 0 1⟩
  · rintro ⟨h, hl, hu⟩
    apply (mem_P x m n).mpr
    intro i j hij
    by_cases hs : label i = label j
    · fin_cases i <;> fin_cases j <;> simp [label, weight] at hs hij
      · exact hu hij
      · exact hl hij
    · exact h i j (by rwa [add_zero])

theorem mem_Q (x : Pt k) :
    Spec.mapMulEquiv x ∈ Q k ↔ BlockShift.HasShift label (mat x) 0 := by
  rw [mem_P_nonzero x (.inr one_ne_zero)]
  simp

theorem mem_H (x : Pt k) :
    Spec.mapMulEquiv x ∈ H k ↔ BlockShift.HasShift label (mat x) 0 ∧ (mat x).val 1 0 = 0 := by
  rw [mem_P_nonzero x (.inl one_ne_zero)]
  simp

theorem Q_eq_levi : Q k = dynamicLevi k (A k) (c k 0 1) := by
  ext z
  obtain ⟨x, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A k) (T := k)).surjective z
  rw [mem_Q, mem_L]
  have he : ∀ i j, label i = label j ↔ weight 0 1 i = weight 0 1 j := by decide
  simp only [BlockShift.HasShift, add_zero, ne_eq, he]

theorem Q_isRLevi : IsRLevi k (A k) (Q k) := ⟨_, Q_eq_levi⟩

theorem Q_proper : Q k ≠ ⊤ := by
  let g := GL.monomialMatrix (fun _ : Fin 4 => (1 : kˣ)) (Equiv.addRight 2)
  have hg : g ∈ BlockShift.matrices k label := by
    have hp : ∀ i : Fin 4, label i + 1 = label (i + 2) := by decide
    refine ⟨1, fun i j hij => ?_⟩
    dsimp only [g]
    rw [GL.monomialMatrix_apply, ite_eq_right]
    rintro rfl
    exact (hij (hp i)).elim
  obtain ⟨x, hx⟩ := exists_mat hg
  intro ht
  have h := (mem_Q x).mp (ht.ge (Subgroup.mem_top _)) 0 2 (by decide)
  rw [hx] at h
  simp [g, GL.monomialMatrix_apply] at h

theorem zero_top : P k 0 0 = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨x, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A k) (T := k)).surjective z
  rw [mem_P]
  intro i j hij
  have h : ∀ a b, ¬ weight 0 0 a < weight 0 0 b := by decide
  exact (h i j hij).elim

theorem proper_le_Q {S : Subgroup (Points (Spec[k] (A k)) (baseSpec k))}
    (hS : IsRelativeRParabolic k (A k) (K k) S) (hne : S ≠ ⊤) : S ≤ Q k := by
  obtain ⟨d, rfl⟩ := hS
  obtain ⟨m, n, hd⟩ := represents d
  rw [hd] at hne ⊢
  have hm : m ≠ 0 ∨ n ≠ 0 := by
    by_contra! h
    rw [h.1, h.2] at hne
    exact hne zero_top
  intro z hz
  obtain ⟨x, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A k) (T := k)).surjective z
  exact (mem_Q x).mpr (preserves_of_mem hm hz)

theorem maximal_iff_eq_Q {S : Subgroup (Points (Spec[k] (A k)) (baseSpec k))} :
    IsMaximalRelativeRParabolic k (A k) (K k) S ↔ S = Q k := by
  have hq : IsMaximalRelativeRParabolic k (A k) (K k) (Q k) :=
    ⟨⟨allowed 0 1, Q_proper⟩, fun _ h _ => proper_le_Q h.1 h.2⟩
  exact ⟨fun h => le_antisymm (proper_le_Q h.prop.1 h.prop.2)
    (h.2 hq.prop (proper_le_Q h.prop.1 h.prop.2)), fun he => he.symm ▸ hq⟩

theorem Q_eq_identityComponent :
    Q k = (identityComponent k (A k)).pointsSubgroup (baseSpec k) := by
  refine le_antisymm ?_
    (((allowed (k := k) 0 1).isRLevi_iff_identityComponent_le (reductive (k := k))).mp Q_isRLevi)
  have hp : (dynamicLeviIdeal k (A k) (c k 0 1)).IsPrime := by
    rw [c, cocharOfWeightsWt, ← map_mk_dynamicLeviIdeal]
    have := isDomain_glHopf k 4
    have := (Ideal.Quotient.isDomain_iff_prime _).mp
      (isDomain_dynamicLevi (GL.cocharOfWeights k (weight 0 1)))
    apply Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    rw [Ideal.mk_ker]
    exact BlockShift.ideal_le_levi (b := label) (w := weight 0 1) (by decide)
  rw [Q_eq_levi, ← dynamicLeviScheme_pointsSubgroup]
  exact ClosedSubgroupScheme.pointsSubgroup_mono
    ((ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).mpr
      (identityComponentIdeal_le_of_isPrime _)) _

theorem disconnected : ¬ ConnectedSpace (Spec ↧(A k)) := by
  intro hc
  exact Q_proper (((allowed (k := k) 0 1).isRLevi_iff_eq_top (reductive (k := k))).mp Q_isRLevi)

theorem H_le_Q : H k ≤ Q k := by
  intro z hz
  obtain ⟨x, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A k) (T := k)).surjective z
  exact (mem_Q x).mpr ((mem_H x).mp hz).1

/-- The first elementary upper transvection is in H but outside the
Levi of its defining cocharacter. -/
theorem exists_upper : ∃ x : Pt k, Spec.mapMulEquiv x ∈ H k ∧
    (mat x).val 0 1 ≠ 0 := by
  let g := transvectionGL (show (0 : Fin 4) ≠ 1 by decide) (1 : k)
  have hg : BlockShift.HasShift label g 0 := by
    intro i j h
    rw [add_zero] at h
    change Matrix.transvection 0 1 (1 : k) i j = 0
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne (ne_of_apply_ne label h),
      Matrix.single_apply, ite_eq_right, zero_add]
    rintro ⟨rfl, rfl⟩
    exact (h rfl).elim
  obtain ⟨x, hx⟩ := exists_mat (show g ∈ BlockShift.matrices k label from ⟨0, hg⟩)
  refine ⟨x, (mem_H x).mpr ⟨hx.symm ▸ hg, ?_⟩, ?_⟩ <;>
    simp [hx, g, transvectionGL, Matrix.transvection]

theorem H_not_levi : ¬ IsRLevi k (A k) (H k) := by
  intro h
  obtain ⟨x, hx, hne⟩ := exists_upper (k := k)
  have hl : H k ≤ dynamicLevi k (A k) (c k 1 0) := by
    simpa only [inf_top_eq] using dynamicParabolic_inf_le_dynamicLevi_of_isRLevi
      (reductive (k := k)) (c k 1 0) (Q := ⊤) (fun _ => Subgroup.mem_top _) (by rw [inf_top_eq]; exact h)
  exact hne ((mem_L x 1 0).mp (hl hx) 0 1 (by decide))

theorem H_lt_Q : H k < Q k :=
  lt_of_le_of_ne H_le_Q fun he => H_not_levi (he.symm ▸ Q_isRLevi)

theorem H_not_maximal : ¬ IsMaximalRelativeRParabolic k (A k) (K k) (H k) :=
  fun h => H_lt_Q.ne (maximal_iff_eq_Q.mp h)

/-- In the family with the R-Levis removed, H becomes maximal. -/
theorem H_maximal_nonLevi : IsMaximalRelativeNonLevi k (A k) (K k) (H k) := by
  refine ⟨⟨allowed 1 0, H_not_levi⟩, ?_⟩
  rintro S ⟨hS, hnl⟩ hle
  obtain ⟨d, rfl⟩ := hS
  obtain ⟨m, n, he⟩ := represents d
  rw [he] at hle hnl ⊢
  have hm : m ≠ 0 := by
    rintro rfl
    apply hnl
    by_cases hn : n = 0
    · subst n
      rw [show dynamicParabolic _ _ _ = ⊤ from zero_top (k := k)]
      exact ((top_isRelativeRParabolic (K := K k)).self_partner_iff_isRLevi (reductive (k := k))).mp
        top_isRelativeParabolicPartner
    · have hp : P k 0 n = Q k := by
        ext z
        obtain ⟨x, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A k) (T := k)).surjective z
        rw [mem_P_nonzero x (.inr hn), mem_Q]
        simp
      change IsRLevi k (A k) (P k 0 n)
      rw [hp]
      exact Q_isRLevi
  obtain ⟨x, hx, hne⟩ := exists_upper (k := k)
  have hpos : 0 < m := lt_of_le_of_ne (le_of_not_gt fun ht =>
    hne ((mem_P x m n).mp (hle hx) 0 1 ht)) (Ne.symm hm)
  intro z hz
  obtain ⟨y, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A k) (T := k)).surjective z
  have hy := (mem_P_nonzero y (m := m) (n := n) (.inl hm)).mp hz
  exact (mem_H y).mpr ⟨hy.1, hy.2.1 hpos⟩

/-- The unmodified maximal proper test can fail for disconnected G.
All maximal proper members over H pass even the signed test, while
the modified family detects the failure. -/
theorem counterexample (k : Type u) [Field k] [IsAlgClosed k] :
    IsReductive k (Spec[k] (A k)) ∧ (K k).IsReductive k ∧
    ¬ ConnectedSpace (Spec ↧(A k)) ∧
    IsMaximalRelativeRParabolic k (A k) (K k) (Q k) ∧ H k < Q k ∧
    IsMaximalRelativeNonLevi k (A k) (K k) (H k) ∧
    (∀ S, IsMaximalRelativeRParabolic k (A k) (K k) S → H k ≤ S →
      IsRelativeParabolicPartner k (A k) (K k) S S) ∧
    ¬ IsRelativelyGCompletelyReducible k (A k) (K k) (H k) :=
  ⟨reductive, K_reductive, disconnected, maximal_iff_eq_Q.mpr rfl, H_lt_Q, H_maximal_nonLevi,
    H_maximal_nonLevi.counterexample_of_not_maximal reductive H_not_maximal⟩

end TwoBlocks

end AlgebraicGeometry.GroupScheme
