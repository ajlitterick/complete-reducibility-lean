/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.BorelDeSiebenthal

/-!
# Bases of the maximal closed subsystems

Explicit bases of the maximal closed subsystems `L_i` and `Ψ_i` of the Borel–de Siebenthal theorem, and the quotients of the root lattice by theirs.
-/

open Matrix Function Relation

namespace AlgebraicGeometry

namespace GroupScheme

universe u

section BorelDeSiebenthal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]

variable {P : RootDatum ι X Y} [P.IsReduced]

/-! ### Explicit Bases and Quotients of Maximal Closed Subsystems `L_i` and `Ψ_i` -/

/-- The standard Levi closed subsystem `L_i = {γ | rootCoeff b γ i = 0}`. -/
def leviSubsystem (b : P.Base) (i : b.support) : Set ι :=
  {γ : ι | rootCoeff b γ i = 0}

omit [RootPairing.IsReduced P] in
lemma isClosedSubsystem_leviSubsystem (b : P.Base) (i : b.support) :
    IsClosedSubsystem P (leviSubsystem b i) where
  neg_mem := by
    intro u v hu hv
    have hv_eq : v = P.reflectionPerm u u := P.root.injective (by
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, hv])
    rw [hv_eq, leviSubsystem, Set.mem_ofPred_eq, rootCoeff_neg]
    have hu0 : rootCoeff b u i = 0 := hu
    omega
  add_mem := by
    intro u v w hu hv hw
    rw [leviSubsystem, Set.mem_ofPred_eq, rootCoeff_add b hw i]
    have hu0 : rootCoeff b u i = 0 := hu
    have hv0 : rootCoeff b v i = 0 := hv
    omega

omit [RootPairing.IsReduced P] in
lemma leviSubsystem_ne_univ (b : P.Base) (i : b.support) : leviSubsystem b i ≠ Set.univ := by
  classical
  intro h
  have hi : i.1 ∈ leviSubsystem b i := by rw [h]; trivial
  rw [leviSubsystem, Set.mem_ofPred_eq, rootCoeff_of_mem_support] at hi
  simp at hi

/-- The canonical base of `restrictSubsystem P (leviSubsystem b i)` supported on `b.support \ {i}`. -/
noncomputable def leviBase (b : P.Base) (i : b.support) :
    (restrictSubsystem P (leviSubsystem b i) (isClosedSubsystem_leviSubsystem b i)).Base := by
  classical
  let L := leviSubsystem b i
  let hL := isClosedSubsystem_leviSubsystem b i
  let P_L := restrictSubsystem P L hL
  let s' : Finset L :=
    (Finset.univ.filter fun j : b.support => j ≠ i).attach.image fun j =>
      ⟨j.1.1, by
        have hne : j.1 ≠ i := (Finset.mem_filter.mp j.2).2
        change rootCoeff b j.1.1 i = 0
        rw [rootCoeff_of_mem_support]
        simp [Ne.symm hne]⟩
  have hs'_mem : ∀ u : L, u ∈ s' ↔ u.1 ∈ b.support ∧ u.1 ≠ i.1 := fun u => by
    simp only [s', Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨⟨j, hj_filt⟩, hj⟩
      have hne : j ≠ i := (Finset.mem_filter.mp hj_filt).2
      have h1 : j.1 = u.1 := congrArg Subtype.val hj
      rw [← h1]
      exact ⟨j.2, fun h => hne (Subtype.ext h)⟩
    · rintro ⟨hu, hne⟩
      exact ⟨⟨⟨u.1, hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (congrArg Subtype.val h)⟩⟩,
        Subtype.ext rfl⟩
  letI := P_L.indexNeg
  exact {
    support := s'
    linearIndepOn_root := by
      have hinj : Function.Injective (fun x : s' => (⟨x.1.1, ((hs'_mem x.1).mp x.2).1⟩ : b.support)) :=
        fun x y h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : b.support → ι) h))
      exact b.linearIndepOn_root.comp _ hinj
    linearIndepOn_coroot := by
      have hinj : Function.Injective (fun x : s' => (⟨x.1.1, ((hs'_mem x.1).mp x.2).1⟩ : b.support)) :=
        fun x y h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : b.support → ι) h))
      exact b.linearIndepOn_coroot.comp _ hinj
    root_mem_or_neg_mem := fun α => by
      have hpos_cl : ∀ u : L, b.IsPos u.1 →
          P_L.root u ∈ AddSubmonoid.closure (P_L.root '' s') := by
        intro u hu
        change P.root u.1 ∈ _
        rw [root_eq_sum_rootCoeff b u.1]
        refine AddSubmonoid.sum_mem _ fun j _ => ?_
        by_cases hji : j = i
        · subst hji
          have h0 : rootCoeff b u.1 j = 0 := u.2
          rw [h0, zero_smul]; exact zero_mem _
        · have hnn : 0 ≤ rootCoeff b u.1 j := rootCoeff_nonneg_of_isPos b hu j
          have hjL : j.1 ∈ L := by
            change rootCoeff b j.1 i = 0
            rw [rootCoeff_of_mem_support]; simp [Ne.symm hji]
          have hmem : P.root j.1 ∈ P_L.root '' s' :=
            ⟨⟨j.1, hjL⟩, (hs'_mem _).mpr ⟨j.2, fun h => hji (Subtype.ext h)⟩, rfl⟩
          rw [← Int.toNat_of_nonneg hnn, natCast_zsmul]
          exact nsmul_mem (AddSubmonoid.subset_closure hmem) _
      let := P.indexNeg
      rcases RootPairing.Base.IsPos.or_neg b α.1 with hpos | hneg
      · exact Or.inl (hpos_cl α hpos)
      · refine Or.inr ?_
        have hnegL : P.reflectionPerm α.1 α.1 ∈ L :=
          hL.neg_mem α.2 (by rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])
        have hmem := hpos_cl ⟨P.reflectionPerm α.1 α.1, hnegL⟩ hneg
        have hneg_eq : P_L.root ⟨P.reflectionPerm α.1 α.1, hnegL⟩ = -P_L.root α := by
          change P.root (P.reflectionPerm α.1 α.1) = -P.root α
          rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
        rwa [hneg_eq] at hmem
    coroot_mem_or_neg_mem := fun α => by
      have hpos_cl : ∀ u : L, b.IsPos u.1 →
          P_L.coroot u ∈ AddSubmonoid.closure (P_L.coroot '' s') := by
        intro u hu
        change P.coroot u.1 ∈ _
        rw [coroot_eq_sum_corootCoeff b u.1]
        refine AddSubmonoid.sum_mem _ fun j _ => ?_
        by_cases hji : j = i
        · subst hji
          have h0 : corootCoeff b u.1 j = 0 := by
            let : Fintype ι := Fintype.ofFinite ι
            have hrel := rootForm_mul_corootCoeff b u.1 j
            have hu0 : rootCoeff b u.1 j = 0 := u.2
            rw [hu0, zero_mul] at hrel
            have hLpos : P.RootForm (P.root u.1) (P.root u.1) ≠ 0 := by
              obtain ⟨t, ht, hteq⟩ := (P.posRootForm ℤ).exists_pos_eq u.1
              have : P.RootForm (P.root u.1) (P.root u.1) = t := by
                simpa [RootPairing.posRootForm] using hteq.symm
              omega
            exact (mul_eq_zero.mp hrel).resolve_left hLpos
          rw [h0, zero_smul]; exact zero_mem _
        · have hnn : 0 ≤ corootCoeff b u.1 j := corootCoeff_nonneg_of_isPos b hu j
          have hjL : j.1 ∈ L := by
            change rootCoeff b j.1 i = 0
            rw [rootCoeff_of_mem_support]; simp [Ne.symm hji]
          have hmem : P.coroot j.1 ∈ P_L.coroot '' s' :=
            ⟨⟨j.1, hjL⟩, (hs'_mem _).mpr ⟨j.2, fun h => hji (Subtype.ext h)⟩, rfl⟩
          rw [← Int.toNat_of_nonneg hnn, natCast_zsmul]
          exact nsmul_mem (AddSubmonoid.subset_closure hmem) _
      let := P.indexNeg
      rcases RootPairing.Base.IsPos.or_neg b α.1 with hpos | hneg
      · exact Or.inl (hpos_cl α hpos)
      · refine Or.inr ?_
        have hnegL : P.reflectionPerm α.1 α.1 ∈ L :=
          hL.neg_mem α.2 (by rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])
        have hmem := hpos_cl ⟨P.reflectionPerm α.1 α.1, hnegL⟩ hneg
        have hneg_eq : P_L.coroot ⟨P.reflectionPerm α.1 α.1, hnegL⟩ = -P_L.coroot α := by
          change P.coroot (P.reflectionPerm α.1 α.1) = -P.coroot α
          exact coroot_reflectionPerm_self P α.1
        rwa [hneg_eq] at hmem }

omit [RootPairing.IsReduced P] in
/-- `ℤΦ ⧸ ℤL_i` is torsion-free. -/
lemma no_torsion_levi_rootSpan (b : P.Base) (i : b.support) {p : ℕ} (hp : 0 < p)
    {x : X} (hx : x ∈ P.rootSpan ℤ) (hpx : p • x ∈ subsystemRootSpan P (leviSubsystem b i)) :
    x ∈ subsystemRootSpan P (leviSubsystem b i) := by
  classical
  have hmem_iff : ∀ u : P.rootSpan ℤ,
      u.1 ∈ subsystemRootSpan P (leviSubsystem b i) ↔ b.toWeightBasisInt.repr u i = 0 := by
    intro u
    constructor
    · intro hu
      have h0 : ∀ v ∈ subsystemRootSpan P (leviSubsystem b i),
          ∀ hv : v ∈ P.rootSpan ℤ, b.toWeightBasisInt.repr ⟨v, hv⟩ i = 0 := by
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨γ, hγ, rfl⟩ hv'
          exact hγ
        · intro hv'; change b.toWeightBasisInt.repr 0 i = 0; simp
        · intro v₁ v₂ h1 h2 ih1 ih2 hv'
          have hv1 : v₁ ∈ P.rootSpan ℤ := subsystemRootSpan_le_rootSpan P _ h1
          have hv2 : v₂ ∈ P.rootSpan ℤ := subsystemRootSpan_le_rootSpan P _ h2
          have : (⟨v₁ + v₂, hv'⟩ : P.rootSpan ℤ) = ⟨v₁, hv1⟩ + ⟨v₂, hv2⟩ := rfl
          rw [this, map_add, add_apply, ih1 hv1, ih2 hv2, add_zero]
        · intro r v₁ h1 ih1 hv'
          have hv1 : v₁ ∈ P.rootSpan ℤ := subsystemRootSpan_le_rootSpan P _ h1
          have : (⟨r • v₁, hv'⟩ : P.rootSpan ℤ) = r • ⟨v₁, hv1⟩ := rfl
          rw [this, map_smul, smul_apply, ih1 hv1, smul_zero]
      exact h0 u.1 hu u.2
    · intro h0
      have hsum := congrArg Subtype.val (b.toWeightBasisInt.sum_repr u)
      simp only [Submodule.coe_sum, SetLike.val_smul, RootPairing.Base.coe_toWeightBasisInt_apply] at hsum
      rw [← hsum]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hji : j = i
      · subst hji; rw [h0, zero_smul]; exact zero_mem _
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, ?_, rfl⟩)
        rw [leviSubsystem, Set.mem_ofPred_eq, rootCoeff_of_mem_support]; simp [Ne.symm hji]
  have hp0 := (hmem_iff ⟨p • x, (P.rootSpan ℤ).nsmul_mem hx p⟩).mp hpx
  have h1 : (p : ℤ) * b.toWeightBasisInt.repr ⟨x, hx⟩ i = 0 := by
    have : (⟨p • x, (P.rootSpan ℤ).nsmul_mem hx p⟩ : P.rootSpan ℤ) = p • ⟨x, hx⟩ := rfl
    rw [this, map_nsmul, FunLike.coe_smul, Pi.smul_apply, nsmul_eq_mul] at hp0
    exact hp0
  have hx0 : b.toWeightBasisInt.repr ⟨x, hx⟩ i = 0 :=
    (mul_eq_zero.mp h1).resolve_left (Int.natCast_ne_zero.mpr (ne_of_gt hp))
  exact (hmem_iff ⟨x, hx⟩).mpr hx0

omit [RootPairing.IsReduced P] in
/-- `ℤΦ^∨ ⧸ ℤL_i^∨` is torsion-free. -/
lemma no_torsion_levi_corootSpan (b : P.Base) (i : b.support) {p : ℕ} (hp : 0 < p)
    {y : Y} (hy : y ∈ P.corootSpan ℤ) (hpy : p • y ∈ subsystemCorootSpan P (leviSubsystem b i)) :
    y ∈ subsystemCorootSpan P (leviSubsystem b i) := by
  classical
  have hcor0 : ∀ γ ∈ leviSubsystem b i, corootCoeff b γ i = 0 := fun γ hγ => by
    let : Fintype ι := Fintype.ofFinite ι
    have hrel := rootForm_mul_corootCoeff b γ i
    have h0 : rootCoeff b γ i = 0 := hγ
    rw [h0, zero_mul] at hrel
    have hLpos : P.RootForm (P.root γ) (P.root γ) ≠ 0 := by
      obtain ⟨t, ht, hteq⟩ := (P.posRootForm ℤ).exists_pos_eq γ
      have : P.RootForm (P.root γ) (P.root γ) = t := by
        simpa [RootPairing.posRootForm] using hteq.symm
      omega
    exact (mul_eq_zero.mp hrel).resolve_left hLpos
  let i' : b.flip.support := ⟨i.1, i.2⟩
  have hmem_iff : ∀ u : P.flip.rootSpan ℤ,
      u.1 ∈ subsystemCorootSpan P (leviSubsystem b i) ↔ b.flip.toWeightBasisInt.repr u i' = 0 := by
    intro u
    constructor
    · intro hu
      have h0 : ∀ v ∈ subsystemCorootSpan P (leviSubsystem b i),
          ∀ hv : v ∈ P.flip.rootSpan ℤ, b.flip.toWeightBasisInt.repr ⟨v, hv⟩ i' = 0 := by
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨γ, hγ, rfl⟩ hv'
          exact hcor0 γ hγ
        · intro hv'; change b.flip.toWeightBasisInt.repr 0 i' = 0; rw [map_zero]; rfl
        · intro v₁ v₂ h1 h2 ih1 ih2 hv'
          have hv1 : v₁ ∈ P.flip.rootSpan ℤ := subsystemCorootSpan_le_corootSpan P _ h1
          have hv2 : v₂ ∈ P.flip.rootSpan ℤ := subsystemCorootSpan_le_corootSpan P _ h2
          have : (⟨v₁ + v₂, hv'⟩ : P.flip.rootSpan ℤ) = ⟨v₁, hv1⟩ + ⟨v₂, hv2⟩ := rfl
          rw [this, map_add, add_apply, ih1 hv1, ih2 hv2, add_zero]
        · intro r v₁ h1 ih1 hv'
          have hv1 : v₁ ∈ P.flip.rootSpan ℤ := subsystemCorootSpan_le_corootSpan P _ h1
          have : (⟨r • v₁, hv'⟩ : P.flip.rootSpan ℤ) = r • ⟨v₁, hv1⟩ := rfl
          rw [this, map_smul, smul_apply, ih1 hv1, smul_zero]
      exact h0 u.1 hu u.2
    · intro h0
      have hsum := congrArg Subtype.val (b.flip.toWeightBasisInt.sum_repr u)
      simp only [Submodule.coe_sum, SetLike.val_smul] at hsum
      rw [← hsum]
      refine Submodule.sum_mem _ fun j _ => ?_
      have hj_coe : (b.flip.toWeightBasisInt j).1 = P.coroot j.1 := by
        erw [RootPairing.Base.coe_toWeightBasisInt_apply]; rfl
      rw [hj_coe]
      by_cases hji : j = i'
      · subst hji; rw [h0, zero_smul]; exact zero_mem _
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, ?_, rfl⟩)
        change rootCoeff b (⟨j.1, j.2⟩ : b.support).1 i = 0
        rw [rootCoeff_of_mem_support]
        have hne : (⟨j.1, j.2⟩ : b.support) ≠ i := fun h => hji (Subtype.ext (congrArg Subtype.val h))
        simp [Ne.symm hne]
  have hy' : y ∈ P.flip.rootSpan ℤ := hy
  have hp0 := (hmem_iff ⟨p • y, (P.flip.rootSpan ℤ).nsmul_mem hy' p⟩).mp hpy
  have h1 : (p : ℤ) * b.flip.toWeightBasisInt.repr ⟨y, hy'⟩ i' = 0 := by
    have : (⟨p • y, (P.flip.rootSpan ℤ).nsmul_mem hy' p⟩ : P.flip.rootSpan ℤ) = p • ⟨y, hy'⟩ := rfl
    rw [this, map_nsmul, FunLike.coe_smul, Pi.smul_apply, nsmul_eq_mul] at hp0
    exact hp0
  have hy0 : b.flip.toWeightBasisInt.repr ⟨y, hy'⟩ i' = 0 :=
    (mul_eq_zero.mp h1).resolve_left (Int.natCast_ne_zero.mpr (ne_of_gt hp))
  exact (hmem_iff ⟨y, hy'⟩).mpr hy0

/-- The maximal-rank Borel–de Siebenthal closed subsystem
`Ψ_i = {γ | rootCoeff b θ i ∣ rootCoeff b γ i}` (for irreducible `P`, `θ = highestRootOfComp b C₀`). -/
def extSubsystem (b : P.Base) (C₀ : Component b) (i : b.support) : Set ι :=
  {γ : ι | rootCoeff b (highestRootOfComp b C₀) i ∣ rootCoeff b γ i}

lemma isClosedSubsystem_extSubsystem (b : P.Base) (C₀ : Component b) (i : b.support) :
    IsClosedSubsystem P (extSubsystem b C₀ i) where
  neg_mem := by
    intro u v hu hv
    have hv_eq : v = P.reflectionPerm u u := P.root.injective (by
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, hv])
    rw [hv_eq, extSubsystem, Set.mem_ofPred_eq, rootCoeff_neg]
    exact dvd_neg.mpr hu
  add_mem := by
    intro u v w hu hv hw
    rw [extSubsystem, Set.mem_ofPred_eq, rootCoeff_add b hw i]
    exact dvd_add hu hv

lemma extSubsystem_ne_univ (b : P.Base) (C₀ : Component b) (i : b.support)
    (hci : 2 ≤ rootCoeff b (highestRootOfComp b C₀) i) :
    extSubsystem b C₀ i ≠ Set.univ := by
  classical
  intro h
  have hi : i.1 ∈ extSubsystem b C₀ i := by rw [h]; trivial
  rw [extSubsystem, Set.mem_ofPred_eq, rootCoeff_of_mem_support] at hi
  simp only [↓reduceIte] at hi
  have h1 := Int.le_of_dvd zero_lt_one hi
  omega

/-- The canonical Borel–de Siebenthal base of `restrictSubsystem P (extSubsystem b C₀ i)` supported
on `(b.support \ {i}) ∪ {-θ}`. -/
noncomputable def extBase (b : P.Base) [Subsingleton (Component b)] (C₀ : Component b)
    (i : b.support) (hci : 2 ≤ rootCoeff b (highestRootOfComp b C₀) i) :
    (restrictSubsystem P (extSubsystem b C₀ i) (isClosedSubsystem_extSubsystem b C₀ i)).Base := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let θ := highestRootOfComp b C₀
  let negθ := P.reflectionPerm θ θ
  let Ψ := extSubsystem b C₀ i
  let hΨ := isClosedSubsystem_extSubsystem b C₀ i
  let P_Ψ := restrictSubsystem P Ψ hΨ
  have hnegθ_mem : negθ ∈ Ψ := by
    change rootCoeff b θ i ∣ rootCoeff b (P.reflectionPerm θ θ) i
    rw [rootCoeff_neg]; exact dvd_neg.mpr dvd_rfl
  have hnegθ_not_supp : negθ ∉ b.support := fun hmem => by
    have hpos : 0 < b.height negθ := b.isPos_of_mem_support hmem
    have hneg_ht : b.height negθ = -b.height θ := b.height_reflectionPerm_self θ
    have hθ_pos : 0 < b.height θ := isPos_highestRootOfComp b C₀
    omega
  let s_simple : Finset Ψ :=
    (Finset.univ.filter fun j : b.support => j ≠ i).attach.image fun j =>
      ⟨j.1.1, by
        have hne : j.1 ≠ i := (Finset.mem_filter.mp j.2).2
        change rootCoeff b θ i ∣ rootCoeff b j.1.1 i
        rw [rootCoeff_of_mem_support]
        simp [Ne.symm hne]⟩
  let s : Finset Ψ := insert ⟨negθ, hnegθ_mem⟩ s_simple
  have hnegθ_not_simple : (⟨negθ, hnegθ_mem⟩ : Ψ) ∉ s_simple := by
    simp only [s_simple, Finset.mem_image, Finset.mem_attach, true_and]
    rintro ⟨⟨j, _⟩, hj⟩
    have : j.1 = negθ := congrArg Subtype.val hj
    exact hnegθ_not_supp (this ▸ j.2)
  have hs_mem : ∀ u : Ψ, u ∈ s ↔ u.1 = negθ ∨ (u.1 ∈ b.support ∧ u.1 ≠ i.1) := fun u => by
    simp only [s, s_simple, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.ext_iff]
    constructor
    · rintro (h | ⟨⟨j, hj_filt⟩, hj⟩)
      · exact Or.inl h
      · have hne : j ≠ i := (Finset.mem_filter.mp hj_filt).2
        rw [← hj]; exact Or.inr ⟨j.2, fun h => hne (Subtype.ext h)⟩
    · rintro (h | ⟨hu, hne⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨⟨u.1, hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (congrArg Subtype.val h)⟩⟩, rfl⟩
  have hci_pos : 0 < rootCoeff b θ i := by change 2 ≤ rootCoeff b θ i at hci; omega
  have hc_coroot_pos : 0 < corootCoeff b θ i := by
    have hrel := rootForm_mul_corootCoeff b θ i
    have hLθ : 0 < P.RootForm (P.root θ) (P.root θ) := by
      obtain ⟨r, hr, hreq⟩ := (P.posRootForm ℤ).exists_pos_eq θ
      have : P.RootForm (P.root θ) (P.root θ) = r := by simpa [RootPairing.posRootForm] using hreq.symm
      omega
    have hLi : 0 < P.RootForm (P.root i.1) (P.root i.1) := by
      obtain ⟨r, hr, hreq⟩ := (P.posRootForm ℤ).exists_pos_eq i.1
      have : P.RootForm (P.root i.1) (P.root i.1) = r := by simpa [RootPairing.posRootForm] using hreq.symm
      omega
    nlinarith
  -- Key length divisibility: for any root `γ : ι`, `∃ k : ℕ, 0 < k ∧ L θ = k * L γ`.
  have hL_dvd : ∀ γ : ι, ∃ k : ℕ, 0 < k ∧
      P.RootForm (P.root θ) (P.root θ) = (k : ℤ) * P.RootForm (P.root γ) (P.root γ) := by
    intro γ
    let t := compDynkinType b C₀
    let e := compEquiv b C₀
    have hγC : γ ∈ compRoots b C₀ := Subsingleton.elim _ _
    obtain ⟨j, hj⟩ := exists_mem_compSupport_rootForm_eq b hγC
    let m : Fin t.rank := e.symm j
    have hm_eq : P.RootForm (P.root γ) (P.root γ) = P.RootForm (P.root (e m).1.1) (P.root (e m).1.1) := by
      simpa [m] using hj
    have hcoeff_r := (highestRootOfComp_coeffs_eq b C₀).2 m
    have hcoeff_c := (highestRootOfComp_coeffs_eq b C₀).1 m
    have hrel := rootForm_mul_corootCoeff b θ (e m).1
    have hdm := SimpleDynkinType.dualSymmetriser_mul_highestCorootCoeff (compDynkinType_isCanonical b C₀) m
    have hcm_pos : (0 : ℤ) < (t.highestCorootCoeff m : ℤ) := by
      have h1 : 0 < rootCoeff b θ (e m).1 :=
        rootCoeff_pos_of_dominant b (highestRootOfComp_mem b C₀) (isPos_highestRootOfComp b C₀)
          (pairing_highestRootOfComp_nonneg b C₀) (e m)
      have h2 : (t.highestRootCoeff m : ℤ) = rootCoeff b θ (e m).1 := hcoeff_r.symm
      have h3 : (t.dualSymmetriser m : ℤ) * (t.highestCorootCoeff m : ℤ) = (t.highestRootCoeff m : ℤ) := by
        exact_mod_cast hdm
      have hd : (0 : ℤ) < (t.dualSymmetriser m : ℤ) := Nat.cast_pos.mpr (SimpleDynkinType.dualSymmetriser_pos t m)
      nlinarith
    refine ⟨t.dualSymmetriser m, SimpleDynkinType.dualSymmetriser_pos t m, ?_⟩
    rw [hm_eq]
    rw [hcoeff_r, hcoeff_c] at hrel
    have hdmZ : (t.dualSymmetriser m : ℤ) * (t.highestCorootCoeff m : ℤ) = (t.highestRootCoeff m : ℤ) := by
      exact_mod_cast hdm
    have hmul : P.RootForm (P.root θ) (P.root θ) * (t.highestCorootCoeff m : ℤ) =
        ((t.dualSymmetriser m : ℤ) * P.RootForm (P.root (e m).1.1) (P.root (e m).1.1)) *
          (t.highestCorootCoeff m : ℤ) := by
      calc P.RootForm (P.root θ) (P.root θ) * (t.highestCorootCoeff m : ℤ)
          = (t.highestRootCoeff m : ℤ) * P.RootForm (P.root (e m).1.1) (P.root (e m).1.1) := hrel
        _ = ((t.dualSymmetriser m : ℤ) * (t.highestCorootCoeff m : ℤ)) *
              P.RootForm (P.root (e m).1.1) (P.root (e m).1.1) := by rw [← hdmZ]
        _ = _ := by ring
    exact mul_right_cancel₀ (ne_of_gt hcm_pos) hmul
  letI := P_Ψ.indexNeg
  exact {
    support := s
    linearIndepOn_root := by
      change LinearIndependent ℤ (fun u : s => P.root u.1.1)
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum_eq : g ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ • P.root negθ +
          ∑ u : s, (if u.1.1 = negθ then (0 : ℤ) else g u) • P.root u.1.1 = 0 := by
        rw [← hg]
        let u0 : s := ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
        simp only [u0, ↓reduceIte, zero_smul, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun u hu => ?_
        have hne : u.1.1 ≠ negθ := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext (Subtype.ext h))
        simp [hne]
      -- Take `i`-th coordinate in `b.toWeightBasisInt`:
      have hcoord_i : g ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ * (-rootCoeff b θ i) = 0 := by
        have hmem_span : (g ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ • P.root negθ +
            ∑ u : s, (if u.1.1 = negθ then (0 : ℤ) else g u) • P.root u.1.1) = 0 := hsum_eq
        have hrepr : b.toWeightBasisInt.repr (g ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ • P.rootSpanMem ℤ negθ +
            ∑ u : s, (if u.1.1 = negθ then (0 : ℤ) else g u) • P.rootSpanMem ℤ u.1.1) i = 0 := by
          have h0 : g ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ • P.rootSpanMem ℤ negθ +
              ∑ u : s, (if u.1.1 = negθ then (0 : ℤ) else g u) • P.rootSpanMem ℤ u.1.1 = 0 :=
            Subtype.ext (by simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul]; exact hmem_span)
          rw [h0, map_zero, zero_apply]
        rw [map_add, map_zsmul, map_sum, add_apply, smul_apply, smul_eq_mul,
          _root_.sum_apply] at hrepr
        have hrest0 : ∑ u : s,
            b.toWeightBasisInt.repr ((if u.1.1 = negθ then (0 : ℤ) else g u) • P.rootSpanMem ℤ u.1.1) i = 0 := by
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [map_zsmul, smul_apply, smul_eq_mul]
          by_cases hu : u.1.1 = negθ
          · simp [hu]
          · have hmem' := ((hs_mem u.1).mp u.2).resolve_left hu
            change (if u.1.1 = negθ then 0 else g u) * rootCoeff b u.1.1 i = 0
            have hu_eq : rootCoeff b u.1.1 i = rootCoeff b (⟨u.1.1, hmem'.1⟩ : b.support).1 i := rfl
            rw [hu_eq, rootCoeff_of_mem_support]
            have hne' : i ≠ ⟨u.1.1, hmem'.1⟩ := fun h => hmem'.2 (congrArg Subtype.val h.symm)
            simp [hne']
        rw [hrest0, add_zero] at hrepr
        change g _ * rootCoeff b (P.reflectionPerm θ θ) i = 0 at hrepr
        rwa [rootCoeff_neg] at hrepr
      have hg0 : g ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ = 0 :=
        (mul_eq_zero.mp hcoord_i).resolve_right (by omega)
      rw [hg0, zero_smul, zero_add] at hsum_eq
      -- Now all remaining `u ∈ s` are distinct elements of `b.support`, so `g u = 0` by `b.linearIndepOn_root`.
      intro u
      by_cases hu : u.1.1 = negθ
      · have : u = ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ := Subtype.ext (Subtype.ext hu)
        rw [this]; exact hg0
      · have hmem' := ((hs_mem u.1).mp u.2).resolve_left hu
        let f : b.support → ℤ := fun j =>
          if hj : ∃ v : s, v.1.1 = j.1 then
            (if j.1 = negθ then 0 else g hj.choose)
          else 0
        have hf_sum : ∑ j : b.support, f j • P.root j.1 = 0 := by
          rw [← hsum_eq]
          symm
          refine Finset.sum_bij_ne_zero (fun v _ _ => ⟨v.1.1, ?_⟩) ?_ ?_ ?_ ?_
          · -- Only nonzero terms have `v.1.1 ≠ negθ`, hence `v.1.1 ∈ b.support`.
            by_contra hnot
            -- wait: we are in the function definition, let's use `Finset.sum_subset` instead.
            exact False.elim (by
              rename_i hv_ne
              have hv_neq : v.1.1 ≠ negθ := fun h => hv_ne (by simp [h])
              exact hnot (((hs_mem v.1).mp v.2).resolve_left hv_neq).1)
          · intro _ _ _; exact Finset.mem_univ _
          · intro v₁ _ _ v₂ _ _ heq
            exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : b.support → ι) heq))
          · intro j _ hjf
            have hex : ∃ v : s, v.1.1 = j.1 := by
              by_contra h; exact hjf (by simp only [f, dite_eq_right h, zero_smul])
            refine ⟨hex.choose, Finset.mem_univ _, ?_, Subtype.ext hex.choose_spec⟩
            intro h0
            apply hjf
            simp only [f, hex, ↓reduceDIte]
            have hspec := hex.choose_spec
            rwa [hspec] at h0
          · intro v _ hv_ne
            have hv_neq : v.1.1 ≠ negθ := fun h => hv_ne (by simp [h])
            have hex : ∃ w : s, w.1.1 = v.1.1 := ⟨v, rfl⟩
            have hch : hex.choose = v := Subtype.ext (Subtype.ext hex.choose_spec)
            simp [f, hch, hv_neq]
        have hf0 := Fintype.linearIndependent_iff.mp b.linearIndepOn_root f hf_sum ⟨u.1.1, hmem'.1⟩
        have hex : ∃ v : s, v.1.1 = u.1.1 := ⟨u, rfl⟩
        have hch : hex.choose = u := Subtype.ext (Subtype.ext hex.choose_spec)
        simpa [f, hex, hch, hu] using hf0
    linearIndepOn_coroot := by
      change LinearIndependent ℤ (fun u : s => P.coroot u.1.1)
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum_eq : g ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ • P.coroot negθ +
          ∑ u : s, (if u.1.1 = negθ then (0 : ℤ) else g u) • P.coroot u.1.1 = 0 := by
        rw [← hg]
        let u0 : s := ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
        simp only [u0, ↓reduceIte, zero_smul, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun u hu => ?_
        have hne : u.1.1 ≠ negθ := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext (Subtype.ext h))
        simp [hne]
      have hcoord_i : g ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ * (-corootCoeff b θ i) = 0 := by
        let i' : b.flip.support := ⟨i.1, i.2⟩
        have hrepr : b.flip.toWeightBasisInt.repr (g ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ • P.flip.rootSpanMem ℤ negθ +
            ∑ u : s, (if u.1.1 = negθ then (0 : ℤ) else g u) • P.flip.rootSpanMem ℤ u.1.1) i' = 0 := by
          have h0 : g ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ • P.flip.rootSpanMem ℤ negθ +
              ∑ u : s, (if u.1.1 = negθ then (0 : ℤ) else g u) • P.flip.rootSpanMem ℤ u.1.1 = 0 :=
            Subtype.ext (by simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul]; exact hsum_eq)
          rw [h0, map_zero, zero_apply]
        rw [map_add, map_zsmul, map_sum, add_apply, smul_apply, smul_eq_mul,
          _root_.sum_apply] at hrepr
        have hrest0 : ∑ u : s,
            b.flip.toWeightBasisInt.repr ((if u.1.1 = negθ then (0 : ℤ) else g u) • P.flip.rootSpanMem ℤ u.1.1) i' = 0 := by
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [map_zsmul, smul_apply, smul_eq_mul]
          by_cases hu : u.1.1 = negθ
          · simp [hu]
          · have hmem' := ((hs_mem u.1).mp u.2).resolve_left hu
            change (if u.1.1 = negθ then 0 else g u) * corootCoeff b u.1.1 i = 0
            have hu_eq : corootCoeff b u.1.1 i = rootCoeff b.flip (⟨u.1.1, hmem'.1⟩ : b.flip.support).1 i' := rfl
            rw [hu_eq, rootCoeff_of_mem_support]
            have hne' : i' ≠ ⟨u.1.1, hmem'.1⟩ := fun h => hmem'.2 (congrArg Subtype.val h.symm)
            simp [hne']
        rw [hrest0, add_zero] at hrepr
        change g _ * rootCoeff b.flip (P.flip.reflectionPerm θ θ) i' = 0 at hrepr
        rwa [rootCoeff_neg] at hrepr
      have hg0 : g ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ = 0 :=
        (mul_eq_zero.mp hcoord_i).resolve_right (by omega)
      rw [hg0, zero_smul, zero_add] at hsum_eq
      intro u
      by_cases hu : u.1.1 = negθ
      · have : u = ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ := Subtype.ext (Subtype.ext hu)
        rw [this]; exact hg0
      · have hmem' := ((hs_mem u.1).mp u.2).resolve_left hu
        let f : b.support → ℤ := fun j =>
          if hj : ∃ v : s, v.1.1 = j.1 then
            (if j.1 = negθ then 0 else g hj.choose)
          else 0
        have hf_sum : ∑ j : b.support, f j • P.coroot j.1 = 0 := by
          rw [← hsum_eq]
          symm
          refine Finset.sum_bij_ne_zero (fun v _ _ => ⟨v.1.1, ?_⟩) ?_ ?_ ?_ ?_
          · by_contra hnot
            rename_i hv_ne
            have hv_neq : v.1.1 ≠ negθ := fun h => hv_ne (by simp [h])
            exact hnot (((hs_mem v.1).mp v.2).resolve_left hv_neq).1
          · intro _ _ _; exact Finset.mem_univ _
          · intro v₁ _ _ v₂ _ _ heq
            exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : b.support → ι) heq))
          · intro j _ hjf
            have hex : ∃ v : s, v.1.1 = j.1 := by
              by_contra h; exact hjf (by simp only [f, dite_eq_right h, zero_smul])
            refine ⟨hex.choose, Finset.mem_univ _, ?_, Subtype.ext hex.choose_spec⟩
            intro h0
            apply hjf
            simp only [f, hex, ↓reduceDIte]
            have hspec := hex.choose_spec
            rwa [hspec] at h0
          · intro v _ hv_ne
            have hv_neq : v.1.1 ≠ negθ := fun h => hv_ne (by simp [h])
            have hex : ∃ w : s, w.1.1 = v.1.1 := ⟨v, rfl⟩
            have hch : hex.choose = v := Subtype.ext (Subtype.ext hex.choose_spec)
            simp [f, hch, hv_neq]
        have hf0 := Fintype.linearIndependent_iff.mp b.linearIndepOn_coroot f hf_sum ⟨u.1.1, hmem'.1⟩
        have hex : ∃ v : s, v.1.1 = u.1.1 := ⟨u, rfl⟩
        have hch : hex.choose = u := Subtype.ext (Subtype.ext hex.choose_spec)
        simpa [f, hex, hch, hu] using hf0
    root_mem_or_neg_mem := fun α => by
      -- For `u ∈ Ψ` with `b.IsPos u`, `rootCoeff b u i ∈ {0, rootCoeff b θ i}`.
      have hpos_case : ∀ u : Ψ, b.IsPos u.1 →
          P_Ψ.root u ∈ AddSubmonoid.closure (P_Ψ.root '' s) ∨
          -P_Ψ.root u ∈ AddSubmonoid.closure (P_Ψ.root '' s) := by
        intro u hu_pos
        have hnn_i : 0 ≤ rootCoeff b u.1 i := rootCoeff_nonneg_of_isPos b hu_pos i
        have hle_i : rootCoeff b u.1 i ≤ rootCoeff b θ i :=
          rootCoeff_le_highestRootOfComp b (Subsingleton.elim _ _) i
        have hdvd_i : rootCoeff b θ i ∣ rootCoeff b u.1 i := u.2
        have hcases : rootCoeff b u.1 i = 0 ∨ rootCoeff b u.1 i = rootCoeff b θ i := by
          obtain ⟨m, hm⟩ := hdvd_i
          have hm0 : 0 ≤ m := by nlinarith
          have hm1 : m ≤ 1 := by nlinarith
          have : m = 0 ∨ m = 1 := by omega
          rcases this with rfl | rfl <;> omega
        rcases hcases with h0 | heq_c
        · left
          change P.root u.1 ∈ _
          rw [root_eq_sum_rootCoeff b u.1]
          refine AddSubmonoid.sum_mem _ fun j _ => ?_
          by_cases hji : j = i
          · subst hji; rw [h0, zero_smul]; exact zero_mem _
          · have hnn := rootCoeff_nonneg_of_isPos b hu_pos j
            have hjΨ : j.1 ∈ Ψ := by
              change rootCoeff b θ i ∣ rootCoeff b j.1 i
              rw [rootCoeff_of_mem_support]; simp [Ne.symm hji]
            have hmem : P.root j.1 ∈ P_Ψ.root '' s :=
              ⟨⟨j.1, hjΨ⟩, (hs_mem _).mpr (Or.inr ⟨j.2, fun h => hji (Subtype.ext h)⟩), rfl⟩
            rw [← Int.toNat_of_nonneg hnn, natCast_zsmul]
            exact nsmul_mem (AddSubmonoid.subset_closure hmem) _
        · right
          -- `-P.root u.1 = P.root negθ + ∑_{j ≠ i} (rootCoeff b θ j - rootCoeff b u.1 j) • P.root j`.
          have hneg_eq : -P.root u.1 = P.root negθ +
              ∑ j : b.support, (rootCoeff b θ j - rootCoeff b u.1 j) • P.root j.1 := by
            rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
              root_eq_sum_rootCoeff b θ, root_eq_sum_rootCoeff b u.1]
            simp only [sub_smul, Finset.sum_sub_distrib]
            abel
          change -P.root u.1 ∈ _
          rw [hneg_eq]
          refine AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure
            ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self .., rfl⟩) (AddSubmonoid.sum_mem _ fun j _ => ?_)
          by_cases hji : j = i
          · subst hji; rw [heq_c, sub_self, zero_smul]; exact zero_mem _
          · have hnn : 0 ≤ rootCoeff b θ j - rootCoeff b u.1 j := by
              have hle : rootCoeff b u.1 j ≤ rootCoeff b θ j :=
                rootCoeff_le_highestRootOfComp b (Subsingleton.elim _ _ : u.1 ∈ compRoots b C₀) j
              omega
            have hjΨ : j.1 ∈ Ψ := by
              change rootCoeff b θ i ∣ rootCoeff b j.1 i
              rw [rootCoeff_of_mem_support]; simp [Ne.symm hji]
            have hmem : P.root j.1 ∈ P_Ψ.root '' s :=
              ⟨⟨j.1, hjΨ⟩, (hs_mem _).mpr (Or.inr ⟨j.2, fun h => hji (Subtype.ext h)⟩), rfl⟩
            rw [← Int.toNat_of_nonneg hnn, natCast_zsmul]
            exact nsmul_mem (AddSubmonoid.subset_closure hmem) _
      let := P.indexNeg
      rcases RootPairing.Base.IsPos.or_neg b α.1 with hpos | hneg
      · exact hpos_case α hpos
      · have hnegΨ : P.reflectionPerm α.1 α.1 ∈ Ψ :=
          hΨ.neg_mem α.2 (by rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])
        have hneg_eq : P_Ψ.root ⟨P.reflectionPerm α.1 α.1, hnegΨ⟩ = -P_Ψ.root α := by
          change P.root (P.reflectionPerm α.1 α.1) = -P.root α
          rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
        rcases hpos_case ⟨P.reflectionPerm α.1 α.1, hnegΨ⟩ hneg with h1 | h2
        · exact Or.inr (by rwa [hneg_eq] at h1)
        · exact Or.inl (by rwa [hneg_eq, neg_neg] at h2)
    coroot_mem_or_neg_mem := fun α => by
      have hpos_case : ∀ u : Ψ, b.IsPos u.1 →
          P_Ψ.coroot u ∈ AddSubmonoid.closure (P_Ψ.coroot '' s) ∨
          -P_Ψ.coroot u ∈ AddSubmonoid.closure (P_Ψ.coroot '' s) := by
        intro u hu_pos
        have hnn_i : 0 ≤ rootCoeff b u.1 i := rootCoeff_nonneg_of_isPos b hu_pos i
        have hle_i : rootCoeff b u.1 i ≤ rootCoeff b θ i :=
          rootCoeff_le_highestRootOfComp b (Subsingleton.elim _ _) i
        have hdvd_i : rootCoeff b θ i ∣ rootCoeff b u.1 i := u.2
        have hcases : rootCoeff b u.1 i = 0 ∨ rootCoeff b u.1 i = rootCoeff b θ i := by
          obtain ⟨m, hm⟩ := hdvd_i
          have hm0 : 0 ≤ m := by nlinarith
          have hm1 : m ≤ 1 := by nlinarith
          have : m = 0 ∨ m = 1 := by omega
          rcases this with rfl | rfl <;> omega
        rcases hcases with h0 | heq_c
        · left
          change P.coroot u.1 ∈ _
          rw [coroot_eq_sum_corootCoeff b u.1]
          refine AddSubmonoid.sum_mem _ fun j _ => ?_
          by_cases hji : j = i
          · subst hji
            have hc0 : corootCoeff b u.1 j = 0 := by
              have hrel := rootForm_mul_corootCoeff b u.1 j
              rw [h0, zero_mul] at hrel
              have hLpos : P.RootForm (P.root u.1) (P.root u.1) ≠ 0 := by
                obtain ⟨r, hr, hreq⟩ := (P.posRootForm ℤ).exists_pos_eq u.1
                have : P.RootForm (P.root u.1) (P.root u.1) = r := by
                  simpa [RootPairing.posRootForm] using hreq.symm
                omega
              exact (mul_eq_zero.mp hrel).resolve_left hLpos
            rw [hc0, zero_smul]; exact zero_mem _
          · have hnn := corootCoeff_nonneg_of_isPos b hu_pos j
            have hjΨ : j.1 ∈ Ψ := by
              change rootCoeff b θ i ∣ rootCoeff b j.1 i
              rw [rootCoeff_of_mem_support]; simp [Ne.symm hji]
            have hmem : P.coroot j.1 ∈ P_Ψ.coroot '' s :=
              ⟨⟨j.1, hjΨ⟩, (hs_mem _).mpr (Or.inr ⟨j.2, fun h => hji (Subtype.ext h)⟩), rfl⟩
            rw [← Int.toNat_of_nonneg hnn, natCast_zsmul]
            exact nsmul_mem (AddSubmonoid.subset_closure hmem) _
        · right
          -- Use `L θ = k * L u` (`k ≥ 1`) so `-P.coroot u = k • P.coroot negθ + ∑_{j ≠ i} (k * c_j^∨ - corootCoeff u j) • P.coroot j`.
          obtain ⟨k, hk_pos, hk_eq⟩ := hL_dvd u.1
          have hLu_pos : 0 < P.RootForm (P.root u.1) (P.root u.1) := by
            obtain ⟨r, hr, hreq⟩ := (P.posRootForm ℤ).exists_pos_eq u.1
            have : P.RootForm (P.root u.1) (P.root u.1) = r := by
              simpa [RootPairing.posRootForm] using hreq.symm
            omega
          have hdiff_nn : ∀ j : b.support, 0 ≤ (k : ℤ) * corootCoeff b θ j - corootCoeff b u.1 j := by
            intro j
            have hrel_θ := rootForm_mul_corootCoeff b θ j
            have hrel_u := rootForm_mul_corootCoeff b u.1 j
            have hLj_pos : 0 < P.RootForm (P.root j.1) (P.root j.1) := by
              obtain ⟨r, hr, hreq⟩ := (P.posRootForm ℤ).exists_pos_eq j.1
              have : P.RootForm (P.root j.1) (P.root j.1) = r := by
                simpa [RootPairing.posRootForm] using hreq.symm
              omega
            have hle : rootCoeff b u.1 j ≤ rootCoeff b θ j :=
              rootCoeff_le_highestRootOfComp b (Subsingleton.elim _ _ : u.1 ∈ compRoots b C₀) j
            have hmul : P.RootForm (P.root u.1) (P.root u.1) *
                ((k : ℤ) * corootCoeff b θ j - corootCoeff b u.1 j) =
                (rootCoeff b θ j - rootCoeff b u.1 j) * P.RootForm (P.root j.1) (P.root j.1) := by
              rw [hk_eq] at hrel_θ
              linear_combination hrel_θ - hrel_u
            have hrhs : 0 ≤ (rootCoeff b θ j - rootCoeff b u.1 j) * P.RootForm (P.root j.1) (P.root j.1) :=
              mul_nonneg (by omega) (le_of_lt hLj_pos)
            nlinarith
          have hdiff_i0 : (k : ℤ) * corootCoeff b θ i - corootCoeff b u.1 i = 0 := by
            have hrel_θ := rootForm_mul_corootCoeff b θ i
            have hrel_u := rootForm_mul_corootCoeff b u.1 i
            have hmul : P.RootForm (P.root u.1) (P.root u.1) *
                ((k : ℤ) * corootCoeff b θ i - corootCoeff b u.1 i) = 0 := by
              rw [hk_eq] at hrel_θ
              rw [heq_c] at hrel_u
              linear_combination hrel_θ - hrel_u
            exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hLu_pos)
          have hneg_eq : -P.coroot u.1 = (k : ℕ) • P.coroot negθ +
              ∑ j : b.support, ((k : ℤ) * corootCoeff b θ j - corootCoeff b u.1 j) • P.coroot j.1 := by
            rw [coroot_reflectionPerm_self,
              coroot_eq_sum_corootCoeff b θ, coroot_eq_sum_corootCoeff b u.1]
            simp only [sub_smul, Finset.sum_sub_distrib, smul_neg, ← natCast_zsmul, Finset.smul_sum,
              mul_smul]
            abel
          change -P.coroot u.1 ∈ _
          rw [hneg_eq]
          have hnegθ_cl : P.coroot negθ ∈ AddSubmonoid.closure (P_Ψ.coroot '' s) :=
            AddSubmonoid.subset_closure ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self .., rfl⟩
          refine AddSubmonoid.add_mem _ (nsmul_mem hnegθ_cl k)
            (AddSubmonoid.sum_mem _ fun j _ => ?_)
          by_cases hji : j = i
          · subst hji; rw [hdiff_i0, zero_smul]; exact zero_mem _
          · have hjΨ : j.1 ∈ Ψ := by
              change rootCoeff b θ i ∣ rootCoeff b j.1 i
              rw [rootCoeff_of_mem_support]; simp [Ne.symm hji]
            have hmem : P.coroot j.1 ∈ P_Ψ.coroot '' s :=
              ⟨⟨j.1, hjΨ⟩, (hs_mem _).mpr (Or.inr ⟨j.2, fun h => hji (Subtype.ext h)⟩), rfl⟩
            rw [← Int.toNat_of_nonneg (hdiff_nn j), natCast_zsmul]
            exact nsmul_mem (AddSubmonoid.subset_closure hmem) _
      let := P.indexNeg
      rcases RootPairing.Base.IsPos.or_neg b α.1 with hpos | hneg
      · exact hpos_case α hpos
      · have hnegΨ : P.reflectionPerm α.1 α.1 ∈ Ψ :=
          hΨ.neg_mem α.2 (by rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])
        have hneg_eq : P_Ψ.coroot ⟨P.reflectionPerm α.1 α.1, hnegΨ⟩ = -P_Ψ.coroot α := by
          change P.coroot (P.reflectionPerm α.1 α.1) = -P.coroot α
          exact coroot_reflectionPerm_self P α.1
        rcases hpos_case ⟨P.reflectionPerm α.1 α.1, hnegΨ⟩ hneg with h1 | h2
        · exact Or.inr (by rwa [hneg_eq] at h1)
        · exact Or.inl (by rwa [hneg_eq, neg_neg] at h2) }

/-- Exact membership criterion for `subsystemRootSpan P (extSubsystem b C₀ i)`:
`x ∈ ℤΨ_i ↔ c_i ∣ repr_i(x)`. -/
lemma mem_extSubsystem_rootSpan_iff (b : P.Base) (C₀ : Component b) (i : b.support)
    (u : P.rootSpan ℤ) :
    u.1 ∈ subsystemRootSpan P (extSubsystem b C₀ i) ↔
      rootCoeff b (highestRootOfComp b C₀) i ∣ b.toWeightBasisInt.repr u i := by
  classical
  let θ := highestRootOfComp b C₀
  let c := rootCoeff b θ i
  constructor
  · intro hu
    have hdiv : ∀ v ∈ subsystemRootSpan P (extSubsystem b C₀ i),
        ∀ hv : v ∈ P.rootSpan ℤ, c ∣ b.toWeightBasisInt.repr ⟨v, hv⟩ i := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨γ, hγ, rfl⟩ hv'; exact hγ
      · intro hv'; change c ∣ b.toWeightBasisInt.repr 0 i; simp
      · intro v₁ v₂ h1 h2 ih1 ih2 hv'
        have hv1 : v₁ ∈ P.rootSpan ℤ := subsystemRootSpan_le_rootSpan P _ h1
        have hv2 : v₂ ∈ P.rootSpan ℤ := subsystemRootSpan_le_rootSpan P _ h2
        have : (⟨v₁ + v₂, hv'⟩ : P.rootSpan ℤ) = ⟨v₁, hv1⟩ + ⟨v₂, hv2⟩ := rfl
        rw [this, map_add, add_apply]; exact dvd_add (ih1 hv1) (ih2 hv2)
      · intro r v₁ h1 ih1 hv'
        have hv1 : v₁ ∈ P.rootSpan ℤ := subsystemRootSpan_le_rootSpan P _ h1
        have : (⟨r • v₁, hv'⟩ : P.rootSpan ℤ) = r • ⟨v₁, hv1⟩ := rfl
        rw [this, map_smul, smul_apply, smul_eq_mul]; exact dvd_mul_of_dvd_right (ih1 hv1) r
    exact hdiv u.1 hu u.2
  · rintro ⟨m, hm⟩
    have hθ_mem : P.root θ ∈ subsystemRootSpan P (extSubsystem b C₀ i) :=
      Submodule.subset_span ⟨θ, dvd_rfl, rfl⟩
    have hdiff : u.1 - m • P.root θ ∈ subsystemRootSpan P (extSubsystem b C₀ i) := by
      have hsum := congrArg Subtype.val (b.toWeightBasisInt.sum_repr u)
      simp only [Submodule.coe_sum, SetLike.val_smul, RootPairing.Base.coe_toWeightBasisInt_apply] at hsum
      rw [← hsum, root_eq_sum_rootCoeff b θ, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [← mul_smul, ← sub_smul]
      by_cases hji : j = i
      · subst hji; rw [hm, mul_comm, sub_self, zero_smul]; exact zero_mem _
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, ?_, rfl⟩)
        rw [extSubsystem, Set.mem_ofPred_eq, rootCoeff_of_mem_support]; simp [Ne.symm hji]
    have heq : u.1 = (u.1 - m • P.root θ) + m • P.root θ := by abel
    rw [heq]
    exact Submodule.add_mem _ hdiff (Submodule.smul_mem _ m hθ_mem)

/-- Exact membership criterion for `subsystemCorootSpan P (extSubsystem b C₀ i)`:
`y ∈ ℤΨ_i^∨ ↔ c_i^∨ ∣ repr_i^∨(y)`. -/
lemma mem_extSubsystem_corootSpan_iff (b : P.Base) [Subsingleton (Component b)] (C₀ : Component b)
    (i : b.support) (u : P.corootSpan ℤ) :
    u.1 ∈ subsystemCorootSpan P (extSubsystem b C₀ i) ↔
      corootCoeff b (highestRootOfComp b C₀) i ∣ b.flip.toWeightBasisInt.repr u i := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let θ := highestRootOfComp b C₀
  let c' := corootCoeff b θ i
  -- Key: for any `γ ∈ extSubsystem b C₀ i`, `c' ∣ corootCoeff b γ i`.
  have hdvd_coroot : ∀ γ ∈ extSubsystem b C₀ i, c' ∣ corootCoeff b γ i := by
    intro γ hγ
    -- `L_θ = k * L_γ` for a positive integer `k`.
    let t := compDynkinType b C₀
    let e := compEquiv b C₀
    obtain ⟨j, hj⟩ := exists_mem_compSupport_rootForm_eq b (Subsingleton.elim _ _ : γ ∈ compRoots b C₀)
    let m : Fin t.rank := e.symm j
    have hm_eq : P.RootForm (P.root γ) (P.root γ) = P.RootForm (P.root (e m).1.1) (P.root (e m).1.1) := by
      simpa [m] using hj
    have hcoeff_r := (highestRootOfComp_coeffs_eq b C₀).2 m
    have hcoeff_c := (highestRootOfComp_coeffs_eq b C₀).1 m
    have hrel_m := rootForm_mul_corootCoeff b θ (e m).1
    have hdm := SimpleDynkinType.dualSymmetriser_mul_highestCorootCoeff (compDynkinType_isCanonical b C₀) m
    have hcm_pos : (0 : ℤ) < (t.highestCorootCoeff m : ℤ) := by
      have h1 : 0 < rootCoeff b θ (e m).1 :=
        rootCoeff_pos_of_dominant b (highestRootOfComp_mem b C₀) (isPos_highestRootOfComp b C₀)
          (pairing_highestRootOfComp_nonneg b C₀) (e m)
      have h3 : (t.dualSymmetriser m : ℤ) * (t.highestCorootCoeff m : ℤ) = (t.highestRootCoeff m : ℤ) := by
        exact_mod_cast hdm
      have hd : (0 : ℤ) < (t.dualSymmetriser m : ℤ) := Nat.cast_pos.mpr (SimpleDynkinType.dualSymmetriser_pos t m)
      nlinarith
    have hLθ_eq : P.RootForm (P.root θ) (P.root θ) =
        (t.dualSymmetriser m : ℤ) * P.RootForm (P.root γ) (P.root γ) := by
      rw [hm_eq]; rw [hcoeff_r, hcoeff_c] at hrel_m
      have hdmZ : (t.dualSymmetriser m : ℤ) * (t.highestCorootCoeff m : ℤ) = (t.highestRootCoeff m : ℤ) := by
        exact_mod_cast hdm
      have hmul : P.RootForm (P.root θ) (P.root θ) * (t.highestCorootCoeff m : ℤ) =
          ((t.dualSymmetriser m : ℤ) * P.RootForm (P.root (e m).1.1) (P.root (e m).1.1)) *
            (t.highestCorootCoeff m : ℤ) := by
        calc P.RootForm (P.root θ) (P.root θ) * (t.highestCorootCoeff m : ℤ)
            = (t.highestRootCoeff m : ℤ) * P.RootForm (P.root (e m).1.1) (P.root (e m).1.1) := hrel_m
          _ = ((t.dualSymmetriser m : ℤ) * (t.highestCorootCoeff m : ℤ)) *
                P.RootForm (P.root (e m).1.1) (P.root (e m).1.1) := by rw [← hdmZ]
          _ = _ := by ring
      exact mul_right_cancel₀ (ne_of_gt hcm_pos) hmul
    obtain ⟨q, hq⟩ := hγ
    have hq' : rootCoeff b γ i = rootCoeff b θ i * q := hq
    have hrel_θi := rootForm_mul_corootCoeff b θ i
    have hrel_γi := rootForm_mul_corootCoeff b γ i
    have hLγ_pos : 0 < P.RootForm (P.root γ) (P.root γ) := by
      obtain ⟨r, hr, hreq⟩ := (P.posRootForm ℤ).exists_pos_eq γ
      have : P.RootForm (P.root γ) (P.root γ) = r := by simpa [RootPairing.posRootForm] using hreq.symm
      omega
    refine ⟨q * (t.dualSymmetriser m : ℤ), ?_⟩
    have hmul : P.RootForm (P.root γ) (P.root γ) * corootCoeff b γ i =
        P.RootForm (P.root γ) (P.root γ) * (c' * (q * (t.dualSymmetriser m : ℤ))) := by
      dsimp only [c']
      rw [hLθ_eq] at hrel_θi
      rw [hrel_γi, hq']
      linear_combination -q * hrel_θi
    exact mul_left_cancel₀ (ne_of_gt hLγ_pos) hmul
  let i' : b.flip.support := ⟨i.1, i.2⟩
  constructor
  · intro hu
    have hdiv : ∀ v ∈ subsystemCorootSpan P (extSubsystem b C₀ i),
        ∀ hv : v ∈ P.flip.rootSpan ℤ, c' ∣ b.flip.toWeightBasisInt.repr ⟨v, hv⟩ i' := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨γ, hγ, rfl⟩ hv'; exact hdvd_coroot γ hγ
      · intro hv'
        have hz : b.flip.toWeightBasisInt.repr (0 : P.flip.rootSpan ℤ) i' = 0 := by rw [map_zero]; rfl
        change c' ∣ b.flip.toWeightBasisInt.repr (0 : P.flip.rootSpan ℤ) i'
        rw [hz]; exact dvd_zero _
      · intro v₁ v₂ h1 h2 ih1 ih2 hv'
        have hv1 : v₁ ∈ P.flip.rootSpan ℤ := subsystemCorootSpan_le_corootSpan P _ h1
        have hv2 : v₂ ∈ P.flip.rootSpan ℤ := subsystemCorootSpan_le_corootSpan P _ h2
        have : (⟨v₁ + v₂, hv'⟩ : P.flip.rootSpan ℤ) = ⟨v₁, hv1⟩ + ⟨v₂, hv2⟩ := rfl
        rw [this, map_add, add_apply]; exact dvd_add (ih1 hv1) (ih2 hv2)
      · intro r v₁ h1 ih1 hv'
        have hv1 : v₁ ∈ P.flip.rootSpan ℤ := subsystemCorootSpan_le_corootSpan P _ h1
        have : (⟨r • v₁, hv'⟩ : P.flip.rootSpan ℤ) = r • ⟨v₁, hv1⟩ := rfl
        rw [this, map_smul, smul_apply, smul_eq_mul]; exact dvd_mul_of_dvd_right (ih1 hv1) r
    exact hdiv u.1 hu u.2
  · rintro ⟨m, hm⟩
    have hθ_mem : P.coroot θ ∈ subsystemCorootSpan P (extSubsystem b C₀ i) :=
      Submodule.subset_span ⟨θ, dvd_rfl, rfl⟩
    have hdiff : u.1 - m • P.coroot θ ∈ subsystemCorootSpan P (extSubsystem b C₀ i) := by
      have hsum := congrArg Subtype.val (b.flip.toWeightBasisInt.sum_repr u)
      simp only [Submodule.coe_sum, SetLike.val_smul] at hsum
      have hcoe : ∀ j : b.support, (b.flip.toWeightBasisInt j).1 = P.coroot j.1 := fun j => by
        erw [RootPairing.Base.coe_toWeightBasisInt_apply]; rfl
      have hsum' : ∑ j : b.support, b.flip.toWeightBasisInt.repr u j • P.coroot j.1 = u.1 := by
        convert hsum using 1
        refine Finset.sum_congr rfl fun j _ => by rw [hcoe j]
      rw [← hsum', coroot_eq_sum_corootCoeff b θ, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [← mul_smul, ← sub_smul]
      by_cases hji : j = i
      · subst hji; rw [hm, mul_comm, sub_self, zero_smul]; exact zero_mem _
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, ?_, rfl⟩)
        rw [extSubsystem, Set.mem_ofPred_eq, rootCoeff_of_mem_support]; simp [Ne.symm hji]
    have heq : u.1 = (u.1 - m • P.coroot θ) + m • P.coroot θ := by abel
    rw [heq]
    exact Submodule.add_mem _ hdiff (Submodule.smul_mem _ m hθ_mem)

/-- If prime `p ∤ c_i`, then `ℤΦ ⧸ ℤΨ_i` has no `p`-torsion. -/
lemma no_p_torsion_ext_rootSpan (b : P.Base) (C₀ : Component b) (i : b.support)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ ((p : ℤ) ∣ rootCoeff b (highestRootOfComp b C₀) i))
    {x : X} (hx : x ∈ P.rootSpan ℤ) (hpx : p • x ∈ subsystemRootSpan P (extSubsystem b C₀ i)) :
    x ∈ subsystemRootSpan P (extSubsystem b C₀ i) := by
  rw [mem_extSubsystem_rootSpan_iff b C₀ i ⟨x, hx⟩]
  have hp_dvd : rootCoeff b (highestRootOfComp b C₀) i ∣
      (p : ℤ) * b.toWeightBasisInt.repr ⟨x, hx⟩ i := by
    have h1 := (mem_extSubsystem_rootSpan_iff b C₀ i ⟨p • x, (P.rootSpan ℤ).nsmul_mem hx p⟩).mp hpx
    have heq : (⟨p • x, (P.rootSpan ℤ).nsmul_mem hx p⟩ : P.rootSpan ℤ) = p • ⟨x, hx⟩ := rfl
    rw [heq, map_nsmul, FunLike.coe_smul, Pi.smul_apply, nsmul_eq_mul] at h1
    exact h1
  have hcop : IsCoprime (rootCoeff b (highestRootOfComp b C₀) i) (p : ℤ) := by
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    exact (hprime.coprime_iff_not_dvd.mpr hndvd).symm
  exact hcop.dvd_of_dvd_mul_left hp_dvd

/-- If prime `p ∤ c_i^∨`, then `ℤΦ^∨ ⧸ ℤΨ_i^∨` has no `p`-torsion. -/
lemma no_p_torsion_ext_corootSpan (b : P.Base) [Subsingleton (Component b)] (C₀ : Component b)
    (i : b.support) {p : ℕ} (hp : p.Prime)
    (hndvd : ¬ ((p : ℤ) ∣ corootCoeff b (highestRootOfComp b C₀) i))
    {y : Y} (hy : y ∈ P.corootSpan ℤ) (hpy : p • y ∈ subsystemCorootSpan P (extSubsystem b C₀ i)) :
    y ∈ subsystemCorootSpan P (extSubsystem b C₀ i) := by
  let i' : b.flip.support := ⟨i.1, i.2⟩
  have hy' : y ∈ P.flip.rootSpan ℤ := hy
  rw [mem_extSubsystem_corootSpan_iff b C₀ i ⟨y, hy⟩]
  have hp_dvd : corootCoeff b (highestRootOfComp b C₀) i ∣
      (p : ℤ) * b.flip.toWeightBasisInt.repr ⟨y, hy'⟩ i' := by
    have h1 : corootCoeff b (highestRootOfComp b C₀) i ∣
        b.flip.toWeightBasisInt.repr ⟨p • y, (P.flip.rootSpan ℤ).nsmul_mem hy' p⟩ i' :=
      (mem_extSubsystem_corootSpan_iff b C₀ i ⟨p • y, (P.corootSpan ℤ).nsmul_mem hy p⟩).mp hpy
    have heq : (⟨p • y, (P.flip.rootSpan ℤ).nsmul_mem hy' p⟩ : P.flip.rootSpan ℤ) = p • ⟨y, hy'⟩ := rfl
    rw [heq, map_nsmul, FunLike.coe_smul, Pi.smul_apply, nsmul_eq_mul] at h1
    exact h1
  have hcop : IsCoprime (corootCoeff b (highestRootOfComp b C₀) i) (p : ℤ) := by
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    exact (hprime.coprime_iff_not_dvd.mpr hndvd).symm
  exact hcop.dvd_of_dvd_mul_left hp_dvd

end BorelDeSiebenthal

end GroupScheme

end AlgebraicGeometry
