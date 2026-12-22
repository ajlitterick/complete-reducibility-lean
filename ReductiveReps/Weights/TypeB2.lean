import ReductiveReps.Weights.PlaneSets
import ReductiveReps.Weights.NonsplitTensor

/-!
# Alternating forms for groups of type `B_2` in characteristic `5`

Let `G` be a semisimple group of type `B_2` in characteristic `5`, and let `B` be a simple module of dimension `5` with a nondegenerate invariant form.

* `isSemisimple_of_odd`: a module `V` of dimension at most `27` with a nondegenerate invariant alternating form, such that `V ⊗ B` is semisimple, is semisimple if
  its weights have odd coordinates. The condition on `V ⊗ B` is necessary.
* `two_mul_le_of_B2`: if all modules of dimension less than `14` are semisimple, `V` has a nondegenerate invariant alternating form, and `V ⊗ B` is semisimple but
  `V` is not, then `dim V ≥ 28`.
-/

universe u v

open CategoryTheory AlgebraicGeometry TensorProduct LatticeIntervals RootPairing.TypeB ClassicalRoots PlaneWeights Matrix

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
  {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

section Dual

include hT in
/-- The weights of the dual module. -/
theorem wt_dual (hρ : IsRational ρ) {μ : CharLattice k I} (hμ : wt I ρ.dual μ ≠ ⊥) : wt I ρ (-μ) ≠ ⊥ := by
  obtain ⟨φ, hφ, hφ0⟩ := (wt I ρ.dual μ).ne_bot_iff.1 hμ
  obtain ⟨ν, v, hv, hv0⟩ : ∃ ν, ∃ v ∈ wt I ρ ν, φ v ≠ 0 := by
    by_contra! h0
    refine hφ0 (LinearMap.ext fun v => ?_)
    have h7 : v ∈ ⨆ ν, wt I ρ ν := by rw [iSup_wt_eq_top hT.isTorus hρ]; trivial
    induction h7 using Submodule.iSup_induction' with
    | mem β w hw => exact h0 β w hw
    | zero => rw [map_zero, map_zero]
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  have h1 : μ + ν = 0 := by
    refine torusVal_injective hT.isTorus (MonoidHom.ext fun t => ?_)
    have h2 := LinearMap.congr_fun (hφ t.1 (kills_torusPts t)) (ρ t.1 v)
    have h3 : ρ.dual t.1 φ (ρ t.1 v) = φ v := by
      change φ (ρ t.1⁻¹ (ρ t.1 v)) = φ v
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [h3, hv t.1 (kills_torusPts t), map_smul, LinearMap.smul_apply, ← torusVal_apply, ← torusVal_apply, smul_smul, smul_eq_mul, mul_comm (torusVal ν t),
      ← torusVal_add] at h2
    have h4 : torusVal (0 : CharLattice k I) t = 1 := by rw [torusVal_apply, ofAdd_zero, map_one]
    rw [h4]
    exact mul_right_cancel₀ hv0 (h2.symm.trans (one_mul _).symm)
  rw [neg_eq_of_add_eq_zero_right h1]
  exact (Submodule.ne_bot_iff _).2 ⟨v, hv, fun h => hv0 (by rw [h, map_zero])⟩

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
theorem noSub_dual (h : NoSub ρ) : NoSub ρ.dual := fun N hN => by
  rcases h N.dualCoannihilator (fun g w hw => (Submodule.mem_dualCoannihilator _).2 fun φ hφ => by
    have h1 := (Submodule.mem_dualCoannihilator _).1 hw _ (hN g⁻¹ φ hφ)
    change φ (ρ g⁻¹⁻¹ w) = 0 at h1
    rwa [inv_inv] at h1) with h1 | h1
  · right; rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := N), h1, Submodule.dualAnnihilator_bot]
  · left; rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := N), h1, Submodule.dualAnnihilator_top]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
/-- An isomorphism with the dual module gives a form. -/
theorem exists_form_of_equiv (e : V ≃ₗ[k] Module.Dual k V) (he : ∀ g v, e (ρ g v) = ρ.dual g (e v)) :
    ∃ g : LinearMap.BilinForm k V, (∀ x v w, g (ρ x v) (ρ x w) = g v w) ∧ g.Nondegenerate := by
  refine ⟨e.toLinearMap, fun x v w => ?_, fun v hv => ?_, fun w hw => ?_⟩
  · change e (ρ x v) (ρ x w) = e v w
    rw [he]
    change e v (ρ x⁻¹ (ρ x w)) = e v w
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
  · exact e.injective ((LinearMap.ext hv : e v = 0).trans (map_zero e).symm)
  · refine (Module.forall_dual_apply_eq_zero_iff k w).1 fun φ => ?_
    obtain ⟨v, rfl⟩ := e.surjective φ
    exact hw v

end Dual

variable {c : (reductiveRootDatum I hred hT).Base} {α : Fin (1 + 1) → rootSet I hT.isTorus}
  (h : IsTypeB (WeylGroup k I) (reductiveRootDatum I hred hT) c α)
  {B : Type*} [AddCommGroup B] [Module k B] [FiniteDimensional k B] {σ : Representation k (WithConv (A →ₐ[k] k)) B}

include h in
/-- A simple module with the weights `(±d, ±d)` has a nondegenerate invariant form. -/
theorem exists_form_of_four [CharP k 5] {s : ℕ} (hρ : IsRational ρ) (hP : NoSub ρ) (hdP : Module.finrank k V = 4)
    (hwP : ∀ x y, PWt hred hT ρ α x y ↔ |x| = 5 ^ s ∧ |y| = 5 ^ s) :
    ∃ g : LinearMap.BilinForm k V, (∀ x v w, g (ρ x v) (ρ x w) = g v w) ∧ g.Nondegenerate := by
  have hd : (0 : ℤ) < 5 ^ s := by positivity
  set y := lexCochar hred hT α 2 with hy
  have hyr : IsRegularCochar I hT.isTorus y := isRegular_lexCochar hred hT h le_rfl
  have hya : ∀ μ, y μ = 2 * cd hred hT α 0 μ + cd hred hT α 1 μ := fun μ => by rw [hy, lexCochar_apply]; norm_num
  have habs : |(5 : ℤ) ^ s| = 5 ^ s := abs_of_pos hd
  have habs' : |-(5 : ℤ) ^ s| = 5 ^ s := by rw [abs_neg, habs]
  obtain ⟨μ0, w0, a0, b0⟩ := (hwP (5 ^ s) (5 ^ s)).2 ⟨habs, habs⟩
  obtain ⟨μ1, w1, a1, b1⟩ := (hwP (5 ^ s) (-5 ^ s)).2 ⟨habs, habs'⟩
  obtain ⟨μ2, w2, a2, b2⟩ := (hwP (-5 ^ s) (5 ^ s)).2 ⟨habs', habs⟩
  obtain ⟨μ3, w3, a3, b3⟩ := (hwP (-5 ^ s) (-5 ^ s)).2 ⟨habs', habs'⟩
  have hc : ∀ ν, wt I ρ ν ≠ ⊥ → |cd hred hT α 0 ν| = 5 ^ s ∧ |cd hred hT α 1 ν| = 5 ^ s := fun ν hν => (hwP _ _).1 ⟨ν, hν, rfl, rfl⟩
  have htop : ∀ ν, wt I ρ ν ≠ ⊥ → ν ≠ μ0 → y ν < y μ0 := fun ν hν hne => by
    obtain ⟨h3, h4⟩ := hc ν hν
    rw [abs_eq hd.le] at h3 h4
    rw [hya, hya, a0, b0]
    by_contra h5
    exact hne (cd_ext hred hT h (by omega) (by omega))
  -- the form on `P`
  have hneg : ∀ ν, wt I ρ (-ν) ≠ ⊥ → wt I ρ ν ≠ ⊥ := fun ν hν => by
    obtain ⟨h3, h4⟩ := hc _ hν
    rw [map_neg, abs_neg] at h3 h4
    exact eq_wt_of_cd hred hT h ((hwP _ _).2 ⟨h3, h4⟩) rfl rfl
  have hdual0 : wt I ρ.dual μ0 ≠ ⊥ := by
    have : Nontrivial (Module.Dual k V) := Module.nontrivial_of_finrank_pos (R := k) (by rw [Subspace.dual_finrank_eq]; omega)
    obtain ⟨z, hz⟩ := exists_separates hT ρ.dual
    obtain ⟨ν, hν⟩ := exists_isTop hT hρ.dual hz
    obtain ⟨h3, h4⟩ := hc _ (hneg ν (wt_dual hT hρ hν.ne_bot))
    exact eq_wt_of_cd hred hT h (orbit_mem (planeSet hred hT h hρ.dual) ⟨ν, hν.ne_bot, rfl, rfl⟩ (5 ^ s, 5 ^ s)
      (Finset.mem_union_left _ (mem_four (habs.trans h3.symm) (habs.trans h4.symm)))) a0 b0
  obtain ⟨e, he⟩ := exists_equiv_of_isTop hred hT hρ hρ.dual hP (noSub_dual hP) hyr ⟨w0, htop⟩ ⟨hdual0, fun ν hν => htop ν (hneg ν (wt_dual hT hρ hν))⟩
  exact exists_form_of_equiv e he

include h in
/-- The case in which the weights of `P` are `(±d, ±d)` and those of `B` are `(±2d, 0)`, `(0, ±2d)` and `(0, 0)` for the same `d`. -/
theorem not_ss_of_same [CharP k 5] {s : ℕ} (hρ : IsRational ρ) (hσ : IsRational σ) (hP : NoSub ρ) (hB : NoSub σ) (hdP : Module.finrank k V = 4)
    (hdB : Module.finrank k B = 5) (hwP : ∀ x y, PWt hred hT ρ α x y ↔ |x| = 5 ^ s ∧ |y| = 5 ^ s)
    (hwB : ∀ x y, PWt hred hT σ α x y ↔ (x = 0 ∧ y = 0) ∨ (|x| = 2 * 5 ^ s ∧ y = 0) ∨ (x = 0 ∧ |y| = 2 * 5 ^ s))
    {f : LinearMap.BilinForm k B} (hf : ∀ x v w, f (σ x v) (σ x w) = f v w) (hfn : f.Nondegenerate) : ¬ (ρ.tprod σ).IsSemisimpleRepresentation := by
  have h2 : (2 : k) ≠ 0 := fun h0 => by
    have := (CharP.cast_eq_zero_iff k 5 2).1 (by exact_mod_cast h0); omega
  have h5 : (5 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 5
  obtain ⟨g, hg, hgn⟩ := exists_form_of_four hred hT h hρ hP hdP hwP
  have hd : (0 : ℤ) < 5 ^ s := by positivity
  set y := lexCochar hred hT α 2 with hy
  have hyr : IsRegularCochar I hT.isTorus y := isRegular_lexCochar hred hT h le_rfl
  have hya : ∀ μ, y μ = 2 * cd hred hT α 0 μ + cd hred hT α 1 μ := fun μ => by rw [hy, lexCochar_apply]; norm_num
  have habs : |(5 : ℤ) ^ s| = 5 ^ s := abs_of_pos hd
  have habs' : |-(5 : ℤ) ^ s| = 5 ^ s := by rw [abs_neg, habs]
  obtain ⟨μ0, w0, a0, b0⟩ := (hwP (5 ^ s) (5 ^ s)).2 ⟨habs, habs⟩
  obtain ⟨μ1, w1, a1, b1⟩ := (hwP (5 ^ s) (-5 ^ s)).2 ⟨habs, habs'⟩
  obtain ⟨μ2, w2, a2, b2⟩ := (hwP (-5 ^ s) (5 ^ s)).2 ⟨habs', habs⟩
  obtain ⟨μ3, w3, a3, b3⟩ := (hwP (-5 ^ s) (-5 ^ s)).2 ⟨habs', habs'⟩
  let ω : Fin 4 → CharLattice k I := ![μ0, μ1, μ2, μ3]
  have hω : ∀ i, wt I ρ (ω i) ≠ ⊥ := by
    intro i; fin_cases i
    exacts [w0, w1, w2, w3]
  have e0 : ∀ i, cd hred hT α 0 (ω i) = (![5 ^ s, 5 ^ s, -5 ^ s, -5 ^ s] : Fin 4 → ℤ) i := by
    intro i; fin_cases i
    exacts [a0, a1, a2, a3]
  have e1 : ∀ i, cd hred hT α 1 (ω i) = (![5 ^ s, -5 ^ s, 5 ^ s, -5 ^ s] : Fin 4 → ℤ) i := by
    intro i; fin_cases i
    exacts [b0, b1, b2, b3]
  clear_value ω
  have hs0 : cd hred hT α 0 (ω 0 + ω 1) = 2 * 5 ^ s := by rw [map_add, e0, e0]; simp; ring
  have hs1 : cd hred hT α 1 (ω 0 + ω 1) = 0 := by rw [map_add, e1, e1]; simp
  generalize (5 : ℤ) ^ s = z at *
  have hinj : Function.Injective ω := fun i j hij => by
    have h3 := e0 i; have h4 := e1 i
    rw [hij, e0] at h3; rw [hij, e1] at h4
    clear * - h3 h4 hd
    revert h3 h4
    fin_cases i <;> fin_cases j <;> simp <;> omega
  have htopB : IsTop σ y (ω 0 + ω 1) := by
    refine ⟨eq_wt_of_cd hred hT h ((hwB (2 * z) 0).2 (.inr (.inl ⟨abs_of_pos (by omega), rfl⟩))) hs0 hs1, fun ν hν hne => ?_⟩
    rw [hya, hya, hs0, hs1]
    have h3 := (hwB _ _).1 ⟨ν, hν, rfl, rfl⟩
    rw [abs_eq (by omega), abs_eq (by omega)] at h3
    by_contra h4
    exact hne (cd_ext hred hT h (by omega) (by omega))
  have hlt : ∀ i j, i ≠ j → ω i + ω j ≠ ω 0 + ω 1 → y (ω i + ω j) < y (ω 0 + ω 1) := by
    intro i j hij hne
    rw [hya, hya, hs0, hs1, map_add, map_add, e0, e0, e1, e1]
    have h3 : ¬ (cd hred hT α 0 (ω i + ω j) = 2 * z ∧ cd hred hT α 1 (ω i + ω j) = 0) := fun h4 =>
      hne (cd_ext hred hT h (h4.1.trans hs0.symm) (h4.2.trans hs1.symm))
    rw [map_add, map_add, e0, e0, e1, e1] at h3
    clear * - hij h3 hd
    revert hij h3
    fin_cases i <;> fin_cases j <;> simp <;> omega
  exact not_isSemisimple_tprod_of_antisymm hred hT h2 hω hinj hdP hdB hρ hσ hP hB hyr hg hgn hf hfn htopB hlt h5

include h in
/-- **Modules whose weights have odd coordinates.** -/
theorem isSemisimple_of_odd [CharP k 5] (hρ : IsRational ρ) (hσ : IsRational σ) (hB : NoSub σ) (hdB : Module.finrank k B = 5)
    {f : LinearMap.BilinForm k B} (hf : ∀ x v w, f (σ x v) (σ x w) = f v w) (hfn : f.Nondegenerate) (hss : (ρ.tprod σ).IsSemisimpleRepresentation)
    {g : LinearMap.BilinForm k V} (hg : ∀ x v w, g (ρ x v) (ρ x w) = g v w) (hgn : g.Nondegenerate) (halt : g.IsAlt)
    (hodd : ∀ μ, wt I ρ μ ≠ ⊥ → ∀ i, ¬ (2 : ℤ) ∣ cd hred hT α i μ) (hdim : Module.finrank k V ≤ 27) : ρ.IsSemisimpleRepresentation := by
  refine isSemisimple_of_compl ?_
  by_contra hc
  obtain ⟨X, Y, Z, -, hXY, hYZ, -, hXZ⟩ := exists_covBy_covBy bot_le hc
  obtain ⟨n, hn⟩ := exists_actsAsNeg_B hred hT h
  have hD := duality_orth hT hg hgn halt.isRefl hρ hn
  have hf0 : f ≠ 0 := by
    rintro rfl
    have : 0 < Module.finrank k B := by omega
    obtain ⟨b, hb⟩ := Module.finrank_pos_iff_exists_ne_zero.1 this
    exact hb (hfn.1 b fun _ => rfl)
  have hw : ∀ {S T : Subrepresentation ρ}, S ≤ T → ∀ ν, wt I (subquotRep S T) ν ≠ ⊥ ↔ mult ν S < mult ν T := fun {S T} hST ν => by
    have := finrank_wt_subquot hT hρ hST ν
    rw [Ne, ← Submodule.finrank_eq_zero (R := k)]; omega
  have hodd' : ∀ {S T : Subrepresentation ρ}, S ≤ T → ∀ ν, wt I (subquotRep S T) ν ≠ ⊥ → ∀ i, ¬ (2 : ℤ) ∣ cd hred hT α i ν := fun {S T} hST ν hν =>
    hodd ν (wt_ne_bot_of_mult_lt ((hw hST ν).1 hν))
  have hnt : ∀ {S T : Subrepresentation ρ}, S < T → Nontrivial (Subquot S T) := fun {S T} hST => Module.nontrivial_of_finrank_pos (R := k) (by
    have h1 := finrank_subquot hST.le
    have h2 : Module.finrank k S.toSubmodule < Module.finrank k T.toSubmodule := finrank_strictMono hST
    omega)
  have hsd : ∀ {S T : Subrepresentation ρ}, S ⋖ T → 12 ≤ Module.finrank k (Subquot S T) ∨ Module.finrank k (Subquot S T) = 4 ∧
      ∃ i : ℕ, ∀ x y, PWt hred hT (subquotRep S T) α x y ↔ |x| = 5 ^ i ∧ |y| = 5 ^ i := fun {S T} hST => by
    have := hnt hST.lt
    exact simple_dim hred hT h (isRational_subquot hρ S T) (simple_subquot hST) (hodd' hST.le)
  have h4 : ∀ {S T : Subrepresentation ρ}, S < T → Module.finrank k S.toSubmodule + 4 ≤ Module.finrank k T.toSubmodule := fun {S T} hST => by
    obtain ⟨U, hU, hUT⟩ := exists_covBy hST
    have h1 := finrank_subquot hU.le
    have h2 : Module.finrank k U.toSubmodule ≤ Module.finrank k T.toSubmodule := Submodule.finrank_mono hUT
    rcases hsd hU with h3 | h3 <;> omega
  have hdt : Module.finrank k (⊤ : Subrepresentation ρ).toSubmodule = Module.finrank k V := finrank_top k V
  have hdY := finrank_subquot hXY.le
  have hdZ := finrank_subquot hYZ.le
  -- `Z / X` is not the whole module
  have hproper : ¬ (X = ⊥ ∧ Z = ⊤) := by
    rintro ⟨rfl, rfl⟩
    have hoY : Module.finrank k (orth hg Y).toSubmodule + Module.finrank k Y.toSubmodule = Module.finrank k V := (hD.d_dual Y).trans hdt
    rcases hXY.eq_or_eq bot_le (inf_le_left : Y ⊓ orth hg Y ≤ Y) with h1 | h1
    · -- `Y` has the complement `Y^⊥`
      refine hXZ (compl_of_inf_sup hXY hYZ h1 ?_)
      have h2 := finrank_sup_add_finrank_inf Y (orth hg Y)
      have h3 : Module.finrank k (⊥ : Subrepresentation ρ).toSubmodule = 0 := finrank_bot k V
      rw [h1, h3] at h2
      refine Subrepresentation.toSubmodule_injective (Submodule.eq_top_of_finrank_eq ?_)
      omega
    · have h2 : Y ≤ orth hg Y := inf_eq_left.1 h1
      rcases hYZ.eq_or_eq h2 le_top with h3 | h3
      · refine hXZ (compl_of_mult hred hT hρ hXY hYZ fun μ => ?_)
        have h5 := hD.dual μ Y
        have h6 : mult μ (⊥ : Subrepresentation ρ) = 0 := by
          have h7 : (⊥ : Subrepresentation ρ).toSubmodule ⊓ wt I ρ μ = ⊥ := bot_inf_eq _
          rw [mult, h7, finrank_bot]
        rw [h3] at h5; omega
      · have h5 := hD.invol Y
        have h6 := top_inf_orth hg hgn
        rw [h3] at h5
        rw [h5, top_inf_eq] at h6
        exact hXY.lt.ne h6.symm
  have hd23 : Module.finrank k (Subquot X Y) + Module.finrank k (Subquot Y Z) ≤ 23 := by
    have h1 : Module.finrank k Z.toSubmodule ≤ Module.finrank k (⊤ : Subrepresentation ρ).toSubmodule := Submodule.finrank_mono (le_top (a := Z))
    by_cases hX : X = ⊥
    · have h2 := h4 (lt_top_iff_ne_top.2 fun hZ => hproper ⟨hX, hZ⟩); omega
    · have h2 := h4 (bot_lt_iff_ne_bot.2 hX); omega
  obtain ⟨s, hs⟩ := natural_weights hred hT h hσ hB hdB
  have hBw : ∀ β, wt I σ β ≠ ⊥ → ∃ u v : ℤ, |u| + |v| ≤ 1 ∧ cd hred hT α 0 β = 2 * u * 5 ^ s ∧ cd hred hT α 1 β = 2 * v * 5 ^ s := fun β hβ => by
    have h1 := (hs _ _).1 ⟨β, hβ, rfl, rfl⟩
    rw [abs_eq (by positivity), abs_eq (by positivity)] at h1
    rcases h1 with ⟨h1, h2⟩ | ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩
    · exact ⟨0, 0, by norm_num, by rw [h1]; ring, by rw [h2]; ring⟩
    · exact ⟨1, 0, by norm_num, by rw [h1]; ring, by rw [h2]; ring⟩
    · exact ⟨-1, 0, by norm_num, by rw [h1]; ring, by rw [h2]; ring⟩
    · exact ⟨0, 1, by norm_num, by rw [h1]; ring, by rw [h2]; ring⟩
    · exact ⟨0, -1, by norm_num, by rw [h1]; ring, by rw [h2]; ring⟩
  obtain ⟨N, hN2, hNsep, hlex⟩ := exists_lex hred hT h ρ
  -- a simple subquotient `T / S` of dimension four and another one, `T' / S'`
  have key : ∀ {S T S' T' : Subrepresentation ρ}, S ⋖ T → S' ⋖ T' → X ≤ S' → T' ≤ Z → Module.finrank k (Subquot S T) = 4 → Module.finrank k (Subquot S' T') ≤ 19 →
      (∃ i : ℕ, ∀ x y, PWt hred hT (subquotRep S T) α x y ↔ |x| = 5 ^ i ∧ |y| = 5 ^ i) →
      (∀ μ, wt I (subquotRep X Z) μ ≠ ⊥ → ∃ α' β β', wt I (subquotRep S T) α' ≠ ⊥ ∧ wt I σ β ≠ ⊥ ∧ wt I σ β' ≠ ⊥ ∧ (μ + β = α' + β' ∨ α' + β + β' = μ)) →
      ∃ μ, (mult μ S < mult μ T ∧ ∀ ν, mult ν S < mult ν T → ν ≠ μ → lexCochar hred hT α N ν < lexCochar hred hT α N μ) ∧
        (mult μ S' < mult μ T' ∧ ∀ ν, mult ν S' < mult ν T' → ν ≠ μ → lexCochar hred hT α N ν < lexCochar hred hT α N μ) := by
    intro S T S' T' hST hST' hXS hTZ hd4 hd19 ⟨i, hi⟩ hwF
    by_cases his : i = s
    · subst his
      exact absurd (subquot_tprod_isSemisimple hss S T) (not_ss_of_same hred hT h (isRational_subquot hρ S T) hσ (simple_subquot hST) hB hd4 hdB hi hs hf hfn)
    obtain ⟨μ, hμ1, hμ2⟩ := exists_top_of_lt hT hρ hNsep hST.lt
    obtain ⟨ν, hν1, hν2⟩ := exists_top_of_lt hT hρ hNsep hST'.lt
    have hbig : ∀ {S T : Subrepresentation ρ} {ν}, mult ν S < mult ν T → (∀ ν', mult ν' S < mult ν' T → ν' ≠ ν → lexCochar hred hT α N ν' < lexCochar hred hT α N ν) →
        ∀ ν', mult ν' S < mult ν' T → cd hred hT α 0 ν' < cd hred hT α 0 ν ∨ (cd hred hT α 0 ν' = cd hred hT α 0 ν ∧ cd hred hT α 1 ν' ≤ cd hred hT α 1 ν) :=
      fun {S T ν} h1 h2 ν' h3 => by
        by_cases hne : ν' = ν
        · subst hne; exact .inr ⟨rfl, le_rfl⟩
        · exact hlex _ _ (wt_ne_bot_of_mult_lt h3) (wt_ne_bot_of_mult_lt h1) (h2 ν' h3 hne).le
    -- the highest weight of `T / S`
    obtain ⟨η, hη, hη0, hη1⟩ := (hi (5 ^ i) (5 ^ i)).2 ⟨abs_of_pos (by positivity), abs_of_pos (by positivity)⟩
    have h1 := hbig hμ1 hμ2 η ((hw hST.le η).1 hη)
    have h2 := (hi _ _).1 ⟨μ, (hw hST.le μ).2 hμ1, rfl, rfl⟩
    have h2' := abs_le.1 h2.1.le
    have h2'' := abs_le.1 h2.2.le
    have hμ0' : cd hred hT α 0 μ = 5 ^ i := by omega
    have hμ1' : cd hred hT α 1 μ = 5 ^ i := by omega
    have hΛ := planeSet hred hT h (isRational_subquot hρ S' T')
    have hbnd := hΛ.top_eq_or_card (i := i) (s := s) his (fun x y hxy => by
      obtain ⟨ν', hν', rfl, rfl⟩ := hxy
      have h3 : wt I (subquotRep X Z) ν' ≠ ⊥ := (hw (hXY.le.trans hYZ.le) ν').2 (by
        have h5 := (hw hST'.le ν').1 hν'
        have h6 := mult_mono ν' hXS
        have h7 := mult_mono ν' hTZ
        omega)
      obtain ⟨α', β, β', h5, h6, h7, h8⟩ := hwF ν' h3
      have h9 := (hi _ _).1 ⟨α', h5, rfl, rfl⟩
      rw [abs_eq (by positivity), abs_eq (by positivity)] at h9
      obtain ⟨u, v, huv, hu, hv⟩ := hBw β h6
      obtain ⟨u', v', huv', hu', hv'⟩ := hBw β' h7
      obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ cd hred hT α 0 α' = ε * 5 ^ i := by
        rcases h9.1 with h9 | h9
        · exact ⟨1, .inl rfl, by rw [h9, one_mul]⟩
        · exact ⟨-1, .inr rfl, by rw [h9]; ring⟩
      obtain ⟨δ, hδ, hδ'⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ cd hred hT α 1 α' = ε * 5 ^ i := by
        rcases h9.2 with h9 | h9
        · exact ⟨1, .inl rfl, by rw [h9, one_mul]⟩
        · exact ⟨-1, .inr rfl, by rw [h9]; ring⟩
      rcases h8 with h8 | h8
      · have e : ν' = α' + β' - β := eq_sub_of_add_eq h8
        refine ⟨ε, δ, u' - u, v' - v, hε, hδ, ?_, ?_, ?_⟩
        · have := abs_sub u' u; have := abs_sub v' v; linarith
        · rw [e, map_sub, map_add, hu, hu', hε']; ring
        · rw [e, map_sub, map_add, hv, hv', hδ']; ring
      · refine ⟨ε, δ, u + u', v + v', hε, hδ, ?_, ?_, ?_⟩
        · have := abs_add_le u u'; have := abs_add_le v v'; linarith
        · rw [← h8, map_add, map_add, hu, hu', hε']; ring
        · rw [← h8, map_add, map_add, hv, hv', hδ']; ring) ⟨ν, (hw hST'.le ν).2 hν1, rfl, rfl⟩
      (by
        rintro _ _ ⟨ν', hν', rfl, rfl⟩
        rcases hbig hν1 hν2 ν' ((hw hST'.le ν').1 hν') with h3 | h3 <;> omega)
      (by
        rintro _ ⟨ν', hν', h0, rfl⟩
        rcases hbig hν1 hν2 ν' ((hw hST'.le ν').1 hν') with h3 | h3 <;> omega)
    rcases hbnd with ⟨h3, h5⟩ | ⟨F, hF, hF'⟩
    · obtain rfl : ν = μ := cd_ext hred hT h (h3.trans hμ0'.symm) (h5.trans hμ1'.symm)
      exact ⟨ν, ⟨hμ1, hμ2⟩, hν1, hν2⟩
    · have := card_plane_le hred hT h (ρ := subquotRep S' T') F hF'
      omega
  have hfin : (∃ μ, (mult μ X < mult μ Y ∧ ∀ ν, mult ν X < mult ν Y → ν ≠ μ → lexCochar hred hT α N ν < lexCochar hred hT α N μ) ∧
      (mult μ Y < mult μ Z ∧ ∀ ν, mult ν Y < mult ν Z → ν ≠ μ → lexCochar hred hT α N ν < lexCochar hred hT α N μ)) := by
    have hns := fun {μ} => exists_wt_of_nonsplit hT hρ hσ hss hf hf0 hXY hYZ hXZ (μ := μ)
    rcases hsd hXY with h1 | ⟨h1, h1'⟩
    · rcases hsd hYZ with h2 | ⟨h2, h2'⟩
      · omega
      · obtain ⟨μ, h3, h5⟩ := key hYZ hXY le_rfl hYZ.le h2 (by omega) h2' fun μ hμ => by
          obtain ⟨-, a, b, c, h3, h5, h6, h7⟩ := hns hμ
          exact ⟨a, b, c, h3, h5, h6, .inr h7⟩
        exact ⟨μ, h5, h3⟩
    · exact key hXY hYZ hXY.le le_rfl h1 (by omega) h1' fun μ hμ => by
        obtain ⟨⟨a, b, c, h3, h5, h6, h7⟩, -⟩ := hns hμ
        exact ⟨a, b, c, h3, h5, h6, .inl h7⟩
  obtain ⟨μ, ⟨h1, h1'⟩, h2, h2'⟩ := hfin
  refine hXZ (compl_of_top hred hT hρ hNsep.1 hXY hYZ h1 h2 fun ν hν hne => ?_)
  rcases Nat.lt_or_ge (mult ν X) (mult ν Y) with h3 | h3
  · exact h1' ν h3 hne
  · exact h2' ν (by omega) hne

include h in
/-- Type `B_2` in characteristic `5`. -/
theorem two_mul_le_of_B2 [CharP k 5] (hρ : IsRational ρ) (hσ : IsRational σ) (hB : NoSub σ) (hdB : Module.finrank k B = 5)
    {f : LinearMap.BilinForm k B} (hf : ∀ x v w, f (σ x v) (σ x w) = f v w) (hfn : f.Nondegenerate) (hss : (ρ.tprod σ).IsSemisimpleRepresentation)
    {g : LinearMap.BilinForm k V} (hg : ∀ x v w, g (ρ x v) (ρ x w) = g v w) (hgn : g.Nondegenerate) (halt : g.IsAlt) (hb : AllSS.{u, v} k A 14)
    (hns : ¬ ρ.IsSemisimpleRepresentation) : 28 ≤ Module.finrank k V := by
  have h2 : (2 : k) ≠ 0 := fun h0 => by
    have := (CharP.cast_eq_zero_iff k 5 2).1 (by exact_mod_cast h0); omega
  by_contra hdim
  obtain ⟨m, hm⟩ := exists_actsAsNeg_B hred hT h
  refine minus_not_semisimple hred hT hg h2 halt hgn hρ hm hb hns (by omega) ?_
  have hz := sq_central hred hT hm
  refine isSemisimple_of_odd hred hT h (hρ.sub _ _) hσ hB hdB hf hfn (hss.of_injective ((eigenSub ρ (m.1 * m.1) hz (-1)).toSubmodule.subtype.rTensor B)
    (Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)) fun g v => ?_)
    (g := g.restrict (eigenSub ρ (m.1 * m.1) hz (-1)).toSubmodule) (fun x v w => hg x v w)
    (eigen_nondegenerate hg h2 hz (sq_sq_apply hred hT hρ hm) halt hgn (.inr rfl)) (fun v => halt v) (fun μ hμ i => ?_) ?_
  · induction v using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  · exact odd_of_minus hred hT h hm h2 (fun v => Subtype.ext ((mem_eigenSub.1 v.2).trans (neg_one_smul k _))) hμ i
  · have := Submodule.finrank_le (eigenSub ρ (m.1 * m.1) hz (-1)).toSubmodule
    omega

end GroupScheme
end AlgebraicGeometry
