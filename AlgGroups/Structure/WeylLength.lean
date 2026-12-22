import AlgGroups.Structure.Kempf.Optimal
import AlgGroups.Structure.RootSubgroups.WeylConj
import AlgGroups.Structure.CocharImage
import AlgGroups.Structure.RootDatumBridge

/-!
# A Weyl-invariant length on cocharacters

Let `G = Spec A` be a connected group (`A` a domain of finite type over `k = k̄`) with maximal torus
`T = Spec (A ⧸ I)`, Weyl group `W = WeylGroup k I` and cocharacter lattice `Y(T) = CocharLattice k I`.

* `exists_weylGroup_smul_cocharLatticeOf_of_cocharEval`, `cocharLatticeOf_eq_weyl_smul_of_cocharConj`: if two cocharacters
  `γ, γ'` through `T` are `G(k)`-conjugate, `γ' = g γ g⁻¹`, then they are conjugate by some
  `n ∈ N_G(T)(k)`, i.e. their classes in `Y(T)` are `W`-conjugate. Proof: `T` and `g T g⁻¹` are
  maximal tori of the connected group `L_G(γ')`, so `b g T g⁻¹ b⁻¹ = T` for some `b ∈ L_G(γ')(k)`;
  then `n = b g` normalises `T` and `n γ n⁻¹ = b γ' b⁻¹ = γ'`.
* `weylNormSq`: the `W`-invariant positive definite even-integer-valued quadratic form
  `y ↦ 2 Σ_{w ∈ W} Σ_{x ∈ S} (w • y)(x)²` on `Y(T)`, `S` a finite generating set of `X(T)`.
* `weylLength γ = √(weylNormSq [g γ g⁻¹])` for any `g` with `g γ g⁻¹` through `T` (well defined by
  the above); `isConjInvariantLength_weylLength` and `weylLength_sq`.

This is the length used in Kempf's theorem (Kempf, Ann. of Math. 108 (1978), p. 305).
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

section WeylConjugacy

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

/-- Variant of `exists_normalizerPoints_comap_conjAlgEquiv_eq` recording the element of the
subgroup: if `J ≤ I` and `J' = g J g⁻¹ ≤ I`, then `b g ∈ N_G(T)(k)` for some `b ∈ J'(k)`. -/
theorem exists_killsIdeal_mul_mem_normalizerPoints (hT : IsMaxTorusIdeal k A I)
    (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)] (hle : J ≤ I)
    (g : WithConv (A →ₐ[k] k))
    (hle' : Ideal.comap (conjAlgEquiv g).toRingHom J ≤ I) :
    ∃ b : WithConv (A →ₐ[k] k),
      KillsIdeal k A (Ideal.comap (conjAlgEquiv g).toRingHom J) b ∧
        b * g ∈ normalizerPoints k I := by
  obtain ⟨hJ'h, hJ'd, _, hJ'k, _, _⟩ := conj_hopfIdeal_properties g J
  obtain ⟨_, _, _, hT'k, _, _⟩ := conj_hopfIdeal_properties g I
  set J' : Ideal A := Ideal.comap (conjAlgEquiv g).toRingHom J with hJ'def
  set T' : Ideal A := Ideal.comap (conjAlgEquiv g).toRingHom I with hT'def
  have hle'' : J' ≤ T' := Ideal.comap_mono hle
  have _ : Algebra.FiniteType k (A ⧸ J') :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J') Ideal.Quotient.mk_surjective
  have hM1 := hT.map_mk J' hle'
  have hM2 := (hT.conj g).map_mk J' hle''
  have _ := hM1.isHopfIdeal
  have _ := hM1.isDomain
  have _ := hM2.isHopfIdeal
  have _ := hM2.isDomain
  obtain ⟨u, hu⟩ := maximalTori_conjugate _ hM1.isTorus hM1.forall_eq _ hM2.isTorus
    hM2.forall_eq
  obtain ⟨_, _, _, huk, _, _⟩ := conj_hopfIdeal_properties u (Ideal.map (Ideal.Quotient.mk J') T')
  have hb : KillsIdeal k A J' (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom J') u) :=
    killsIdeal_kPointsPullHom_mk J' u
  generalize hbdef : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom J') u = b at hb
  have hmem : ∀ x, KillsIdeal k A J' x ↔ x ∈ killSubgroup (k := k) J' :=
    fun x => (mem_killSubgroup_iff J' x).symm
  have key : ∀ x, KillsIdeal k A J' x →
      (KillsIdeal k A I x ↔ KillsIdeal k A I ((b * g)⁻¹ * x * (b * g))) := by
    intro x hx
    obtain ⟨x', rfl⟩ := exists_kPointsPullHom_mk_eq J' hx
    rw [← killsIdeal_map_mk_iff J' I x', ← hu, huk, killsIdeal_map_mk_iff, map_mul, map_mul,
      map_inv, hbdef, hT'k]
    have e : g⁻¹ * (b⁻¹ * kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom J') x' * b) * g =
        (b * g)⁻¹ * kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom J') x' * (b * g) := by
      group
    rw [e]
  refine ⟨b, hb, ?_⟩
  rw [mem_normalizerPoints_iff]
  intro h hh
  constructor
  · have h1 : KillsIdeal k A J' (g * h * g⁻¹) := by
      have h2 : KillsIdeal k A T' (g * h * g⁻¹) := by
        rw [hT'k]
        have e : g⁻¹ * (g * h * g⁻¹) * g = h := by group
        rwa [e]
      exact fun a ha => h2 a (hle'' ha)
    have h3 : KillsIdeal k A J' (b * g * h * (b * g)⁻¹) := by
      have e : b * g * h * (b * g)⁻¹ = b * (g * h * g⁻¹) * b⁻¹ := by group
      rw [e]
      rw [hmem] at h1 hb ⊢
      exact mul_mem (mul_mem hb h1) (inv_mem hb)
    rw [key _ h3]
    have e : (b * g)⁻¹ * (b * g * h * (b * g)⁻¹) * (b * g) = h := by group
    rwa [e]
  · exact (key h (fun a ha => hh a (hle' ha))).mp hh

/-- **`G(k)`-conjugate cocharacters through `T` are `N_G(T)(k)`-conjugate** (evaluation form).
If `γ, γ'` factor through the maximal torus `T` and `γ'(t) = g γ(t) g⁻¹` for all `t`, then
`[γ'] = w • [γ]` in `Y(T)` for some `w ∈ W`. -/
theorem exists_weylGroup_smul_cocharLatticeOf_of_cocharEval (hT : IsMaxTorusIdeal k A I)
    (γ γ' : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hγ : CocharFactorsThrough I γ)
    (hγ' : CocharFactorsThrough I γ') (g : WithConv (A →ₐ[k] k))
    (h : ∀ t : kˣ, cocharEval (k := k) γ' t = g * cocharEval (k := k) γ t * g⁻¹) :
    ∃ n : normalizerPoints k I,
      cocharLatticeOf I γ' hγ' = (QuotientGroup.mk n : WeylGroup k I) • cocharLatticeOf I γ hγ := by
  have _ : IsDomain (A ⧸ dynamicLeviIdeal k A γ) := isDomain_dynamicLevi γ
  set J := dynamicLeviIdeal k A γ with hJ
  have hle : J ≤ I := dynamicLeviIdeal_le_of_cocharFactorsThrough hT.toIsTorusIdeal hγ
  have hle'' : dynamicLeviIdeal k A γ' ≤ I :=
    dynamicLeviIdeal_le_of_cocharFactorsThrough hT.toIsTorusIdeal hγ'
  obtain ⟨_, _, _, hJ'k, _, _⟩ := conj_hopfIdeal_properties g J
  -- `x ∈ J'(k) = g L_γ(k) g⁻¹` iff `x` commutes with `γ'`
  have hJ'iff : ∀ x, KillsIdeal k A (Ideal.comap (conjAlgEquiv g).toRingHom J) x ↔
      ∀ t : kˣ, cocharEval (k := k) γ' t * x = x * cocharEval (k := k) γ' t := by
    intro x
    rw [hJ'k, hJ, killsIdeal_dynamicLeviIdeal_iff_commute]
    refine forall_congr' fun t => ?_
    rw [h t]
    constructor
    · intro e
      calc g * cocharEval (k := k) γ t * g⁻¹ * x
          = g * (cocharEval (k := k) γ t * (g⁻¹ * x * g)) * g⁻¹ := by group
        _ = g * ((g⁻¹ * x * g) * cocharEval (k := k) γ t) * g⁻¹ := by rw [e]
        _ = x * (g * cocharEval (k := k) γ t * g⁻¹) := by group
    · intro e
      calc cocharEval (k := k) γ t * (g⁻¹ * x * g)
          = g⁻¹ * (g * cocharEval (k := k) γ t * g⁻¹ * x) * g := by group
        _ = g⁻¹ * (x * (g * cocharEval (k := k) γ t * g⁻¹)) * g := by rw [e]
        _ = g⁻¹ * x * g * cocharEval (k := k) γ t := by group
  have hle' : Ideal.comap (conjAlgEquiv g).toRingHom J ≤ I := by
    refine le_of_forall_killsIdeal (k := k) _ I fun x hx => (hJ'iff x).mpr ?_
    exact (killsIdeal_dynamicLeviIdeal_iff_commute γ' x).mp fun a ha => hx a (hle'' ha)
  obtain ⟨b, hb, hn⟩ := exists_killsIdeal_mul_mem_normalizerPoints I hT J hle g hle'
  have hbc := (hJ'iff b).mp hb
  obtain ⟨hσ, hσeq⟩ := exists_cocharConj_cocharLatticeOf I hT ⟨b * g, hn⟩ γ hγ
  obtain ⟨hσ', hσ'eq⟩ := BMR.cocharFactorsThrough_and_cocharLatticeOf_of_cocharEval I γ' γ'
    (cocharConj (b * g) γ) hγ' hγ' 0 fun t => by
      rw [pow_zero, one_mul, cocharEval_cocharConj]
      calc b * g * cocharEval (k := k) γ t * (b * g)⁻¹
          = b * (g * cocharEval (k := k) γ t * g⁻¹) * b⁻¹ := by group
        _ = b * cocharEval (k := k) γ' t * b⁻¹ := by rw [h t]
        _ = cocharEval (k := k) γ' t * b * b⁻¹ := by rw [hbc t]
        _ = cocharEval (k := k) γ' t := by group
  refine ⟨⟨b * g, hn⟩, ?_⟩
  rw [zero_smul, zero_add] at hσ'eq
  rw [← hσ'eq, ← hσeq]

/-- **`G(k)`-conjugate cocharacters through `T` are `N_G(T)(k)`-conjugate.** If `γ` and
`γ' = g γ g⁻¹` (`g ∈ G(k)`) both factor through the maximal torus `T`, then `[γ'] = w • [γ]` in
`Y(T)` for some `w ∈ W`, the class of some `n ∈ N_G(T)(k)`. -/
theorem cocharLatticeOf_eq_weyl_smul_of_cocharConj (hT : IsMaxTorusIdeal k A I)
    (γ γ' : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hγ : CocharFactorsThrough I γ)
    (hγ' : CocharFactorsThrough I γ') (g : WithConv (A →ₐ[k] k)) (h : γ' = cocharConj g γ) :
    ∃ n : normalizerPoints k I,
      cocharLatticeOf I γ' hγ' = (QuotientGroup.mk n : WeylGroup k I) • cocharLatticeOf I γ hγ :=
  exists_weylGroup_smul_cocharLatticeOf_of_cocharEval I hT γ γ' hγ hγ' g fun t => by
    subst h; exact cocharEval_cocharConj g γ t

end WeylConjugacy

section Trivial

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

omit [IsAlgClosed k] in
lemma cocharAlg_trivialCocharacter (a : A) :
    cocharAlg k (trivialCocharacter k ((Spec ↧A).asOver (Spec ↧k))) a =
      algebraMap k (GmHopf k) (Coalgebra.counit (R := k) a) := by
  change ((Spec.mapMulEquiv (R := k) (S := A) (T := GmHopf k)).symm 1).ofConv a = _
  rw [map_one]
  rfl

omit [IsAlgClosed k] in
lemma cocharEval_trivialCocharacter (t : kˣ) :
    cocharEval (k := k) (trivialCocharacter k ((Spec ↧A).asOver (Spec ↧k))) t = 1 := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  change laurentEvalT (k := k) k t
    (cocharAlg k (trivialCocharacter k ((Spec ↧A).asOver (Spec ↧k))) a) = _
  rw [cocharAlg_trivialCocharacter, AlgHom.commutes]
  rfl

omit [IsAlgClosed k] in
lemma cocharFactorsThrough_trivialCocharacter (I : Ideal A) [I.IsHopfIdeal k] :
    CocharFactorsThrough I (trivialCocharacter k ((Spec ↧A).asOver (Spec ↧k))) := by
  intro a ha
  rw [cocharAlg_trivialCocharacter,
    Submodule.IsCoideal.counit_eq_zero (I := I.restrictScalars k) ha, map_zero]

lemma cocharLatticeOf_eq_zero_of_cocharEval (I : Ideal A) [I.IsHopfIdeal k]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (h : ∀ t : kˣ, cocharEval (k := k) c t = 1) : cocharLatticeOf I c hc = 0 := by
  obtain ⟨_, e⟩ := BMR.cocharFactorsThrough_and_cocharLatticeOf_of_cocharEval I c c c hc hc 1
    fun t => by rw [h t, pow_one, one_mul]
  rw [one_smul] at e
  simpa using e

lemma cocharLatticeOf_trivialCocharacter (I : Ideal A) [I.IsHopfIdeal k] :
    cocharLatticeOf I (trivialCocharacter k ((Spec ↧A).asOver (Spec ↧k)))
      (cocharFactorsThrough_trivialCocharacter I) = 0 :=
  cocharLatticeOf_eq_zero_of_cocharEval I _ _ cocharEval_trivialCocharacter

variable [Algebra.FiniteType k A] [IsDomain A]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
lemma eq_trivialCocharacter_of_cocharConj_eq (g : WithConv (A →ₐ[k] k))
    {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (h : cocharConj g γ = trivialCocharacter k _) : γ = trivialCocharacter k _ := by
  apply Cocharacter.ext
  have h' := congrArg Cocharacter.hom h
  change γ.hom ≫ conjBy _ = 1 at h'
  rw [comp_conjBy] at h'
  exact conj_eq_one_iff.mp h'

end Trivial

section Form

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

/-- A finite generating set of the character lattice `X(T)`. -/
noncomputable def charGens (hT : IsMaxTorusIdeal k A I) : Finset (CharLattice k I) :=
  haveI : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  (this.1 : (⊤ : Submodule ℤ (CharLattice k I)).FG).choose

lemma span_charGens (hT : IsMaxTorusIdeal k A I) :
    Submodule.span ℤ (charGens hT : Set (CharLattice k I)) = ⊤ := by
  have : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  exact (this.1 : (⊤ : Submodule ℤ (CharLattice k I)).FG).choose_spec

/-- The positive definite (not yet `W`-invariant) form `y ↦ Σ_{x ∈ S} y(x)²`. -/
noncomputable def sqForm (hT : IsMaxTorusIdeal k A I) (y : CocharLattice k I) : ℤ :=
  ∑ x ∈ charGens hT, y x ^ 2

lemma sqForm_nonneg (hT : IsMaxTorusIdeal k A I) (y : CocharLattice k I) : 0 ≤ sqForm hT y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sqForm_pos (hT : IsMaxTorusIdeal k A I) {y : CocharLattice k I} (hy : y ≠ 0) :
    0 < sqForm hT y := by
  by_contra hle
  have h0 : ∀ x ∈ charGens hT, y x = 0 := by
    intro x hx
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (y x))).mp
      (le_antisymm (not_lt.mp hle) (sqForm_nonneg hT y)) x hx
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  apply hy
  have hl : y.toIntLinearMap = 0 :=
    LinearMap.ext_on (span_charGens hT) fun x hx => by simpa using h0 x hx
  refine AddMonoidHom.ext fun x => ?_
  simpa using LinearMap.congr_fun hl x

/-- **The Weyl-invariant form on `Y(T)`**: `‖y‖² = 2 Σ_{w ∈ W} Σ_{x ∈ S} (w • y)(x)²`. -/
noncomputable def weylNormSq (hT : IsMaxTorusIdeal k A I) (y : CocharLattice k I) : ℤ :=
  letI := finite_weylGroup I hT.isTorus
  letI := Fintype.ofFinite (WeylGroup k I)
  2 * ∑ w : WeylGroup k I, sqForm hT (w • y)

lemma weylNormSq_even (hT : IsMaxTorusIdeal k A I) (y : CocharLattice k I) :
    Even (weylNormSq hT y) :=
  even_two_mul _

lemma weylNormSq_smul (hT : IsMaxTorusIdeal k A I) (w : WeylGroup k I) (y : CocharLattice k I) :
    weylNormSq hT (w • y) = weylNormSq hT y := by
  let _ := finite_weylGroup I hT.isTorus
  let _ := Fintype.ofFinite (WeylGroup k I)
  unfold weylNormSq
  congr 1
  simp_rw [smul_smul]
  exact Fintype.sum_equiv (Equiv.mulRight w) _ _ fun _ => rfl

lemma weylNormSq_nonneg (hT : IsMaxTorusIdeal k A I) (y : CocharLattice k I) :
    0 ≤ weylNormSq hT y := by
  unfold weylNormSq
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sqForm_nonneg hT _)

lemma weylNormSq_pos (hT : IsMaxTorusIdeal k A I) {y : CocharLattice k I} (hy : y ≠ 0) :
    0 < weylNormSq hT y := by
  let _ := finite_weylGroup I hT.isTorus
  let _ := Fintype.ofFinite (WeylGroup k I)
  unfold weylNormSq
  refine mul_pos (by norm_num) (lt_of_lt_of_le (sqForm_pos hT (y := (1 : WeylGroup k I) • y)
    (by rwa [one_smul])) ?_)
  exact Finset.single_le_sum (f := fun w : WeylGroup k I => sqForm hT (w • y))
    (fun _ _ => sqForm_nonneg hT _) (Finset.mem_univ _)

lemma weylNormSq_eq_zero_iff (hT : IsMaxTorusIdeal k A I) (y : CocharLattice k I) :
    weylNormSq hT y = 0 ↔ y = 0 := by
  refine ⟨fun h => by_contra fun hy => (weylNormSq_pos hT hy).ne' h, ?_⟩
  rintro rfl
  let _ := finite_weylGroup I hT.isTorus
  let _ := Fintype.ofFinite (WeylGroup k I)
  simp [weylNormSq, sqForm]

end Form

section Length

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

/-- **The Weyl length of a cocharacter**: `‖γ‖ = √(weylNormSq [g γ g⁻¹])` for a chosen `g ∈ G(k)`
with `g γ g⁻¹` through `T` (independent of the choice: `weylLength_eq_of_cocharEval`). -/
noncomputable def weylLength (hT : IsMaxTorusIdeal k A I)
    (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) : ℝ :=
  Real.sqrt (weylNormSq hT (cocharLatticeOf I _
    (exists_cocharFactorsThrough_cocharConj γ hT).choose_spec))

/-- `weylLength` may be computed from any `G(k)`-conjugate of `γ` through `T`. -/
lemma weylLength_eq_of_cocharEval (hT : IsMaxTorusIdeal k A I)
    (γ δ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hδ : CocharFactorsThrough I δ)
    (g : WithConv (A →ₐ[k] k))
    (h : ∀ t : kˣ, cocharEval (k := k) δ t = g * cocharEval (k := k) γ t * g⁻¹) :
    weylLength hT γ = Real.sqrt (weylNormSq hT (cocharLatticeOf I δ hδ)) := by
  have hex := exists_cocharFactorsThrough_cocharConj γ hT
  set g₀ := hex.choose
  have hg₀ := hex.choose_spec
  obtain ⟨n, hn⟩ := exists_weylGroup_smul_cocharLatticeOf_of_cocharEval I hT
    (cocharConj g₀ γ) δ hg₀ hδ (g * g₀⁻¹) fun t => by
      rw [h t, cocharEval_cocharConj]; group
  unfold weylLength
  rw [hn, weylNormSq_smul]

lemma weylLength_sq (hT : IsMaxTorusIdeal k A I)
    (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hγ : CocharFactorsThrough I γ) :
    weylLength hT γ ^ 2 = (weylNormSq hT (cocharLatticeOf I γ hγ) : ℝ) := by
  rw [weylLength_eq_of_cocharEval hT γ γ hγ 1 fun t => by group,
    Real.sq_sqrt (by exact_mod_cast weylNormSq_nonneg hT _)]

lemma weylLength_cocharConj (hT : IsMaxTorusIdeal k A I) (g : WithConv (A →ₐ[k] k))
    (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    weylLength hT (cocharConj g γ) = weylLength hT γ := by
  have hex := exists_cocharFactorsThrough_cocharConj γ hT
  rw [weylLength_eq_of_cocharEval hT γ _ hex.choose_spec hex.choose
      fun t => cocharEval_cocharConj _ γ t,
    weylLength_eq_of_cocharEval hT (cocharConj g γ) _ hex.choose_spec (hex.choose * g⁻¹)
      fun t => by rw [cocharEval_cocharConj, cocharEval_cocharConj]; group]

/-- **`weylLength` is a conjugation-invariant length** in the sense of `IsConjInvariantLength`. -/
theorem isConjInvariantLength_weylLength (hT : IsMaxTorusIdeal k A I) :
    IsConjInvariantLength k A (weylLength hT) := by
  refine ⟨?_, fun γ hγ => ?_, fun p γ => ?_⟩
  · rw [weylLength_eq_of_cocharEval hT _ _ (cocharFactorsThrough_trivialCocharacter I) 1
      fun t => by group, cocharLatticeOf_trivialCocharacter, (weylNormSq_eq_zero_iff hT 0).mpr rfl]
    simp
  · have hex := exists_cocharFactorsThrough_cocharConj γ hT
    rw [weylLength_eq_of_cocharEval hT γ _ hex.choose_spec hex.choose
      fun t => cocharEval_cocharConj _ γ t]
    have hne : cocharLatticeOf I _ hex.choose_spec ≠ 0 := fun h0 => by
      refine hγ (eq_trivialCocharacter_of_cocharConj_eq hex.choose ?_)
      refine cocharLatticeOf_injective I hT.isTorus hex.choose_spec
        (cocharFactorsThrough_trivialCocharacter I) ?_
      rw [h0, cocharLatticeOf_trivialCocharacter]
    exact Real.sqrt_pos.mpr (by exact_mod_cast weylNormSq_pos hT hne)
  · obtain ⟨q, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective p
    exact weylLength_cocharConj hT q γ

end Length

end GroupScheme
end AlgebraicGeometry
