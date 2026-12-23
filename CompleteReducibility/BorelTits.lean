import CompleteReducibility.LinearlyReductiveExtension
import CompleteReducibility.KempfConsequences
import AlgGroups.Structure.CitedMalleTesterman

/-!
# The Borel–Tits theorem

Let `G = Spec A` be connected reductive over `k = k̄`.

* `exists_cochar_normalizes_uniSubgroup`: if `U ≤ U_c(k)` for some cocharacter `c` and `H ≤ G(k)` normalises `U`, there is a cocharacter `γ` with
  `U ≤ U_γ(k)` and `H ≤ P_γ(k)`. The subgroups are abstract.
* `exists_cochar_borel_unipotent`: a Borel subgroup is `P_c` for some `c` such that its unipotent elements lie in `U_c`.
* `malleTestermanBorelTits`: the named proposition `MalleTestermanBorelTits k A` holds: a unipotent subgroup `U` of a Borel subgroup lies in the unipotent
  radical of a parabolic subgroup containing `N_G(U)` (A. Borel, J. Tits, *Éléments unipotents et sous-groupes paraboliques de groupes réductifs. I*,
  Invent. Math. 12 (1971), 95–104).

The proof is by Kempf's theorem, applied to a finite-dimensional representation `V` with a `G(k)`-equivariant map `ev : G → V`, `ev x = 0` iff `x = 1`,
where `G` acts on itself by conjugation: `γ` is an optimal cocharacter for the set `ev(U)`.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

namespace AlgebraicGeometry
namespace GroupScheme

attribute [local instance] finiteType_quotient

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

section Detect

variable [Algebra.FiniteType k A]

/-- A rational representation detecting the identity: there are a rational representation `ρ` and a map `ev` from `G(k)` to it, equivariant for the
conjugation action, with regular coordinates, such that `ev 1 = 0`, and a generating set `S` of `A` whose elements `a` satisfy
`x(a) - ε(a) = Λ_a (ev x)` for some linear forms `Λ_a`. -/
theorem exists_rationalRep_detecting_one :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V) (ρ : Representation k (WithConv (A →ₐ[k] k)) V)
      (ev : (Unit → WithConv (A →ₐ[k] k)) → V) (S : Finset A), IsRationalRep ρ ∧ (∀ g x, ρ g (ev x) = ev (conjTuples Unit g x)) ∧
      (∀ Λ : Module.Dual k V, (fun x => Λ (ev x)) ∈ tupleFun k A Unit) ∧ ev (fun _ => 1) = 0 ∧ Algebra.adjoin k (S : Set A) = ⊤ ∧
      ∀ a ∈ S, ∃ Λ : Module.Dual k V, ∀ x, Λ (ev x) = (x ()).ofConv a - Coalgebra.counit (R := k) a := by
  classical
  obtain ⟨S, hS⟩ := (‹Algebra.FiniteType k A›).out
  let f : A → (Unit → WithConv (A →ₐ[k] k)) → k := fun a x => (x ()).ofConv a - Coalgebra.counit (R := k) a
  have hf : ∀ a, f a ∈ tupleFun k A Unit := fun a => by
    have h1 : f a = (fun x => (x ()).ofConv a) - algebraMap k _ (Coalgebra.counit (R := k) a) := rfl
    rw [h1]
    exact sub_mem (coord_mem_tupleFun () a) (Subalgebra.algebraMap_mem _ _)
  let F : Submodule k ((Unit → WithConv (A →ₐ[k] k)) → k) :=
    ⨆ a : S, Submodule.span k (Set.range fun g : WithConv (A →ₐ[k] k) => fun x => f a (conjTuples Unit g x))
  have h0 : ∀ a : S, FiniteDimensional k (Submodule.span k (Set.range fun g : WithConv (A →ₐ[k] k) => fun x => f a (conjTuples Unit g x))) :=
    fun a => finiteDimensional_span_conj (hf a)
  have : FiniteDimensional k F := Submodule.finiteDimensional_iSup _
  have hind : ∀ P : ((Unit → WithConv (A →ₐ[k] k)) → k) → Prop, (∀ a : S, ∀ g, P fun x => f a (conjTuples Unit g x)) → P 0 →
      (∀ f₁ f₂, P f₁ → P f₂ → P (f₁ + f₂)) → (∀ (c : k) f₁, P f₁ → P (c • f₁)) → ∀ f' ∈ F, P f' := by
    intro P h1 h2 h3 h4 f' hf'
    refine Submodule.iSup_induction _ (motive := P) hf' (fun a y hy => ?_) h2 h3
    induction hy using Submodule.span_induction with
    | mem f' h => obtain ⟨g, rfl⟩ := h; exact h1 a g
    | zero => exact h2
    | add f₁ f₂ _ _ h₁ h₂ => exact h3 _ _ h₁ h₂
    | smul c f₁ _ h₁ => exact h4 c _ h₁
  have hF : ∀ f' ∈ F, f' ∈ tupleFun k A Unit :=
    hind _ (fun a g => tupleFun_conj_mem (hf a) g) (zero_mem _) (fun _ _ => add_mem) fun c _ h => Subalgebra.smul_mem _ h c
  have hgen : ∀ (a : S) g, (fun x => f a (conjTuples Unit g x)) ∈ F := fun a g =>
    Submodule.mem_iSup_of_mem a (Submodule.subset_span ⟨g, rfl⟩)
  have hstab : ∀ g, ∀ f' ∈ F, (fun x => f' (conjTuples Unit g x)) ∈ F := by
    intro g
    refine hind _ (fun a h => ?_) F.zero_mem (fun _ _ => F.add_mem) fun c _ => F.smul_mem c
    have : (fun x => f a (conjTuples Unit h (conjTuples Unit g x))) = fun x => f a (conjTuples Unit (h * g) x) := by
      funext x; rw [map_mul]; rfl
    rw [this]
    exact hgen a _
  obtain ⟨ρ, ev, h1, h2, h3, h4⟩ := exists_rationalRep_dual (conjTuples Unit) F hstab fun f' hf' x => exists_regular_orbitMap (hF f' hf') x
  have hS1 : ∀ a ∈ S, f a ∈ F := fun a ha => by
    have := hgen ⟨a, ha⟩ 1
    rwa [map_one] at this
  refine ⟨Module.Dual k F, inferInstance, inferInstance, inferInstance, ρ, ev, S, h1, h2, fun Λ => ?_, ?_, hS, fun a ha => ?_⟩
  · obtain ⟨f', hf'⟩ := h4 Λ
    simp only [hf', h3]
    exact hF _ f'.2
  · ext f'
    rw [h3]
    refine hind (fun f' => f' (fun _ => 1) = 0) (fun a g => ?_) rfl (fun f₁ f₂ h₁ h₂ => ?_) (fun c f₁ h₁ => ?_) f'.1 f'.2
    · change (g * 1 * g⁻¹).ofConv a.1 - _ = 0
      rw [mul_one, mul_inv_cancel, sub_eq_zero]; rfl
    · rw [Pi.add_apply, h₁, h₂, add_zero]
    · rw [Pi.smul_apply, h₁, smul_zero]
  · exact ⟨Module.Dual.eval k F ⟨f a, hS1 a ha⟩, fun x => (h3 x ⟨f a, hS1 a ha⟩)⟩

end Detect

variable [IsAlgClosed k]

/-- `u ∈ U_γ(k)` if, for generators `a` of `A`, `(γ(t) u γ(t)⁻¹)(a)` is a polynomial in `t` with constant term `ε(a)`. -/
lemma mem_uniSubgroup_of_generators (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (u : WithConv (A →ₐ[k] k)) (S : Set A)
    (hS : Algebra.adjoin k S = ⊤) (h : ∀ a ∈ S, ∃ q : Polynomial k, q.eval 0 = Coalgebra.counit (R := k) a ∧
      ∀ t : kˣ, (cocharEval (k := k) γ t * u * (cocharEval (k := k) γ t)⁻¹).ofConv a = q.eval (t : k)) : u ∈ uniSubgroup k k γ := by
  have h' : ∀ a : A, ∃ q : Polynomial k, q.eval 0 = Coalgebra.counit (R := k) a ∧
      ∀ t : kˣ, (cocharEval (k := k) γ t * u * (cocharEval (k := k) γ t)⁻¹).ofConv a = q.eval (t : k) := by
    intro a
    have ha : a ∈ Algebra.adjoin k S := hS ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact h a ha
    | algebraMap r => exact ⟨Polynomial.C r, by simp, fun t => by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨p, hp, hp'⟩ := ha
      obtain ⟨q, hq, hq'⟩ := hb
      exact ⟨p + q, by simp [hp, hq], fun t => by rw [map_add, hp', hq', Polynomial.eval_add]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨p, hp, hp'⟩ := ha
      obtain ⟨q, hq, hq'⟩ := hb
      exact ⟨p * q, by simp [hp, hq], fun t => by rw [map_mul, hp', hq', Polynomial.eval_mul]⟩
  -- the coefficients of `γ(t) u γ(t)⁻¹`
  have key : ∀ (a : A) (q : Polynomial k), (∀ t : kˣ, (cocharEval (k := k) γ t * u * (cocharEval (k := k) γ t)⁻¹).ofConv a = q.eval (t : k)) →
      (orbitHom k k γ u).ofConv a = polyToLaurent k q := by
    intro a q hq
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_laurentEvalT_eq_zero _ fun t => ?_
    have h1 := hq t
    rw [← convPost_laurentEvalT_orbitHom, convPost_ofConv_apply] at h1
    rw [map_sub, h1, sub_eq_zero]
    have : (laurentEvalT (k := k) k t).comp (polyToLaurent k) = Polynomial.aeval (t : k) := by
      ext
      change laurentEvalT (k := k) k t (polyToLaurent k Polynomial.X) = _
      rw [← Polynomial.monomial_one_one_eq_X, polyToLaurent_monomial, laurentEvalT_single]
      simp
    exact ((AlgHom.congr_fun this q).trans (Polynomial.aeval_def _ _)).symm
  rw [mem_uniSubgroup_iff]
  refine ⟨fun a n hn => ?_, fun a => ?_⟩ <;> obtain ⟨q, hq0, hq⟩ := h' a <;> rw [← orbitHom_coeff, key a q hq]
  · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hn.le
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact polyToLaurent_coeff_negSucc k q m
  · rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, polyToLaurent_coeff_ofNat k, Polynomial.coeff_zero_eq_eval_zero, hq0]; rfl

variable [Algebra.FiniteType k A] [IsDomain A]

/-- **Borel–Tits, cocharacter form.** Let `G = Spec A` be connected reductive, `U ≤ U_c(k)` for some cocharacter `c`, and let `H ≤ G(k)` normalise `U`.
Then `U ≤ U_γ(k)` and `H ≤ P_γ(k)` for some cocharacter `γ`. -/
theorem exists_cochar_normalizes_uniSubgroup (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (U H : Subgroup (WithConv (A →ₐ[k] k)))
    (hHU : ∀ h ∈ H, ∀ u ∈ U, h * u * h⁻¹ ∈ U) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hUc : U ≤ uniSubgroup k k c) :
    ∃ γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)), U ≤ uniSubgroup k k γ ∧ H ≤ parSubgroup k k γ := by
  classical
  obtain ⟨I, hT, hcI⟩ := exists_isMaxTorusIdeal_cocharFactorsThrough c
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  obtain ⟨V, _, _, _, ρ, ev, S, hρ, hev, hreg, hev1, hS, hev0⟩ := exists_rationalRep_detecting_one (k := k) (A := A)
  -- a cocharacter with positive weights on `ev u` contracts `u`
  have hcontr : ∀ (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (u : WithConv (A →ₐ[k] k)), WeightGE ρ γ 1 (ev fun _ => u) →
      u ∈ uniSubgroup k k γ := by
    intro γ u hu
    refine mem_uniSubgroup_of_generators γ u S hS fun a ha => ?_
    obtain ⟨Λ, hΛ⟩ := hev0 a ha
    obtain ⟨q, hq⟩ := hu Λ
    refine ⟨Polynomial.C (Coalgebra.counit (R := k) a) + Polynomial.X * q, by simp, fun t => ?_⟩
    have h1 := hq t
    rw [hev, hΛ, zpow_one, sub_eq_iff_eq_add'] at h1
    simpa using h1
  by_cases hU1 : ∀ u ∈ U, ev (fun _ => u) = 0
  · -- `U = 1`
    have h0 : ∀ x, x ∈ parSubgroup k k (trivialCocharacter k ((Spec ↧A).asOver (Spec ↧k))) := fun x => by
      rw [← mem_dynamicParabolic_mapMulEquiv_iff, dynamicParabolic_trivial]; trivial
    exact ⟨trivialCocharacter k _, fun u hu => hcontr _ u (by rw [hU1 u hu]; exact fun f => ⟨0, fun t => by simp⟩), fun x _ => h0 x⟩
  push Not at hU1
  let Y : Set V := (fun u => ev fun _ => u) '' (U : Set (WithConv (A →ₐ[k] k)))
  have hY : ∃ y ∈ Y, y ≠ 0 := by
    obtain ⟨u, hu, hne⟩ := hU1
    exact ⟨_, ⟨u, hu, rfl⟩, hne⟩
  have hm := isStateFunction_leastWeightSet I hT.isTorus hρ hY
  have hinv : ∀ h ∈ H, ∀ γ, leastWeightSet ρ (cocharConj h γ) Y = leastWeightSet ρ γ Y := by
    intro h hh γ
    have : Y = ρ h '' Y := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨_, ⟨h⁻¹ * u * h, ?_, rfl⟩, ?_⟩
        · have := hHU h⁻¹ (inv_mem hh) u hu
          rwa [inv_inv] at this
        · change ρ h (ev _) = ev _
          rw [hev]
          congr 1; funext i
          rw [conjTuples_apply]; group
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨h * u * h⁻¹, hHU h hh u hu, (hev h _).symm⟩
    conv_lhs => rw [this]
    exact leastWeightSet_cocharConj ρ γ Y h
  have hpos : ∃ δ₀, 0 < leastWeightSet ρ δ₀ Y := by
    refine ⟨c, Int.lt_iff_add_one_le.2 ((weightGE_leastWeightSet_iff I hT.isTorus hρ hY c hcI _).2 ?_)⟩
    rintro _ ⟨u, hu, rfl⟩ Λ
    obtain ⟨q, hq1, hq2⟩ := exists_polynomial_tupleFun c (hreg Λ) (fun _ => u) fun _ => mem_parSubgroup_of_mem_uniSubgroup (hUc hu)
    have hq0 : q.eval 0 = 0 := by
      rw [← hq2]
      have : (fun _ : Unit => limitMapPoints c ⟨u, mem_parSubgroup_of_mem_uniSubgroup (hUc hu)⟩) = fun _ => 1 := by
        funext _; exact LinearlyReductiveExtension.limitMapPoints_uni c (hUc hu)
      change Λ (ev _) = 0
      rw [this, hev1, map_zero]
    obtain ⟨q', rfl⟩ : Polynomial.X ∣ q := Polynomial.X_dvd_iff.2 (by rw [Polynomial.coeff_zero_eq_eval_zero, hq0])
    refine ⟨q', fun t => ?_⟩
    rw [hev]
    exact (hq1 t).trans (by simp)
  obtain ⟨b, hbs, hb⟩ := exists_bilinForm_weylNormSq hT
  have hb' : ∀ y, y ≠ 0 → 0 < b y y := fun y hy => by rw [hb]; exact weylNormSq_pos hT hy
  have hN := isConjInvariantLength_weylLength hT
  have hNb : ∀ (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hg : CocharFactorsThrough I γ),
      weylLength hT γ ^ 2 = ((b (cocharLatticeOf I γ hg) (cocharLatticeOf I γ hg) : ℤ) : ℝ) := fun γ hγ => by rw [hb, weylLength_sq hT γ hγ]
  obtain ⟨γ, hγ⟩ := hm.exists_isOptimalFor hT hbs hb' hN hNb hpos
  refine ⟨γ, fun u hu => hcontr γ u ?_, fun h hh => ?_⟩
  · -- the least weight of `γ` is positive
    obtain ⟨δ₀, hδ₀⟩ := hpos
    have hδ₀0 : δ₀ ≠ trivialCocharacter k _ := hm.ne_trivial hδ₀
    have h4 : (0 : ℝ) < leastWeightSet ρ δ₀ Y / weylLength hT δ₀ := div_pos (by exact_mod_cast hδ₀) (hN.2.1 δ₀ hδ₀0)
    have h5 : (0 : ℝ) < leastWeightSet ρ γ Y := (div_pos_iff_of_pos_right (hN.2.1 _ hγ.1)).1 (h4.trans_le (hγ.2 δ₀ hδ₀0))
    obtain ⟨I', hT', hγI'⟩ := exists_isMaxTorusIdeal_cocharFactorsThrough γ
    have _ := hT'.isHopfIdeal
    have _ := hT'.isDomain
    exact (weightGE_leastWeightSet_iff I' hT'.isTorus hρ hY γ hγI' 1).1 (Int.lt_iff_add_one_le.1 (by exact_mod_cast h5)) _ ⟨u, hu, rfl⟩
  · -- `h γ h⁻¹` is optimal, of the same length as `γ`
    have hNc' : ∀ (x : WithConv (A →ₐ[k] k)) δ, weylLength hT (cocharConj x δ) = weylLength hT δ := fun x δ => hN.2.2 _ δ
    have ho : IsOptimalFor (weylLength hT) (fun γ => leastWeightSet ρ γ Y) (cocharConj h γ) := by
      refine ⟨fun h0 => hγ.1 (eq_trivialCocharacter_of_cocharConj_eq h h0), fun γ' hγ' => ?_⟩
      have := hγ.2 γ' hγ'
      change _ ≤ ((leastWeightSet ρ (cocharConj h γ) Y : ℤ) : ℝ) / weylLength hT (cocharConj h γ)
      rw [hinv h hh, hNc']
      exact this
    obtain ⟨p, hp, hpγ⟩ := (hm.parSubgroup_eq_of_isOptimalFor hred hT hb' hN hNb hpos hγ ho).2 (hNc' h γ).symm
    have hl : p⁻¹ * h ∈ leviSubgroup k k γ := by
      rw [mem_leviSubgroup_iff_commute]
      intro s
      have h2 := congrArg (fun c => cocharEval (k := k) c s) hpγ
      simp only [cocharEval_cocharConj] at h2
      have h3 := congrArg (fun x => p⁻¹ * x * h) h2
      simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at h3
      simp only [mul_assoc]
      exact h3
    have := mul_mem hp (leviSubgroup_le_parSubgroup γ k hl)
    rwa [mul_inv_cancel_left] at this

/-- **The unipotent elements of a Borel subgroup lie in its unipotent radical.** Every Borel subgroup of the connected reductive group `G = Spec A` is
`P_c` for a cocharacter `c` such that all unipotent elements of `P_c(k)` lie in `U_c(k)`. -/
theorem exists_cochar_borel_unipotent (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {I_B : Ideal A} (hI_B : IsBorelIdeal k A I_B) :
    ∃ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)), dynamicParabolicIdeal k A c = I_B ∧
      ∀ x ∈ parSubgroup k k c, IsUnipotentPoint x → x ∈ uniSubgroup k k c := by
  obtain ⟨I, hT⟩ := exists_isMaxTorusIdeal (k := k) A
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  obtain ⟨y, hy⟩ := exists_isRegularCochar I hT.isTorus
  obtain ⟨ν, hν, rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
  have hB := isBorelIdeal_dynamicParabolicIdeal_of_isRegularCochar I hred hT ν hν hy
  obtain ⟨g, hg⟩ := borelIdeals_conjugate hB hI_B
  -- for `ν` itself
  have h0 : ∀ x ∈ parSubgroup k k ν, IsUnipotentPoint x → x ∈ uniSubgroup k k ν := by
    intro x hx hxu
    obtain ⟨_, _, hsolv, -⟩ := hB
    obtain ⟨l, v, hl, hv, rfl⟩ := exists_levi_mul_unipotent ν ((killsIdeal_parabolic_iff k _).2 hx)
    have hvu : IsUnipotentPoint v := isUnipotentPoint_of_mem_uniSubgroup ν ((killsIdeal_unipotent_iff k v).1 hv)
    have h1 := isUnipotentPoint_mul_of_killsIdeal_solvable _ hsolv ((killsIdeal_parabolic_iff k _).2 hx) hxu
      ((killsIdeal_parabolic_iff k _).2 (inv_mem ((killsIdeal_parabolic_iff k _).1 (killsIdeal_parabolic_of_unipotent ν hv)))) (isUnipotentPoint_inv hvu)
    rw [mul_inv_cancel_right] at h1
    have h2 : KillsIdeal k A I l := by rwa [dynamicLeviIdeal_eq_of_isRegularCochar I hred hT ν hν hy] at hl
    rw [eq_one_of_isSemisimplePoint_of_isUnipotentPoint (isSemisimplePoint_of_killsIdeal_isTorus I hT.isTorus h2) h1, one_mul]
    exact (killsIdeal_unipotent_iff k v).1 hv
  refine ⟨cocharConj g ν, (dynamicParabolicIdeal_cocharConj g ν).trans hg, fun x hx hxu => ?_⟩
  rw [LinearlyReductiveExtension.mem_uni_conj]
  rw [LinearlyReductiveExtension.mem_par_conj] at hx
  refine h0 _ hx ?_
  have := isUnipotentPoint_conj g⁻¹ hxu
  rwa [inv_inv] at this

variable (k A) in
/-- **Borel–Tits**: the proposition `MalleTestermanBorelTits k A` holds. -/
theorem malleTestermanBorelTits : MalleTestermanBorelTits k A := by
  intro hred J _ _ hJu ⟨I_B, hI_B, hJB⟩
  obtain ⟨c, rfl, hc⟩ := exists_cochar_borel_unipotent hred hI_B
  let H : Subgroup (WithConv (A →ₐ[k] k)) := Subgroup.normalizer (killSubgroup (k := k) J : Set (WithConv (A →ₐ[k] k)))
  obtain ⟨γ, h1, h2⟩ := exists_cochar_normalizes_uniSubgroup hred (killSubgroup (k := k) J) H
    (fun h hh u hu => ((Subgroup.mem_normalizer_iff.1 hh) u).1 hu) c
    fun x hx => hc x ((killsIdeal_parabolic_iff k x).1 (hJB x ((mem_killSubgroup_iff _ x).1 hx))) (hJu x ((mem_killSubgroup_iff _ x).1 hx))
  refine ⟨γ, fun y hy => h1 ((mem_killSubgroup_iff _ y).2 hy), fun g hg => h2 (Subgroup.mem_normalizer_iff.2 fun y => ⟨fun hy => ?_, fun hy => ?_⟩)⟩
  · exact (mem_killSubgroup_iff _ _).2 (hg y ((mem_killSubgroup_iff _ _).1 hy)).1
  · have := (mem_killSubgroup_iff _ _).2 (hg _ ((mem_killSubgroup_iff _ _).1 hy)).2
    rwa [show g⁻¹ * (g * y * g⁻¹) * g = y by group] at this

end GroupScheme
end AlgebraicGeometry
