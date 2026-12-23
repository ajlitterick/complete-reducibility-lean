import AlgGroups.Structure.Disconnected.RootDatum
import AlgGroups.Structure.Disconnected.Length
import CompleteReducibility.OptimalCocharacter
import AlgGroups.Structure.Lie.WeightSpaceMap
import AlgGroups.Structure.Dynamic.ParabolicIntersection

/-!
# Kempf's optimal cocharacters for `G` reductive, possibly disconnected

`exists_optimal_disc`: let `J ≤ G(k)` be `G`-completely reducible, `S` a maximal torus of `C_G(J)°` and `v ≠ 0`
in `Lie(G)^J` of `S`-weight `χ`, with `⟨χ, c⟩ > 0` for some `c ∈ Y(S)`. Then `m(v, ·)/N` has a maximum `κ > 0`,
attained at a cocharacter of `S`. Only Kempf's theorem for the connected group `G°` is assumed
(`KempfOptimalOfInvariantForm`, proved in `CompleteReducibility.KempfConsequences`). The connected case is `exists_optimal_cochar_factorsThrough_torus_of_gcr`.

Steps:
* `conj_of_isKempfOptimal` (`G` connected): two optimal cocharacters `γ, γ'` of the same length are conjugate
  under `P_γ(k)`. After conjugating by `R_u(P_γ)` they have the same Levi subgroup, so they lie in one maximal
  torus, and there the optimal class of given length is unique, by convexity (`eq_of_optimal_of_torus`).
* `kempfOptimal_identityComponent`: Kempf's theorem for `G°` and the restriction of `N` to `Y(G°) = Y(G)`.
* `exists_optimal_cochar_levi_disc`: if `Ad(g) v ∈ kˣ v` and `γ` is optimal, then `g ∈ P_γ(k)`: `gγg⁻¹` is
  optimal of the same length, so it is `pγp⁻¹` with `p ∈ P_γ(k)`, and `p⁻¹g ∈ L_γ(k)`. (`N_G(P_γ) = P_γ` can
  fail for disconnected `G`, so the argument for connected `G` does not apply.)
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv

namespace AlgebraicGeometry
namespace GroupScheme

open scoped MonObj
section Cited

variable (k : Type u) [Field k] [IsAlgClosed k] (A : Type u) [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

/-- **Kempf's theorem for the length of an invariant form.** Let `G = Spec A` be connected reductive,
`T` a maximal torus, `b` a positive definite integral form on `Y(T)` invariant under the Weyl group, and `N` the
conjugation-invariant length on the cocharacters of `G` with `N(γ)² = b(γ, γ)` for `γ ∈ Y(T)`. Then
`KempfOptimal k A N`. Applied only to the identity component of a disconnected group.

Source: G. R. Kempf, *Instability in invariant theory*, Ann. of Math. 108 (1978), Theorem 3.4, p. 305.

Proved: `kempfOptimalOfInvariantForm` in `CompleteReducibility.KempfConsequences`. -/
def KempfOptimalOfInvariantForm [IsDomain A] : Prop :=
  IsReductive k ((Spec ↧A).asOver (Spec ↧k)) →
    ∀ (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)], IsMaxTorusIdeal k A I →
    ∀ b : LinearMap.BilinForm ℤ (CocharLattice k I),
      (∀ y z, b y z = b z y) → (∀ y, y ≠ 0 → 0 < b y y) →
      (∀ (w : WeylGroup k I) (y z : CocharLattice k I), b (w • y) (w • z) = b y z) →
    ∀ N : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) → ℝ, IsConjInvariantLength k A N →
      (∀ (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hg : CocharFactorsThrough I γ),
        N γ ^ 2 = ((b (cocharLatticeOf I γ hg) (cocharLatticeOf I γ hg) : ℤ) : ℝ)) →
      KempfOptimal k A N

end Cited

variable {k : Type u} [Field k] [IsAlgClosed k]

section General

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- A cocharacter is determined by its values on `kˣ`. -/
private lemma cochar_ext_cocharEval {c c' : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (h : ∀ t : kˣ, cocharEval (k := k) c t = cocharEval (k := k) c' t) : c = c' := by
  have halg : cocharAlg k c = cocharAlg k c' := AlgHom.ext fun a => sub_eq_zero.mp <|
    eq_zero_of_forall_laurentEvalT_eq_zero _ fun lam => by
      rw [map_sub, ← cocharEval_apply, ← cocharEval_apply, h lam, sub_self]
  apply Cocharacter.ext k
  rw [← mapMulEquiv_cocharAlg k c, ← mapMulEquiv_cocharAlg k c', halg]

variable [Algebra.FiniteType k A]

/-- `m(w, γ) + m(w, γ') ≤ m(w, γ γ')` for cocharacters of one torus. -/
private lemma minWeight_add_le (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    {γ γ' ρ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hγ : CocharFactorsThrough I γ)
    (hγ' : CocharFactorsThrough I γ') (hρ : CocharFactorsThrough I ρ)
    (h : cocharLatticeOf I ρ hρ = cocharLatticeOf I γ hγ + cocharLatticeOf I γ' hγ')
    {w : PointDerivation k A} (hw : w ≠ 0) : minWeight γ w + minWeight γ' w ≤ minWeight ρ w := by
  classical
  obtain ⟨α, hα⟩ : ∃ α, torusWeightProj I hT α (pdWeightProj ρ (minWeight ρ w) w) ≠ 0 := by
    by_contra! h0
    exact pdWeightProj_minWeight_ne_zero ρ hw (ext_torusWeightProj I hT fun α => by rw [h0 α, map_zero])
  rw [torusWeightProj_pdWeightProj I hT ρ hρ] at hα
  split_ifs at hα with hρα
  · have key : ∀ (δ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hδ : CocharFactorsThrough I δ),
        minWeight δ w ≤ cocharLatticeOf I δ hδ α := fun δ hδ => minWeight_le δ fun h0 => hα (by
      have h1 := torusWeightProj_pdWeightProj I hT δ hδ α (cocharLatticeOf I δ hδ α) w
      rw [ite_eq_left rfl, h0, map_zero] at h1
      exact h1.symm)
    rw [← hρα, h]
    exact add_le_add (key γ hγ) (key γ' hγ')
  · exact absurd rfl hα

omit [Algebra.FiniteType k A] [IsAlgClosed k] in
/-- Optimal cocharacters of the same length have the same `m(v, ·)`. -/
private lemma minWeight_eq_of_isKempfOptimal {N : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) → ℝ}
    (hN : IsConjInvariantLength k A N) {v : PointDerivation k A}
    {γ γ' : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (ho : IsKempfOptimal N v γ)
    (ho' : IsKempfOptimal N v γ') (hNN : N γ' = N γ) : minWeight γ' v = minWeight γ v := by
  have h1 : kempfRatio N v γ' = kempfRatio N v γ := le_antisymm (ho.2 _ ho'.1) (ho'.2 _ ho.1)
  unfold kempfRatio at h1
  rw [hNN] at h1
  exact_mod_cast (div_left_inj₀ (hN.2.1 γ ho.1).ne').mp h1

/-- **Uniqueness of the optimal class in a torus**, for a given length: strict convexity of `b`. -/
private lemma eq_of_optimal_of_torus (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) {b : LinearMap.BilinForm ℤ (CocharLattice k I)}
    (hb : ∀ y, y ≠ 0 → 0 < b y y) {N : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) → ℝ}
    (hN : IsConjInvariantLength k A N)
    (hNb : ∀ (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hg : CocharFactorsThrough I γ),
      N γ ^ 2 = ((b (cocharLatticeOf I γ hg) (cocharLatticeOf I γ hg) : ℤ) : ℝ))
    {w : PointDerivation k A} (hw : w ≠ 0) {γ γ' : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (hγ : CocharFactorsThrough I γ) (hγ' : CocharFactorsThrough I γ') (ho : IsKempfOptimal N w γ)
    (ho' : IsKempfOptimal N w γ') (hNN : N γ' = N γ) (hpos : 0 < minWeight γ w) : γ' = γ := by
  obtain ⟨ρ, hρ, hρy⟩ := exists_cocharLatticeOf_eq I hT (cocharLatticeOf I γ hγ + cocharLatticeOf I γ' hγ')
  have hadd := minWeight_add_le I hT hγ hγ' hρ hρy hw
  have hn := hN.2.1 γ ho.1
  have hmm := minWeight_eq_of_isKempfOptimal hN ho ho' hNN
  rw [hmm] at hadd
  have hρ1 : ρ ≠ trivialCocharacter k _ := by
    rintro rfl
    have := minWeight_trivial_nonpos hw
    omega
  have hnρ := hN.2.1 ρ hρ1
  have h2 := ho.2 ρ hρ1
  unfold kempfRatio at h2
  rw [div_le_div_iff₀ hnρ hn] at h2
  have hm : (0 : ℝ) < minWeight γ w := by exact_mod_cast hpos
  have hadd' : (minWeight γ w : ℝ) + minWeight γ w ≤ minWeight ρ w := by exact_mod_cast hadd
  have h3 : 2 * N γ ≤ N ρ := by
    refine le_of_mul_le_mul_left (?_ : (minWeight γ w : ℝ) * (2 * N γ) ≤ minWeight γ w * N ρ) hm
    calc (minWeight γ w : ℝ) * (2 * N γ) = (minWeight γ w + minWeight γ w) * N γ := by ring
      _ ≤ minWeight ρ w * N γ := mul_le_mul_of_nonneg_right hadd' hn.le
      _ ≤ _ := h2
  have h4 : 4 * N γ ^ 2 ≤ N ρ ^ 2 := by nlinarith
  have e1 := hNb γ hγ
  have e2 := hNb γ' hγ'
  have e3 := hNb ρ hρ
  rw [hNN] at e2
  rw [hρy] at e3
  set y := cocharLatticeOf I γ hγ with hy
  set y' := cocharLatticeOf I γ' hγ' with hy'
  have h5 : ((b (y' - y) (y' - y) : ℤ) : ℝ) ≤ 0 := by
    have : b (y' - y) (y' - y) = 2 * b y y + 2 * b y' y' - b (y + y') (y + y') := by
      simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]; ring
    rw [this]; push_cast
    rw [← e1, ← e2, ← e3]; linarith
  have h6 : y' - y = 0 := by
    by_contra h0
    exact absurd (by exact_mod_cast h5) (not_le.mpr (hb _ h0))
  exact cocharLatticeOf_injective I hT hγ' hγ (sub_eq_zero.mp h6)

omit [Algebra.FiniteType k A] in
/-- Optimality is invariant under simultaneous conjugation. -/
private lemma isKempfOptimal_cocharConj_Ad {N : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) → ℝ}
    (hN : IsConjInvariantLength k A N) {v : PointDerivation k A} (g : WithConv (A →ₐ[k] k))
    {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hγ : IsKempfOptimal N v γ) :
    IsKempfOptimal N (Ad g v) (cocharConj g γ) := by
  have hNc : ∀ (x : WithConv (A →ₐ[k] k)) δ, N (cocharConj x δ) = N δ := fun x δ => hN.2.2 _ δ
  have hne : ∀ (x : WithConv (A →ₐ[k] k)) δ, δ ≠ trivialCocharacter k _ → cocharConj x δ ≠ trivialCocharacter k _ :=
    fun x δ hδ h => by
      have h1 := hN.2.1 δ hδ
      rw [← hNc x, h, hN.1] at h1
      exact lt_irrefl _ h1
  have hr : ∀ δ, kempfRatio N (Ad g v) (cocharConj g δ) = kempfRatio N v δ := fun δ => by
    unfold kempfRatio
    rw [hNc, minWeight_cocharConj_Ad]
  refine ⟨hne g γ hγ.1, fun δ hδ => ?_⟩
  have e : cocharConj g (cocharConj g⁻¹ δ) = δ := cochar_ext_cocharEval fun t => by
    rw [cocharEval_cocharConj, cocharEval_cocharConj]; group
  rw [← e, hr, hr]
  exact hγ.2 _ (hne _ _ hδ)

end General

/-! ### Connected groups -/

section Connected

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- **Optimal cocharacters of the same length are conjugate under `P_γ(k)`** (`G` connected). -/
private lemma conj_of_isKempfOptimal (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I)
    {b : LinearMap.BilinForm ℤ (CocharLattice k I)} (hb : ∀ y, y ≠ 0 → 0 < b y y)
    {N : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) → ℝ} (hN : IsConjInvariantLength k A N)
    (hNb : ∀ (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hg : CocharFactorsThrough I γ),
      N γ ^ 2 = ((b (cocharLatticeOf I γ hg) (cocharLatticeOf I γ hg) : ℤ) : ℝ))
    (hK : KempfOptimal k A N) {v : PointDerivation k A} (hv : v ≠ 0)
    {γ γ' : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (ho : IsKempfOptimal N v γ)
    (ho' : IsKempfOptimal N v γ') (hNN : N γ' = N γ) (hpos : 0 < minWeight γ v) :
    ∃ p, KillsIdeal k A (dynamicParabolicIdeal k A γ) p ∧ cocharConj p γ = γ' := by
  obtain ⟨-, hP, hconj⟩ := hK v hv ⟨γ, hpos⟩
  have hPP : dynamicParabolic k A γ = dynamicParabolic k A γ' := by
    ext x
    obtain ⟨z, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
    rw [← killsIdeal_parabolic_iff_mem, ← killsIdeal_parabolic_iff_mem, hP γ γ' ho ho']
  obtain ⟨u', huU, hL⟩ := exists_dynamicUnipotent_dynamicLevi_conj_eq hred γ γ' hPP
  have huP := dynamicUnipotent_le_dynamicParabolic k A γ huU
  have ho1 := hconj γ ho u' huP
  obtain ⟨u, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective u'
  refine ⟨u, (killsIdeal_parabolic_iff_mem γ u).mpr huP, ?_⟩
  change IsKempfOptimal N v (cocharConj u γ) at ho1
  change dynamicLevi k A (cocharConj u γ) = _ at hL
  have hN1 : N (cocharConj u γ) = N γ := hN.2.2 _ γ
  generalize cocharConj u γ = γ₁ at ho1 hL hN1 ⊢
  -- a maximal torus containing `γ₁` and `γ'`
  obtain ⟨I', hT', hle⟩ := exists_isMaxTorusIdeal_dynamicLeviIdeal_le (k := k) γ₁
  have _ := hT'.isHopfIdeal
  have _ := hT'.isDomain
  have hle' : dynamicLeviIdeal k A γ' ≤ I' := le_of_forall_killsIdeal (k := k) _ _ fun x hx => by
    rw [killsIdeal_levi_iff_mem, ← hL, ← killsIdeal_levi_iff_mem]
    exact fun a ha => hx a (hle ha)
  have hc₁ := cocharFactorsThrough_of_dynamicLeviIdeal_le γ₁ hT' hle
  have hc' := cocharFactorsThrough_of_dynamicLeviIdeal_le γ' hT' hle'
  obtain ⟨g, hg⟩ := maximalTori_conjugate I hT.isTorus hT.forall_eq I' hT'.isTorus hT'.forall_eq
  have hd₁ := (cocharFactorsThrough_cocharConj_iff g I' γ₁).2 hc₁
  have hd' := (cocharFactorsThrough_cocharConj_iff g I' γ').2 hc'
  rw [hg] at hd₁ hd'
  have hw : Ad g v ≠ 0 := (map_ne_zero_iff _ (Ad g).injective).mpr hv
  have e := eq_of_optimal_of_torus I hT.isTorus hb hN hNb hw hd' hd₁
    (isKempfOptimal_cocharConj_Ad hN g ho') (isKempfOptimal_cocharConj_Ad hN g ho1)
    (((hN.2.2 _ γ₁).trans (hN1.trans hNN.symm)).trans (hN.2.2 _ γ').symm) (by
      rw [minWeight_cocharConj_Ad, minWeight_eq_of_isKempfOptimal hN ho ho' hNN]
      exact hpos)
  refine cochar_ext_cocharEval fun t => ?_
  have h1 := congrArg (fun c => g⁻¹ * cocharEval (k := k) c t * g) e
  simp only [cocharEval_cocharConj] at h1
  calc cocharEval (k := k) γ₁ t = g⁻¹ * (g * cocharEval (k := k) γ₁ t * g⁻¹) * g := by group
    _ = _ := h1
    _ = _ := by group

end Connected

/-! ### Passage to the identity component -/

section Identity

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

local notation "J₀" => identityComponentIdeal k A
local notation "π₀" => Bialgebra.Quotient.mkBialgHom (R := k) (identityComponentIdeal k A)

/-- A cocharacter of `G°`, as a cocharacter of `G`. -/
private noncomputable def idCochar (τ : Cocharacter k ((Spec ↧(A ⧸ J₀)).asOver (Spec ↧k))) :
    Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) := Cocharacter.map k (ofBialgHom π₀) τ

private lemma idCochar_eq (τ : Cocharacter k ((Spec ↧(A ⧸ J₀)).asOver (Spec ↧k))) :
    idCochar τ = Cocharacter.map k (ofBialgHom π₀) τ := rfl

attribute [local irreducible] idCochar

private lemma cocharAlg_idCochar (τ : Cocharacter k ((Spec ↧(A ⧸ J₀)).asOver (Spec ↧k))) (a : A) :
    cocharAlg k (idCochar τ) a = cocharAlg k τ (Ideal.Quotient.mk J₀ a) := by
  rw [idCochar_eq, cocharAlg_map]; rfl

private lemma cocharEval_idCochar (τ : Cocharacter k ((Spec ↧(A ⧸ J₀)).asOver (Spec ↧k))) (t : kˣ) :
    cocharEval (k := k) (idCochar τ) t = kPointsPullHom (k := k) π₀ (cocharEval (k := k) τ t) := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  rw [cocharEval_apply, cocharAlg_idCochar]; rfl

private lemma idCochar_injective : Function.Injective (idCochar (k := k) (A := A)) := fun τ τ' h =>
  cochar_ext_cocharEval fun t => kPointsPullHom_mk_injective J₀ (by
    rw [← cocharEval_idCochar, ← cocharEval_idCochar, h])

private lemma idCochar_cocharRestrict (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (h : CocharFactorsThrough J₀ γ) : idCochar (cocharRestrict J₀ γ h) = γ :=
  cochar_ext_cocharEval fun t => by
    rw [cocharEval_idCochar, kPointsPullHom_cocharEval_cocharRestrict]

private lemma exists_idCochar_eq (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    ∃ τ, idCochar τ = γ :=
  ⟨_, idCochar_cocharRestrict γ (cocharFactorsThrough_identityComponentIdeal' γ)⟩

private lemma idCochar_eq_trivial_iff (τ : Cocharacter k ((Spec ↧(A ⧸ J₀)).asOver (Spec ↧k))) :
    idCochar τ = trivialCocharacter k _ ↔ τ = trivialCocharacter k _ := by
  have h0 : idCochar (trivialCocharacter k ((Spec ↧(A ⧸ J₀)).asOver (Spec ↧k))) = trivialCocharacter k _ :=
    cochar_ext_cocharEval fun t => by
      rw [cocharEval_idCochar, cocharEval_trivialCocharacter, cocharEval_trivialCocharacter, map_one]
  exact ⟨fun h => idCochar_injective (h.trans h0.symm), fun h => h ▸ h0⟩

private lemma idCochar_cocharConj (g : WithConv ((A ⧸ J₀) →ₐ[k] k))
    (τ : Cocharacter k ((Spec ↧(A ⧸ J₀)).asOver (Spec ↧k))) :
    idCochar (k := k) (A := A) (cocharConj g τ) = cocharConj (kPointsPullHom (k := k) π₀ g) (idCochar τ) :=
  cochar_ext_cocharEval fun t => by
    have h1 := cocharEval_idCochar (k := k) (A := A) (cocharConj g τ) t
    have h2 := cocharEval_cocharConj g τ t
    have h3 := cocharEval_cocharConj (kPointsPullHom (k := k) π₀ g) (idCochar τ) t
    have h4 := cocharEval_idCochar τ t
    rw [h2, map_mul, map_mul, map_inv, ← h4] at h1
    exact h1.trans h3.symm

/-- `P_{G°}(τ) = G° ∩ P_G(τ)` on points. -/
private lemma killsIdeal_parabolic_idCochar (τ : Cocharacter k ((Spec ↧(A ⧸ J₀)).asOver (Spec ↧k)))
    (x : WithConv ((A ⧸ J₀) →ₐ[k] k)) :
    KillsIdeal k (A ⧸ J₀) (dynamicParabolicIdeal k (A ⧸ J₀) τ) x ↔
      KillsIdeal k A (dynamicParabolicIdeal k A (idCochar τ)) (kPointsPullHom (k := k) π₀ x) := by
  have hc := cocharFactorsThrough_identityComponentIdeal' (idCochar τ)
  have e : cocharRestrict J₀ (idCochar τ) hc = τ := idCochar_injective (idCochar_cocharRestrict _ hc)
  rw [← killsIdeal_map_mk_iff_pull, map_mk_dynamicParabolicIdeal J₀ _ hc, e]

private lemma minWeight_idCochar (τ : Cocharacter k ((Spec ↧(A ⧸ J₀)).asOver (Spec ↧k)))
    (v : PointDerivation k (A ⧸ J₀)) :
    minWeight (idCochar τ) (PointDerivation.map π₀ v) = minWeight τ v := by
  unfold minWeight
  congr 1
  ext n
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, idCochar_eq, ← pdWeightProj_map]
  exact map_ne_zero_iff _ (subgroupLieMap_injective J₀)

private lemma isKempfOptimal_idCochar {N : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) → ℝ}
    {τ : Cocharacter k ((Spec ↧(A ⧸ J₀)).asOver (Spec ↧k))} {v : PointDerivation k (A ⧸ J₀)} :
    IsKempfOptimal N (PointDerivation.map π₀ v) (idCochar τ) ↔ IsKempfOptimal (N ∘ idCochar (k := k) (A := A)) v τ := by
  have hr : ∀ σ, kempfRatio N (PointDerivation.map π₀ v) (idCochar σ) = kempfRatio (N ∘ idCochar (k := k) (A := A)) v σ :=
    fun σ => by unfold kempfRatio; rw [minWeight_idCochar]; rfl
  constructor
  · rintro ⟨h1, h⟩
    refine ⟨fun e => h1 ((idCochar_eq_trivial_iff τ).mpr e), fun σ hσ => ?_⟩
    have h2 := h (idCochar σ) fun e => hσ ((idCochar_eq_trivial_iff σ).mp e)
    rw [hr σ, hr τ] at h2
    exact h2
  · rintro ⟨h1, h⟩
    refine ⟨fun e => h1 ((idCochar_eq_trivial_iff τ).mp e), fun γ hγ => ?_⟩
    obtain ⟨σ, rfl⟩ := exists_idCochar_eq γ
    rw [hr σ, hr τ]
    exact h σ fun e => hγ ((idCochar_eq_trivial_iff σ).mpr e)

private lemma isConjInvariantLength_idCochar {N : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) → ℝ}
    (hN : IsConjInvariantLength k A N) : IsConjInvariantLength k (A ⧸ J₀) (N ∘ idCochar (k := k) (A := A)) := by
  refine ⟨?_, fun τ hτ => hN.2.1 _ ((idCochar_eq_trivial_iff τ).not.mpr hτ), fun p τ => ?_⟩
  · change N (idCochar _) = 0
    rw [(idCochar_eq_trivial_iff _).mpr rfl, hN.1]
  · obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A ⧸ J₀) (T := k)).surjective p
    change N (idCochar (k := k) (A := A) (cocharConj g τ)) = N (idCochar τ)
    rw [idCochar_cocharConj]
    exact hN.2.2 _ _

/-- **Kempf's theorem for `G°` and the restriction of `N`**, together with the form on `Y(T)`, `T ≤ G°`,
which gives this restriction. -/
private lemma kempfOptimal_identityComponent [_root_.IsReduced A]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hK : KempfOptimalOfInvariantForm k (A ⧸ J₀))
    {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I)
    {b : LinearMap.BilinForm ℤ (CocharLattice k I)} (hbs : ∀ y z, b y z = b z y)
    {N : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) → ℝ} (hN : IsConjInvariantLength k A N)
    (hNb : ∀ (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hg : CocharFactorsThrough I γ),
      N γ ^ 2 = ((b (cocharLatticeOf I γ hg) (cocharLatticeOf I γ hg) : ℤ) : ℝ)) :
    KempfOptimal k (A ⧸ J₀) (N ∘ idCochar (k := k) (A := A)) ∧
    ∃ (I₀ : Ideal (A ⧸ J₀)) (_ : I₀.IsHopfIdeal k) (_ : IsDomain ((A ⧸ J₀) ⧸ I₀))
      (_ : IsMaxTorusIdeal k (A ⧸ J₀) I₀) (b₀ : LinearMap.BilinForm ℤ (CocharLattice k I₀)),
      (∀ y, y ≠ 0 → 0 < b₀ y y) ∧
      ∀ (τ : Cocharacter k ((Spec ↧(A ⧸ J₀)).asOver (Spec ↧k))) (hg : CocharFactorsThrough I₀ τ),
        (N ∘ idCochar (k := k) (A := A)) τ ^ 2 = ((b₀ (cocharLatticeOf I₀ τ hg) (cocharLatticeOf I₀ τ hg) : ℤ) : ℝ) := by
  have _ : Algebra.FiniteType k (A ⧸ J₀) := finiteType_quotient _
  have _ : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp inferInstance
  have hJI : J₀ ≤ I := identityComponentIdeal_le_of_isPrime I
  have hT₀ := hT.map_mk J₀ hJI
  set I₀ := I.map (Ideal.Quotient.mk J₀) with hI₀
  have _ := hT₀.isHopfIdeal
  have _ := hT₀.isDomain
  have hle : I ≤ I₀.comap π₀ := fun a ha => Ideal.mem_map_of_mem _ ha
  let r : CocharLattice k I₀ →ₗ[ℤ] CocharLattice k I :=
    (AddMonoidHom.compHom' (charLatticeRes π₀ I I₀ hle)).toIntLinearMap
  have hr : ∀ (τ : Cocharacter k ((Spec ↧(A ⧸ J₀)).asOver (Spec ↧k))) (hτ : CocharFactorsThrough I₀ τ),
      ∃ h : CocharFactorsThrough I (idCochar τ), cocharLatticeOf I (idCochar τ) h = r (cocharLatticeOf I₀ τ hτ) :=
    fun τ hτ => by
      rw [idCochar_eq]
      exact ⟨cocharFactorsThrough_map hle hτ, cocharLatticeOf_map hle hτ⟩
  let b₀ : LinearMap.BilinForm ℤ (CocharLattice k I₀) := b.compl₁₂ r r
  have hb₀ : ∀ y z, b₀ y z = b (r y) (r z) := fun _ _ => rfl
  have hNb₀ : ∀ (τ : Cocharacter k ((Spec ↧(A ⧸ J₀)).asOver (Spec ↧k))) (hg : CocharFactorsThrough I₀ τ),
      (N ∘ idCochar (k := k) (A := A)) τ ^ 2 = ((b₀ (cocharLatticeOf I₀ τ hg) (cocharLatticeOf I₀ τ hg) : ℤ) : ℝ) :=
    fun τ hτ => by
      obtain ⟨h, e⟩ := hr τ hτ
      rw [hb₀, ← e]
      exact hNb _ _
  have hN₀ := isConjInvariantLength_idCochar hN
  have hpos₀ : ∀ y, y ≠ 0 → 0 < b₀ y y := fun y hy => by
    obtain ⟨τ, hτ, rfl⟩ := exists_cocharLatticeOf_eq I₀ hT₀.isTorus y
    have h1 : τ ≠ trivialCocharacter k _ := by
      rintro rfl
      exact hy (cocharLatticeOf_trivialCocharacter I₀)
    have h2 := pow_pos (hN₀.2.1 τ h1) 2
    rw [hNb₀ τ hτ] at h2
    exact_mod_cast h2
  have hdiag : ∀ (w : WeylGroup k I₀) (y : CocharLattice k I₀), b₀ (w • y) (w • y) = b₀ y y := fun w y => by
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    obtain ⟨τ, hτ, rfl⟩ := exists_cocharLatticeOf_eq I₀ hT₀.isTorus y
    obtain ⟨σ, hσ, hσy⟩ := exists_cocharLatticeOf_eq I₀ hT₀.isTorus
      ((QuotientGroup.mk n : WeylGroup k I₀) • cocharLatticeOf I₀ τ hτ)
    have e : σ = cocharConj n.1 τ := cochar_ext_cocharEval fun t => by
      rw [cocharEval_eq_conj_of_cocharLatticeOf_eq_smul I₀ hT₀.isTorus n τ σ hτ hσ hσy, cocharEval_cocharConj]
    have h1 : (N ∘ idCochar (k := k) (A := A)) σ = (N ∘ idCochar (k := k) (A := A)) τ := by rw [e]; exact hN₀.2.2 _ τ
    have h2 := hNb₀ σ hσ
    rw [h1, hNb₀ τ hτ, hσy] at h2
    exact_mod_cast h2.symm
  have hs₀ : ∀ y z, b₀ y z = b₀ z y := fun y z => hbs _ _
  refine ⟨hK (isReductive_quotient_identityComponentIdeal hred) I₀ hT₀ b₀ hs₀ hpos₀ (fun w y z => ?_) _ hN₀ hNb₀,
    I₀, inferInstance, inferInstance, hT₀, b₀, hpos₀, hNb₀⟩
  have h1 := hdiag w (y + z)
  rw [smul_add] at h1
  simp only [map_add, LinearMap.add_apply] at h1
  have h2 := hdiag w y
  have h3 := hdiag w z
  have h4 := hs₀ y z
  have h5 := hs₀ (w • y) (w • z)
  omega

end Identity

/-! ### The optimal class of a completely reducible subgroup -/

section Main

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]

/-- **Kempf's theorem for disconnected `G`, Levi form.** Let `G = Spec A` be reductive, `N` the conjugation
invariant length given by a positive definite form `b` on `Y(T)`, and `v ≠ 0` in `Lie G` unstable. Then
`m(v, ·)/N` has a maximum `κ > 0`, and a `G`-completely reducible `H ≤ G(k)` stabilising the line `k v` lies in
`L_γ` for some `γ` attaining `κ`. Only Kempf's theorem for `G°` is assumed. -/
theorem exists_optimal_cochar_levi_disc (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hK : KempfOptimalOfInvariantForm k (A ⧸ identityComponentIdeal k A))
    {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I)
    {b : LinearMap.BilinForm ℤ (CocharLattice k I)} (hbs : ∀ y z, b y z = b z y)
    {N : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) → ℝ} (hN : IsConjInvariantLength k A N)
    (hNb : ∀ (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hg : CocharFactorsThrough I γ),
      N γ ^ 2 = ((b (cocharLatticeOf I γ hg) (cocharLatticeOf I γ hg) : ℤ) : ℝ))
    {v : PointDerivation k A} (hv : v ≠ 0)
    (hunst : ∃ ν₀ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)), 0 < minWeight ν₀ v)
    (H : Subgroup (WithConv (A →ₐ[k] k)))
    (hH : IsGCompletelyReducible k A (H.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    (hstab : ∀ a ∈ H, ∃ c : k, c ≠ 0 ∧ Ad a v = c • v) :
    ∃ κ : ℝ, 0 < κ ∧ (∀ γ, γ ≠ trivialCocharacter k _ → kempfRatio N v γ ≤ κ) ∧
      ∃ γ, γ ≠ trivialCocharacter k _ ∧ kempfRatio N v γ = κ ∧
        H.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom ≤ dynamicLevi k A γ := by
  have _ : Algebra.FiniteType k (A ⧸ identityComponentIdeal k A) := finiteType_quotient _
  have hred₀ := isReductive_quotient_identityComponentIdeal hred
  obtain ⟨hK₀, I₀, _, _, hT₀, b₀, hb₀, hNb₀⟩ := kempfOptimal_identityComponent hred hK hT hbs hN hNb
  have hN₀ := isConjInvariantLength_idCochar hN
  obtain ⟨v₀, rfl⟩ : ∃ w, PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k) (identityComponentIdeal k A)) w = v :=
    (bijective_subgroupLieMap_identityComponentIdeal k A).2 v
  have hv₀ : v₀ ≠ 0 := by rintro rfl; exact hv (map_zero _)
  obtain ⟨ν, hν⟩ := hunst
  have hν1 : ν ≠ trivialCocharacter k _ := by
    rintro rfl
    exact absurd (minWeight_trivial_nonpos hv) (not_le.mpr hν)
  obtain ⟨ν₀, rfl⟩ := exists_idCochar_eq ν
  obtain ⟨⟨γ₀, hγ₀⟩, -, hconj⟩ := hK₀ v₀ hv₀ ⟨ν₀, by rwa [minWeight_idCochar] at hν⟩
  have hγ := isKempfOptimal_idCochar.mpr hγ₀
  have hκ : 0 < kempfRatio N (PointDerivation.map _ v₀) (idCochar γ₀) :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hν) (hN.2.1 _ hν1)) (hγ.2 _ hν1)
  have hm₀ : 0 < minWeight γ₀ v₀ := by
    have h1 := (div_pos_iff_of_pos_right (hN.2.1 _ hγ.1)).mp hκ
    rw [minWeight_idCochar] at h1
    exact_mod_cast h1
  refine ⟨_, hκ, hγ.2, ?_⟩
  -- `H ≤ P_γ`
  have hHP : H.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom ≤
      dynamicParabolic k A (idCochar γ₀) := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨c, hc, hac⟩ := hstab a ha
    have hopt := isKempfOptimal_cocharConj hN hc hac hγ
    obtain ⟨γ', hγ'⟩ := exists_idCochar_eq (cocharConj a (idCochar γ₀))
    rw [← hγ'] at hopt
    obtain ⟨p, hp, hpγ⟩ := conj_of_isKempfOptimal hred₀ hT₀ hb₀ hN₀ hNb₀ hK₀ hv₀ hγ₀
      (isKempfOptimal_idCochar.mp hopt) (by
        change N (idCochar γ') = N (idCochar γ₀)
        rw [hγ']; exact hN.2.2 _ _) hm₀
    rw [killsIdeal_parabolic_idCochar, killsIdeal_parabolic_iff_mem] at hp
    set q := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) (identityComponentIdeal k A)) p
    have hqa : cocharConj q (idCochar γ₀) = cocharConj a (idCochar γ₀) := by
      rw [← hγ', ← hpγ, idCochar_cocharConj]
    have hl : KillsIdeal k A (dynamicLeviIdeal k A (idCochar γ₀)) (q⁻¹ * a) := by
      rw [killsIdeal_dynamicLeviIdeal_iff_commute]
      intro t
      have h1 := congrArg (fun c => q⁻¹ * cocharEval (k := k) c t * a) hqa
      simp only [cocharEval_cocharConj] at h1
      calc _ = q⁻¹ * (q * cocharEval (k := k) (idCochar γ₀) t * q⁻¹) * a := by group
        _ = _ := h1
        _ = _ := by group
    have hl' := (killsIdeal_parabolic_iff_mem _ _).mp fun x hx =>
      hl x (dynamicParabolicIdeal_le_dynamicLeviIdeal k A _ hx)
    have h2 := mul_mem hp hl'
    rw [← map_mul, mul_inv_cancel_left] at h2
    exact h2
  -- complete reducibility
  obtain ⟨L, ⟨ν', hPν, rfl⟩, hHL⟩ := hH _ hHP
  obtain ⟨u', huU, hLev⟩ := exists_dynamicUnipotent_dynamicLevi_conj_eq hred _ ν' hPν
  obtain ⟨u, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective u'
  have huk := (killsIdeal_unipotent_iff_mem _ u).mpr huU
  have _ : IsDomain (A ⧸ dynamicUnipotentIdeal k A (idCochar γ₀)) := isDomain_dynamicUnipotent _
  have _ : (dynamicUnipotentIdeal k A (idCochar γ₀)).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  obtain ⟨u₀, rfl⟩ := exists_kPointsPullHom_mk_eq (identityComponentIdeal k A) (g := u) fun a ha =>
    huk a (identityComponentIdeal_le_of_isPrime (dynamicUnipotentIdeal k A (idCochar γ₀)) ha)
  have hu₀ := (killsIdeal_parabolic_idCochar γ₀ u₀).mpr
    ((killsIdeal_parabolic_iff_mem _ _).mpr (dynamicUnipotent_le_dynamicParabolic k A _ huU))
  have hopt₀ : IsKempfOptimal (N ∘ idCochar (k := k) (A := A)) v₀ (cocharConj u₀ γ₀) :=
    hconj γ₀ hγ₀ _ ((killsIdeal_parabolic_iff_mem _ _).mp hu₀)
  have hopt := isKempfOptimal_idCochar.mpr hopt₀
  rw [idCochar_cocharConj] at hopt
  refine ⟨_, hopt.1, le_antisymm (hγ.2 _ hopt.1) (hopt.2 _ hγ.1), ?_⟩
  change _ ≤ dynamicLevi k A (cocharConj _ _)
  exact hHL.trans hLev.symm.le

/-- **Optimal cocharacter through a maximal torus of `C_G(J)°`, `G` possibly disconnected.** Let `G = Spec A` be
reductive, `N` the length given by an `N_G(T)/C_G(T)`-invariant inner product on `Y(T)`, `J ≤ G(k)`
`G`-completely reducible, `S` a maximal torus of `C_G(J)°`, `χ ∈ X(S)` and `c ∈ Y(S)` with `⟨χ, c⟩ > 0`, and
`v ≠ 0` in `Lie(G)^J ∩ Lie(G)_χ`. Then `m(v, ·)/N` has a maximum `κ > 0` over nontrivial cocharacters, attained at
one of `S`. Only Kempf's theorem for `G°` is assumed. -/
theorem exists_optimal_disc (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hK : KempfOptimalOfInvariantForm k (A ⧸ identityComponentIdeal k A))
    {I_T : Ideal A} [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)] (hT : IsMaxTorusIdeal k A I_T)
    {b : LinearMap.BilinForm ℤ (CocharLattice k I_T)} {B : LinearMap.BilinForm ℚ (CharLattice k I_T →+ ℚ)}
    {N : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) → ℝ}
    (hB : IsInvForm (WeylGroup k I_T) B) (hBb : ∀ y z, B (toQ y) (toQ z) = (b y z : ℚ))
    (hN : IsConjInvariantLength k A N)
    (hNb : ∀ (gam : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hg : CocharFactorsThrough I_T gam),
        N gam ^ 2 = ((b (cocharLatticeOf I_T gam hg) (cocharLatticeOf I_T gam hg) : ℤ) : ℝ))
    (J : Subgroup (WithConv (A →ₐ[k] k)))
    (hJ : IsGCompletelyReducible k A (J.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    {I : Ideal (A ⧸ centralizerIdentityIdeal k A (J : Set (WithConv (A →ₐ[k] k))))}
    (hI : IsMaxTorusIdeal k (A ⧸ centralizerIdentityIdeal k A (J : Set (WithConv (A →ₐ[k] k)))) I)
    {I_S : Ideal A} [I_S.IsHopfIdeal k] [IsDomain (A ⧸ I_S)] (hSI : I.comap (Ideal.Quotient.mk _) = I_S)
    (hS : IsTorus k ((Spec ↧(A ⧸ I_S)).asOver (Spec ↧k)))
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hc : CocharFactorsThrough I_S c)
    {χ : CharLattice k I_S} (hχ : 0 < cocharLatticeOf I_S c hc χ)
    {v : PointDerivation k A} (hv : v ≠ 0) (hvJ : v ∈ lieFixed J) (hvχ : v ∈ pdWeightSpace I_S hS χ) :
    ∃ κ : ℝ, 0 < κ ∧ (∀ gam, gam ≠ trivialCocharacter k _ → kempfRatio N v gam ≤ κ) ∧
      ∃ gam, CocharFactorsThrough I_S gam ∧ gam ≠ trivialCocharacter k _ ∧ kempfRatio N v gam = κ := by
  have hbs : ∀ y z, b y z = b z y := fun y z => by
    have := hB.symm (toQ y) (toQ z)
    rw [hBb, hBb] at this
    exact_mod_cast this
  have hSJ : ∀ s, KillsIdeal k A I_S s → ∀ x ∈ J, Commute x s := fun s hs x hx =>
    commute_of_killsIdeal_comap_centralizerIdentity J (hSI ▸ hs) hx
  let e := Spec.mapMulEquiv (R := k) (S := A) (T := k)
  let Sk : Set (WithConv (A →ₐ[k] k)) := {s | KillsIdeal k A I_S s}
  let H := Subgroup.closure ((J : Set (WithConv (A →ₐ[k] k))) ∪ Sk)
  have hHmap : H.map e.toMonoidHom = Subgroup.closure (((J.map e.toMonoidHom :
      Subgroup (Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k))) : Set _) ∪
      {p | ∃ s : WithConv (A →ₐ[k] k), KillsIdeal k A I_S s ∧ e s = p}) := by
    rw [MonoidHom.map_closure, Set.image_union, Subgroup.coe_map]
    rfl
  have hHcr : IsGCompletelyReducible k A (H.map e.toMonoidHom) := by
    rw [hHmap]
    refine isGCompletelyReducible_closure_union_of_isTorus_commute _ hJ I_S ⟨inferInstance, inferInstance, hS⟩
      fun s hs y hy => ?_
    obtain ⟨x, hx, rfl⟩ := hy
    exact ((hSJ s hs x hx).symm).map e.toMonoidHom
  have hstab : ∀ a ∈ H, ∃ c : k, c ≠ 0 ∧ Ad a v = c • v := by
    refine exists_ad_eq_smul_of_mem_closure_of_forall_mem fun a ha => ?_
    rcases ha with ha | ha
    · exact ⟨1, one_ne_zero, by rw [one_smul]; exact hvJ a ha⟩
    · exact Ad_eq_smul_of_mem_pdWeightSpace I_S hS ha hvχ
  obtain ⟨κ, hκ, hle, γ, hγ1, hγκ, hHL⟩ := exists_optimal_cochar_levi_disc hred hK hT hbs hN hNb hv
    ⟨c, by rw [minWeight_eq_of_mem_pdWeightSpace I_S hS hv hvχ hc]; exact hχ⟩ H hHcr hstab
  have hkill : ∀ a ∈ H, KillsIdeal k A (dynamicLeviIdeal k A γ) a := fun a ha =>
    (killsIdeal_levi_iff_mem γ a).mpr (hHL ⟨a, ha, rfl⟩)
  have hγJ : ∀ lam : kˣ, ∀ x ∈ J, Commute x (cocharEval (k := k) γ lam) := fun lam x hx =>
    (((killsIdeal_dynamicLeviIdeal_iff_commute γ x).mp
      (hkill x (Subgroup.subset_closure (Or.inl hx)))) lam).symm
  have hγS : dynamicLeviIdeal k A γ ≤ I_S :=
    le_of_forall_killsIdeal (k := k) _ _ fun s hs => hkill s (Subgroup.subset_closure (Or.inr hs))
  subst hSI
  exact ⟨κ, hκ, hle, γ, cocharFactorsThrough_maxTorus_centralizerIdentity J hI γ hγJ hγS, hγ1, hγκ⟩

end Main

end GroupScheme
end AlgebraicGeometry
