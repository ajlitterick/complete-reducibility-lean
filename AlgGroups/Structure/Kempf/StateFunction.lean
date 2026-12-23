import AlgGroups.Structure.Kempf.BruhatDecomposition
import AlgGroups.Structure.Kempf.QuadraticMin
import AlgGroups.Structure.RootDatumBridge

/-!
# Kempf's theorem for functions with finitely many states

Let `G = Spec A` be connected reductive over `k = k̄`, `T = Spec (A ⧸ I)` a maximal torus, and `N` a conjugation-invariant length on the cocharacters of
`G` with `N(γ)² = b(γ, γ)` on `Y(T)` for a positive definite integral form `b`.

`IsStateFunction I m` says that the function `m : Y(G) → ℤ` has the two properties of the function `γ ↦ m(v, γ)` (least weight of `γ` in `v`) of a vector
`v` of a `G`-module used in Kempf's proof:

* there is a finite set `Φ₀` of characters of `T` such that for every `g ∈ G(k)` there is a nonempty `S ⊆ Φ₀` with `m(g⁻¹ δ g) = min_{χ ∈ S} ⟨χ, δ⟩` for all
  `δ ∈ Y(T)`;
* `m(γ) ≤ m(p γ p⁻¹)` for `p ∈ P_γ(k)`.

Let `m` be a state function which is positive somewhere. The cocharacters at which `m/N` is maximal are called optimal (`IsOptimalFor`).

* `IsStateFunction.exists_isOptimalFor`: optimal cocharacters exist.
* `IsStateFunction.parSubgroup_eq_of_isOptimalFor`: they all have the same parabolic subgroup `P`; two of the same length are conjugate under `P(k)`.
* `IsStateFunction.isOptimalFor_cocharConj`: they are stable under conjugation by `P(k)`.

This is the argument of G. R. Kempf, *Instability in invariant theory*, Ann. of Math. 108 (1978), Lemma 2.3 and Theorem 3.4. Existence:
`exists_max_ratio` for each of the finitely many states. Uniqueness: two parabolic subgroups contain a common maximal torus (`exists_common_maxTorus`), and
in a torus the optimal ray is unique since `b` is positive definite.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A]

section General

variable [IsAlgClosed k]

/-- A cocharacter is determined by its values on `kˣ`. -/
lemma cocharacter_ext_cocharEval {c c' : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (h : ∀ t : kˣ, cocharEval (k := k) c t = cocharEval (k := k) c' t) : c = c' := by
  have halg : cocharAlg k c = cocharAlg k c' := AlgHom.ext fun a => sub_eq_zero.mp <|
    eq_zero_of_forall_laurentEvalT_eq_zero _ fun lam => by
      rw [map_sub, ← cocharEval_apply, ← cocharEval_apply, h lam, sub_self]
  apply Cocharacter.ext k
  rw [← mapMulEquiv_cocharAlg k c, ← mapMulEquiv_cocharAlg k c', halg]

lemma cocharConj_cocharConj (x y : WithConv (A →ₐ[k] k)) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    cocharConj x (cocharConj y c) = cocharConj (x * y) c := cocharacter_ext_cocharEval fun t => by
  simp only [cocharEval_cocharConj]; group

lemma cocharConj_one (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) : cocharConj 1 c = c := cocharacter_ext_cocharEval fun t => by
  simp only [cocharEval_cocharConj]; group

omit [IsAlgClosed k] in
/-- `P_{pγp⁻¹} = P_γ` for `p ∈ P_γ`. -/
lemma parSubgroup_cocharConj_of_mem {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {p : WithConv (A →ₐ[k] k)} (hp : p ∈ parSubgroup k k γ) :
    parSubgroup k k (cocharConj p γ) = parSubgroup k k γ := by
  ext x
  rw [mem_parSubgroup_conj_iff]
  refine ⟨fun h => ?_, fun h => mul_mem (mul_mem (inv_mem hp) h) hp⟩
  have := mul_mem (mul_mem hp h) (inv_mem hp)
  rwa [show p * (p⁻¹ * x * p) * p⁻¹ = x by group] at this

end General

/-- `m : Y(G) → ℤ` has finitely many states with respect to the subgroup `T = Spec (A ⧸ I)` (a maximal torus in all applications), and does not decrease under conjugation of `γ` by
`P_γ(k)`. See the module docstring. -/
structure IsStateFunction (I : Ideal A) [I.IsHopfIdeal k] (m : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) → ℤ) : Prop where
  /-- Finitely many states. -/
  states : ∃ Φ₀ : Finset (CharLattice k I), ∀ g : WithConv (A →ₐ[k] k), ∃ S ⊆ Φ₀,
    ∀ (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hγ : CocharFactorsThrough I (cocharConj g γ)),
      (∀ χ ∈ S, m γ ≤ cocharLatticeOf I _ hγ χ) ∧ ∃ χ ∈ S, m γ = cocharLatticeOf I _ hγ χ
  /-- Conjugation by `P_γ(k)`. -/
  parabolic : ∀ (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))), ∀ p ∈ parSubgroup k k γ, m γ ≤ m (cocharConj p γ)

/-- `γ` is nontrivial and maximises `m/N` among the nontrivial cocharacters. -/
def IsOptimalFor (N : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) → ℝ) (m : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) → ℤ)
    (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) : Prop :=
  γ ≠ trivialCocharacter k _ ∧ ∀ γ', γ' ≠ trivialCocharacter k _ → (m γ' : ℝ) / N γ' ≤ m γ / N γ

variable [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A]
variable {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

omit [Algebra.FiniteType k A] [IsDomain A] in
variable (I) in
lemma free_cocharLattice' (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) [Algebra.FiniteType k A] : Module.Free ℤ (CocharLattice k I) := by
  have _ : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT
  have _ : Module.Free ℤ (CharLattice k I) := free_charLattice I hT
  exact Module.Free.of_equiv (addMonoidHomLequivInt (B := ℤ) ℤ (A := CharLattice k I)).symm

namespace IsStateFunction

variable {m : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) → ℤ}

omit [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
lemma eq_cocharConj (hm : IsStateFunction I m) {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {p : WithConv (A →ₐ[k] k)}
    (hp : p ∈ parSubgroup k k γ) : m (cocharConj p γ) = m γ := by
  refine le_antisymm ?_ (hm.parabolic γ p hp)
  have h := hm.parabolic (cocharConj p γ) p⁻¹ (by rw [parSubgroup_cocharConj_of_mem hp]; exact inv_mem hp)
  rwa [cocharConj_cocharConj, inv_mul_cancel, cocharConj_one] at h

omit [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
/-- A cocharacter at which `m` is positive is nontrivial. -/
lemma ne_trivial (hm : IsStateFunction I m) {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (h : 0 < m γ) :
    γ ≠ trivialCocharacter k _ := by
  rintro rfl
  obtain ⟨Φ₀, hΦ⟩ := hm.states
  obtain ⟨S, -, hS⟩ := hΦ 1
  obtain ⟨-, χ, -, hχ⟩ := hS (trivialCocharacter k _) (by rw [cocharConj_one]; exact cocharFactorsThrough_trivialCocharacter I)
  rw [hχ, cocharLatticeOf_eq_zero_of_cocharEval I _ _ fun t => by rw [cocharConj_one, cocharEval_trivialCocharacter]] at h
  exact lt_irrefl _ h

section Kempf

variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
variable {b : LinearMap.BilinForm ℤ (CocharLattice k I)} (hbs : ∀ y z, b y z = b z y) (hb : ∀ y, y ≠ 0 → 0 < b y y)
variable {N : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) → ℝ} (hN : IsConjInvariantLength k A N)
variable (hNb : ∀ (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hg : CocharFactorsThrough I γ),
  N γ ^ 2 = ((b (cocharLatticeOf I γ hg) (cocharLatticeOf I γ hg) : ℤ) : ℝ))

include hT hbs hb hN hNb in
/-- **Existence of an optimal cocharacter.** -/
theorem exists_isOptimalFor (hm : IsStateFunction I m) (hpos : ∃ μ, 0 < m μ) : ∃ γ, IsOptimalFor N m γ := by
  classical
  have _ : Module.Finite ℤ (CocharLattice k I) := moduleFinite_cocharLattice I hT.isTorus
  have _ : Module.Free ℤ (CocharLattice k I) := free_cocharLattice' I hT.isTorus
  have hNc : ∀ (x : WithConv (A →ₐ[k] k)) δ, N (cocharConj x δ) = N δ := fun x δ => hN.2.2 _ δ
  obtain ⟨Φ₀, hΦ⟩ := hm.states
  choose S hS₀ hS using hΦ
  let ev : CharLattice k I → (CocharLattice k I →+ ℤ) := fun χ => AddMonoidHom.eval χ
  -- for each state, a cocharacter which is at least as good as all cocharacters with that state
  have key : ∀ g, ∀ γ, CocharFactorsThrough I (cocharConj g γ) → 0 < m γ → ∃ γ₀, 0 < m γ₀ ∧
      ∀ γ', CocharFactorsThrough I (cocharConj g γ') → 0 < m γ' → (m γ' : ℝ) / N γ' ≤ m γ₀ / N γ₀ := by
    intro g γ hγ hγm
    obtain ⟨y₀, m₀, hm₀, hy₀, hmax⟩ := exists_max_ratio hbs hb ((S g).image ev) ⟨cocharLatticeOf I _ hγ, fun f hf => by
      obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.1 hf
      exact lt_of_lt_of_le hγm ((hS g γ hγ).1 χ hχ)⟩
    obtain ⟨c, hc, rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus y₀
    have hgc : cocharConj g (cocharConj g⁻¹ c) = c := by rw [cocharConj_cocharConj, mul_inv_cancel, cocharConj_one]
    have hm₁ : m₀ ≤ m (cocharConj g⁻¹ c) := by
      obtain ⟨-, χ, hχ, e⟩ := hS g (cocharConj g⁻¹ c) (by rw [hgc]; exact hc)
      rw [e]
      have := hy₀ _ (Finset.mem_image_of_mem ev hχ)
      simp only [hgc]
      exact this
    have hc0 := lt_of_lt_of_le hm₀ hm₁
    refine ⟨cocharConj g⁻¹ c, hc0, fun γ' hγ' hγ'm => ?_⟩
    have h1 := hmax (cocharLatticeOf I _ hγ') (m γ') hγ'm fun f hf => by
      obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.1 hf
      exact (hS g γ' hγ').1 χ hχ
    have h2 : (m γ' : ℝ) ^ 2 * N c ^ 2 ≤ m₀ ^ 2 * N γ' ^ 2 := by
      rw [← hNc g γ', hNb c hc, hNb _ hγ']
      exact_mod_cast h1
    have hp1 : 0 < N γ' := hN.2.1 γ' (hm.ne_trivial hγ'm)
    have hp2 : 0 < N (cocharConj g⁻¹ c) := hN.2.1 _ (hm.ne_trivial hc0)
    rw [div_le_div_iff₀ hp1 hp2]
    rw [hNc] at hp2 ⊢
    have hm₀' : (0 : ℝ) < m₀ := by exact_mod_cast hm₀
    have h3 : (m γ' : ℝ) * N c ≤ m₀ * N γ' := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow]; exact h2
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ hp1.le)
    exact_mod_cast hm₁
  -- finitely many states
  obtain ⟨μ, hμ⟩ := hpos
  let Q : Finset (CharLattice k I) → Prop := fun X => ∃ g γ, S g = X ∧ CocharFactorsThrough I (cocharConj g γ) ∧ 0 < m γ
  have hkey : ∀ X, Q X → ∃ γ₀, 0 < m γ₀ ∧ ∀ g γ', S g = X → CocharFactorsThrough I (cocharConj g γ') → 0 < m γ' →
      (m γ' : ℝ) / N γ' ≤ m γ₀ / N γ₀ := by
    rintro X ⟨g, γ, rfl, hγ, hγm⟩
    obtain ⟨γ₀, h0, h1⟩ := key g γ hγ hγm
    refine ⟨γ₀, h0, fun g' γ' hg' hγ' hγ'm => ?_⟩
    -- move `γ'` from the state of `g'` to that of `g`
    have hgg : cocharConj g (cocharConj g⁻¹ (cocharConj g' γ')) = cocharConj g' γ' := by
      rw [cocharConj_cocharConj g, mul_inv_cancel, cocharConj_one]
    have h2 : CocharFactorsThrough I (cocharConj g (cocharConj g⁻¹ (cocharConj g' γ'))) := by rw [hgg]; exact hγ'
    have h3 : m (cocharConj g⁻¹ (cocharConj g' γ')) = m γ' := by
      obtain ⟨h4, χ, hχ, e⟩ := hS g _ h2
      obtain ⟨h4', χ', hχ', e'⟩ := hS g' _ hγ'
      simp only [hgg] at h4 e
      refine le_antisymm ?_ ?_
      · rw [e']; exact h4 χ' (hg' ▸ hχ')
      · rw [e]; exact h4' χ (hg'.symm ▸ hχ)
    have h4 := h1 _ h2 (by rw [h3]; exact hγ'm)
    rwa [h3, hNc, hNc] at h4
  have _ : Nonempty (Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) := ⟨trivialCocharacter k _⟩
  choose! γ₀ hγ₀ hγ₀' using hkey
  obtain ⟨g₀, hg₀⟩ := exists_cocharFactorsThrough_cocharConj μ hT
  obtain ⟨X, hX, hmax⟩ := (Φ₀.powerset.filter Q).exists_max_image (fun X => (m (γ₀ X) : ℝ) / N (γ₀ X))
    ⟨S g₀, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hS₀ g₀), g₀, μ, rfl, hg₀, hμ⟩⟩
  have hXQ := (Finset.mem_filter.1 hX).2
  have hX0 := hm.ne_trivial (hγ₀ X hXQ)
  refine ⟨γ₀ X, hX0, fun γ' hγ' => ?_⟩
  by_cases h : 0 < m γ'
  · obtain ⟨g, hg⟩ := exists_cocharFactorsThrough_cocharConj γ' hT
    have hQ : Q (S g) := ⟨g, γ', rfl, hg, h⟩
    exact (hγ₀' _ hQ g γ' rfl hg h).trans (hmax _ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hS₀ g), hQ⟩))
  · have h1 : (m γ' : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 h
    have h2 : (0 : ℝ) < m (γ₀ X) := by exact_mod_cast hγ₀ X hXQ
    exact (div_nonpos_of_nonpos_of_nonneg h1 (hN.2.1 γ' hγ').le).trans (div_pos h2 (hN.2.1 _ hX0)).le

omit [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
include hN in
/-- The optimal cocharacters are stable under conjugation by `P_γ(k)`. -/
theorem isOptimalFor_cocharConj (hm : IsStateFunction I m) {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (h : IsOptimalFor N m γ)
    {p : WithConv (A →ₐ[k] k)} (hp : p ∈ parSubgroup k k γ) : IsOptimalFor N m (cocharConj p γ) := by
  have hNc : N (cocharConj p γ) = N γ := hN.2.2 _ γ
  refine ⟨fun h0 => h.1 (eq_trivialCocharacter_of_cocharConj_eq p h0), fun γ' hγ' => ?_⟩
  rw [hm.eq_cocharConj hp, hNc]
  exact h.2 γ' hγ'

omit [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
include hb hN hNb hT in
/-- **Uniqueness of the optimal ray in a torus.** If `g γ g⁻¹` and `g γ' g⁻¹` lie in `T` then `m(γ') γ = m(γ) γ'` in `Y(T)`. -/
theorem smul_eq_smul_of_isOptimalFor (hm : IsStateFunction I m) (hpos : ∃ μ, 0 < m μ) {γ γ' : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (ho : IsOptimalFor N m γ) (ho' : IsOptimalFor N m γ') (g : WithConv (A →ₐ[k] k)) (hγ : CocharFactorsThrough I (cocharConj g γ))
    (hγ' : CocharFactorsThrough I (cocharConj g γ')) :
    0 < m γ ∧ 0 < m γ' ∧ m γ' • cocharLatticeOf I _ hγ = m γ • cocharLatticeOf I _ hγ' := by
  have hNc : ∀ (x : WithConv (A →ₐ[k] k)) δ, N (cocharConj x δ) = N δ := fun x δ => hN.2.2 _ δ
  obtain ⟨μ, hμ⟩ := hpos
  have hp : ∀ {δ}, IsOptimalFor N m δ → (0 : ℝ) < m δ ∧ 0 < N δ := fun {δ} h => by
    have h1 := h.2 μ (hm.ne_trivial hμ)
    have h2 : (0 : ℝ) < m μ / N μ := div_pos (by exact_mod_cast hμ) (hN.2.1 μ (hm.ne_trivial hμ))
    have h3 := hN.2.1 δ h.1
    exact ⟨(div_pos_iff_of_pos_right h3).1 (h2.trans_le h1), h3⟩
  obtain ⟨ha, hNγ⟩ := hp ho
  obtain ⟨ha', hNγ'⟩ := hp ho'
  have haz : 0 < m γ := by exact_mod_cast ha
  have haz' : 0 < m γ' := by exact_mod_cast ha'
  refine ⟨haz, haz', ?_⟩
  have hκ : (m γ : ℝ) * N γ' = m γ' * N γ := by
    have := le_antisymm (ho'.2 γ ho.1) (ho.2 γ' ho'.1)
    rwa [div_eq_div_iff hNγ.ne' hNγ'.ne'] at this
  set y := cocharLatticeOf I _ hγ with hy
  set y' := cocharLatticeOf I _ hγ' with hy'
  obtain ⟨c, hc, hcy⟩ := exists_cocharLatticeOf_eq I hT.isTorus (m γ' • y + m γ • y')
  have hgc : cocharConj g (cocharConj g⁻¹ c) = c := by rw [cocharConj_cocharConj, mul_inv_cancel, cocharConj_one]
  obtain ⟨Φ₀, hΦ⟩ := hm.states
  obtain ⟨S, -, hS⟩ := hΦ g
  have h1 : 2 * (m γ * m γ') ≤ m (cocharConj g⁻¹ c) := by
    obtain ⟨-, χ, hχ, e⟩ := hS (cocharConj g⁻¹ c) (by rw [hgc]; exact hc)
    simp only [hgc] at e
    rw [e, hcy, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, smul_eq_mul, smul_eq_mul]
    have h2 := (hS γ hγ).1 χ hχ
    have h3 := (hS γ' hγ').1 χ hχ
    nlinarith
  have hc0 : 0 < m (cocharConj g⁻¹ c) := lt_of_lt_of_le (by positivity) h1
  have h2 := ho.2 _ (hm.ne_trivial hc0)
  have hNρ := hN.2.1 _ (hm.ne_trivial hc0)
  rw [div_le_div_iff₀ hNρ hNγ] at h2
  rw [hNc] at h2 hNρ
  have h1' : 2 * ((m γ : ℝ) * m γ') ≤ m (cocharConj g⁻¹ c) := by exact_mod_cast h1
  have h3 : 2 * (m γ' * N γ) ≤ N c := by
    refine le_of_mul_le_mul_left (?_ : (m γ : ℝ) * _ ≤ m γ * _) ha
    calc (m γ : ℝ) * (2 * (m γ' * N γ)) = 2 * (m γ * m γ') * N γ := by ring
      _ ≤ m (cocharConj g⁻¹ c) * N γ := mul_le_mul_of_nonneg_right h1' hNγ.le
      _ ≤ _ := h2
  have h4 : 4 * ((m γ' : ℝ) ^ 2 * N γ ^ 2) ≤ N c ^ 2 := by
    have : 0 < (m γ' : ℝ) * N γ := by positivity
    nlinarith
  have e1 := hNb _ hγ
  have e2 := hNb _ hγ'
  have e3 := hNb c hc
  rw [hNc, ← hy] at e1
  rw [hNc, ← hy'] at e2
  rw [hcy] at e3
  have e4 : (m γ : ℝ) ^ 2 * N γ' ^ 2 = m γ' ^ 2 * N γ ^ 2 := by rw [← mul_pow, hκ, mul_pow]
  have h5 : ((b (m γ' • y - m γ • y') (m γ' • y - m γ • y') : ℤ) : ℝ) ≤ 0 := by
    have : b (m γ' • y - m γ • y') (m γ' • y - m γ • y') =
        2 * (m γ' ^ 2 * b y y) + 2 * (m γ ^ 2 * b y' y') - b (m γ' • y + m γ • y') (m γ' • y + m γ • y') := by
      simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul]; ring
    rw [this]; push_cast
    rw [← e1, ← e2, ← e3]; linarith
  have h6 : m γ' • y - m γ • y' = 0 := by
    by_contra h0
    exact absurd (by exact_mod_cast h5) (not_le.mpr (hb _ h0))
  exact sub_eq_zero.mp h6

include hred hT hb hN hNb in
/-- **All optimal cocharacters have the same parabolic subgroup**, and two of the same length are conjugate under it. -/
theorem parSubgroup_eq_of_isOptimalFor (hm : IsStateFunction I m) (hpos : ∃ μ, 0 < m μ) {γ γ' : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (ho : IsOptimalFor N m γ) (ho' : IsOptimalFor N m γ') :
    parSubgroup k k γ = parSubgroup k k γ' ∧ (N γ = N γ' → ∃ p ∈ parSubgroup k k γ, cocharConj p γ = γ') := by
  obtain ⟨g, p, hp, q, hq, h1, h2⟩ := exists_common_maxTorus I hred hT γ γ'
  obtain ⟨ha, ha', e⟩ := hm.smul_eq_smul_of_isOptimalFor hT hb hN hNb hpos (hm.isOptimalFor_cocharConj hN ho hp)
    (hm.isOptimalFor_cocharConj hN ho' hq) g h1 h2
  have hpar : parSubgroup k k (cocharConj g (cocharConj p γ)) = parSubgroup k k (cocharConj g (cocharConj q γ')) := by
    have h3 := (dynamicParabolicIdeal_eq_dynamicParabolicIdeal_iff I hT.isTorus _ _ h1 h2).2 fun α _ => by
      have h4 := DFunLike.congr_fun e α
      rw [AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, smul_eq_mul, smul_eq_mul] at h4
      rw [← mul_nonneg_iff_of_pos_left ha', h4, mul_nonneg_iff_of_pos_left ha]
    ext x
    rw [← killsIdeal_parabolic_iff, ← killsIdeal_parabolic_iff, h3]
  have hP : parSubgroup k k γ = parSubgroup k k γ' := by
    rw [← parSubgroup_cocharConj_of_mem hp, ← parSubgroup_cocharConj_of_mem hq]
    ext x
    have h3 := SetLike.ext_iff.1 hpar (g * x * g⁻¹)
    rw [mem_parSubgroup_conj_iff, mem_parSubgroup_conj_iff g] at h3
    rwa [show g⁻¹ * (g * x * g⁻¹) * g = x by group] at h3
  refine ⟨hP, fun hNN => ⟨q⁻¹ * p, mul_mem (inv_mem (hP ▸ hq)) hp, ?_⟩⟩
  -- equal lengths give equal classes
  have hmm : m (cocharConj p γ) = m (cocharConj q γ') := by
    rw [hm.eq_cocharConj hp, hm.eq_cocharConj hq]
    have h3 := le_antisymm (ho'.2 γ ho.1) (ho.2 γ' ho'.1)
    rw [hNN, div_left_inj₀ (hN.2.1 γ' ho'.1).ne'] at h3
    exact_mod_cast h3
  rw [hmm] at e
  have _ : Module.Free ℤ (CocharLattice k I) := free_cocharLattice' I hT.isTorus
  have h3 := cocharLatticeOf_injective I hT.isTorus h1 h2 (smul_right_injective _ ha'.ne' e)
  have h4 := congrArg (cocharConj (q⁻¹ * g⁻¹)) h3
  rw [cocharConj_cocharConj, cocharConj_cocharConj, cocharConj_cocharConj, cocharConj_cocharConj,
    show q⁻¹ * g⁻¹ * g * p = q⁻¹ * p by group, show q⁻¹ * g⁻¹ * g * q = 1 by group, cocharConj_one] at h4
  exact h4

end Kempf

end IsStateFunction

end GroupScheme
end AlgebraicGeometry
