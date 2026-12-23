/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Transporter.Main

/-!
# Leading terms of the fixed points of `R_u(P_λ)`

Let `k` be algebraically closed, `G = Spec A` an affine algebraic group over `k`, `λ` a cocharacter
of `G`, `Q = U_G(λ)` the unipotent radical of the dynamic parabolic `P_λ`, and `J ≤ L_λ(k)`. The
coordinate ring `k[Q] = A ⧸ I_Q` is graded by the `λ`-weight, `k[Q] = ⨁_{n ≥ 0} Bₙ` with `B₀ = k`.

If `dim Q^J = dim (Lie Q)^J`, then the smooth connected unipotent group
`Γ = U_{C_G(J)_red}(λ)` has `Lie Γ = (Lie Q)^J`, and it has
weighted-homogeneous polynomial coordinates. Prescribing
those of weight `n` and setting the others to `0` shows that every weight-`n` vector of `(Lie Q)^J`
is the leading term of a `k`-point of `Q` centralising `J`.

## Main statements

* `exists_leadingTerm`: for `n > 0` and `D ∈ (Lie Q)^J` there is `φ ∈ Q(k)`
  centralising `J` with `φ = 0` on `Bₘ` for `0 < m < n` and `φ = D` on `Bₙ`.
* `exists_pointDerivation_of_weight`: a functional on `Bₙ` that kills decomposable elements and is
  invariant under `J` is a weight-`n` vector of `(Lie Q)^J`.
* `exists_leadingTerm_of_functional`: the combination of the two.
* `mul_apply_of_lt`, `mul_apply_of_eq`: if `φ ∈ Q(k)` vanishes on `Bₘ` for `0 < m < n`, then
  `z φ = z` on `Bₘ` for `m < n`, and `z φ = z + φ` on `Bₙ`.
-/

open CategoryTheory AlgebraicGeometry WithConv MvPolynomial

universe u

namespace AlgebraicGeometry.GroupScheme

namespace LeadingTerm

section Product

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {c : Cocharacter k (Spec[k] A)}

local notation "I_Q" => dynamicUnipotentIdeal k A c

/-- A point of `U_G(λ)`, as an algebra map on `k[U_G(λ)] = A ⧸ I_Q`. -/
private noncomputable def bar {z : WithConv (A →ₐ[k] k)} (hz : z ∈ uniSubgroup k k c) :
    (A ⧸ I_Q) →ₐ[k] k :=
  Ideal.Quotient.liftₐ I_Q z.ofConv ((killsIdeal_unipotent_iff (R := k) (A := A) (c := c) k z).2 hz)

private lemma bar_mk {z : WithConv (A →ₐ[k] k)} (hz : z ∈ uniSubgroup k k c) (a : A) :
    bar hz (Ideal.Quotient.mk I_Q a) = z.ofConv a := rfl

/-- `B₀ = k`: on degree `0` every algebra map to `k` is the counit. -/
private lemma algHom_uniGrade_zero (f : (A ⧸ I_Q) →ₐ[k] k) (b : A ⧸ I_Q) :
    f (uniGrade c 0 b) = Coalgebra.counit (R := k) b := by
  rw [uniGrade_zero, AlgHom.commutes]; rfl

/-- The product of two points of `U_G(λ)` on `Bₙ`, split along `Δ(Bₙ) ⊆ ∑ Bᵢ ⊗ Bₙ₋ᵢ`. -/
private lemma mul_apply_eq_sum {z φ : WithConv (A →ₐ[k] k)} (hz : z ∈ uniSubgroup k k c)
    (hφ : φ ∈ uniSubgroup k k c) {n : ℕ} {a : A}
    (ha : Ideal.Quotient.mk I_Q a ∈ uniGradeSubmodule c n) {ι : Type*}
    (𝓡 : Coalgebra.Repr k (Ideal.Quotient.mk I_Q a) ι) :
    (z * φ).ofConv a = ∑ i ∈ Finset.range (n + 1), ∑ t ∈ 𝓡.index,
      bar hz (uniGrade c i (𝓡.left t)) * bar hφ (uniGrade c ((n : ℤ) - i) (𝓡.right t)) := by
  set π := Bialgebra.Quotient.mkBialgHom (R := k) I_Q
  have h1 : z * φ = pointsPullHom π k (toConv (bar hz) * toConv (bar hφ)) := by
    rw [map_mul]; rfl
  have h2 : (z * φ).ofConv a = Algebra.TensorProduct.lmul' k
      (Algebra.TensorProduct.map (bar hz) (bar hφ)
        (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_Q a))) := by
    rw [h1]; rfl
  rw [h2, comul_eq_sum_of_mem_uniGradeSubmodule c ha, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← 𝓡.eq]
  simp only [map_sum, TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul]

/-- The term `i = n` of the product formula is `z`. -/
private lemma sum_left {z φ : WithConv (A →ₐ[k] k)} (hz : z ∈ uniSubgroup k k c)
    (hφ : φ ∈ uniSubgroup k k c) {n : ℕ} {b : A ⧸ I_Q}
    (hb : b ∈ uniGradeSubmodule c n) {ι : Type*} (𝓡 : Coalgebra.Repr k b ι) :
    ∑ t ∈ 𝓡.index, bar hz (uniGrade c n (𝓡.left t)) *
      bar hφ (uniGrade c ((n : ℤ) - n) (𝓡.right t)) = bar hz b := by
  have hr : ∑ i ∈ 𝓡.index, Coalgebra.counit (R := k) (𝓡.right i) • 𝓡.left i = b := by
    have := congrArg (TensorProduct.rid k _) (Coalgebra.sum_tmul_counit_eq 𝓡)
    rw [map_sum] at this
    simpa only [TensorProduct.rid_tmul, one_smul] using this
  conv_rhs => rw [← (mem_uniGradeSubmodule_iff c).1 hb, ← hr]
  simp only [map_sum, map_smul, smul_eq_mul, sub_self, algHom_uniGrade_zero, mul_comm]

/-- The term `i = 0` of the product formula is `φ`. -/
private lemma sum_right {z φ : WithConv (A →ₐ[k] k)} (hz : z ∈ uniSubgroup k k c)
    (hφ : φ ∈ uniSubgroup k k c) {n : ℕ} {b : A ⧸ I_Q}
    (hb : b ∈ uniGradeSubmodule c n) {ι : Type*} (𝓡 : Coalgebra.Repr k b ι) :
    ∑ t ∈ 𝓡.index, bar hz (uniGrade c ((0 : ℕ) : ℤ) (𝓡.left t)) *
      bar hφ (uniGrade c ((n : ℤ) - (0 : ℕ)) (𝓡.right t)) = bar hφ b := by
  have hl : ∑ i ∈ 𝓡.index, Coalgebra.counit (R := k) (𝓡.left i) • 𝓡.right i = b :=
    Coalgebra.sum_counit_smul 𝓡
  conv_rhs => rw [← (mem_uniGradeSubmodule_iff c).1 hb, ← hl]
  simp only [map_sum, map_smul, smul_eq_mul, Nat.cast_zero, sub_zero, algHom_uniGrade_zero]

/-- If `φ ∈ U_G(λ)(k)` vanishes in degrees `0 < m < n`, then `z φ = z` in degrees `m < n`. -/
theorem mul_apply_of_lt {z φ : WithConv (A →ₐ[k] k)} (hz : z ∈ uniSubgroup k k c)
    (hφ : φ ∈ uniSubgroup k k c) {n : ℕ}
    (h0 : ∀ m : ℕ, 0 < m → m < n → ∀ a : A,
      Ideal.Quotient.mk I_Q a ∈ uniGradeSubmodule c m → φ.ofConv a = 0)
    {m : ℕ} (hm : m < n) {a : A} (ha : Ideal.Quotient.mk I_Q a ∈ uniGradeSubmodule c m) :
    (z * φ).ofConv a = z.ofConv a := by
  let 𝓡 := Coalgebra.Repr.arbitrary k (Ideal.Quotient.mk I_Q a)
  rw [mul_apply_eq_sum hz hφ ha 𝓡, Finset.sum_range_succ, sum_left hz hφ ha 𝓡, bar_mk,
    Finset.sum_eq_zero, zero_add]
  intro i hi
  have hi := Finset.mem_range.1 hi
  refine Finset.sum_eq_zero fun t _ => ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (uniGrade c ((m : ℤ) - i) (𝓡.right t))
  rw [← hy, bar_mk, h0 (m - i) (by omega) (by omega) y, mul_zero]
  rw [hy, show (m : ℤ) - i = ((m - i : ℕ) : ℤ) by omega]
  exact LinearMap.mem_range_self _ _

/-- If `φ ∈ U_G(λ)(k)` vanishes in degrees `0 < m < n`, then `z φ = z + φ` in degree `n > 0`. -/
theorem mul_apply_of_eq {z φ : WithConv (A →ₐ[k] k)} (hz : z ∈ uniSubgroup k k c)
    (hφ : φ ∈ uniSubgroup k k c) {n : ℕ} (hn : 0 < n)
    (h0 : ∀ m : ℕ, 0 < m → m < n → ∀ a : A,
      Ideal.Quotient.mk I_Q a ∈ uniGradeSubmodule c m → φ.ofConv a = 0)
    {a : A} (ha : Ideal.Quotient.mk I_Q a ∈ uniGradeSubmodule c n) :
    (z * φ).ofConv a = z.ofConv a + φ.ofConv a := by
  let 𝓡 := Coalgebra.Repr.arbitrary k (Ideal.Quotient.mk I_Q a)
  rw [mul_apply_eq_sum hz hφ ha 𝓡, Finset.sum_range_succ, sum_left hz hφ ha 𝓡, bar_mk,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hn), sum_right hz hφ ha 𝓡, bar_mk, add_comm]
  intro i hi hi0
  have hi := Finset.mem_range.1 hi
  refine Finset.sum_eq_zero fun t _ => ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (uniGrade c ((n : ℤ) - i) (𝓡.right t))
  rw [← hy, bar_mk, h0 (n - i) (by omega) (by omega) y, mul_zero]
  rw [hy, show (n : ℤ) - i = ((n - i : ℕ) : ℤ) by omega]
  exact LinearMap.mem_range_self _ _

end Product

section Functional

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {c : Cocharacter k (Spec[k] A)}

local notation "I_Q" => dynamicUnipotentIdeal k A c

/-- **Weight vectors of `(Lie Q)^J` as functionals.** Let `n > 0`, `J ≤ L_λ(k)`, and let `d` be a
linear functional on `k[Q]` which, on `Bₙ`, kills the products of homogeneous elements of positive
degrees and is invariant under conjugation by `J`. Then `d ∘ (projection to Bₙ)` is a vector
`D ∈ (Lie Q)^J` of weight `n`. -/
theorem exists_pointDerivation_of_weight {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : J ≤ leviSubgroup k k c) {n : ℕ} (hn : 0 < n) (d : (A ⧸ I_Q) →ₗ[k] k)
    (hmul : ∀ i j : ℕ, 0 < i → 0 < j → i + j = n → ∀ x ∈ uniGradeSubmodule c i,
      ∀ y ∈ uniGradeSubmodule c j, d (x * y) = 0)
    (hinv : ∀ g ∈ J, ∀ a : A, Ideal.Quotient.mk I_Q a ∈ uniGradeSubmodule c n →
      d (Ideal.Quotient.mk I_Q (conjAlgEquiv g a)) = d (Ideal.Quotient.mk I_Q a)) :
    ∃ D ∈ (lieFixed J ⊓ pointDerivationKill (k := k) I_Q : Submodule k (PointDerivation k A)),
      (∀ m : ℕ, m ≠ n → ∀ a : A, Ideal.Quotient.mk I_Q a ∈ uniGradeSubmodule c m → D a = 0) ∧
      ∀ a : A, Ideal.Quotient.mk I_Q a ∈ uniGradeSubmodule c n →
        D a = d (Ideal.Quotient.mk I_Q a) := by
  classical
  have hleib : ∀ x y : A ⧸ I_Q, d (uniGrade c n (x * y)) =
      Coalgebra.counit (R := k) x * d (uniGrade c n y) +
        d (uniGrade c n x) * Coalgebra.counit (R := k) y := by
    intro x y
    obtain ⟨s₀, hs₀, -⟩ := exists_sum_uniGrade c x
    set s : Finset ℤ := s₀.image (Nat.cast : ℕ → ℤ) ∪ {0, (n : ℤ)}
    have hs : ∀ p ∉ s, uniGrade c p x = 0 := by
      intro p hp
      by_cases hp0 : 0 ≤ p
      · lift p to ℕ using hp0
        exact hs₀ p fun h => hp (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))
      · exact uniGrade_eq_zero_of_not_nonneg c hp0 x
    have h0n : (0 : ℤ) ≠ n := by exact_mod_cast hn.ne
    have hsub : ({0, (n : ℤ)} : Finset ℤ) ⊆ s := Finset.subset_union_right
    rw [uniGrade_mul c n x y s hs, map_sum, ← Finset.sum_subset hsub, Finset.sum_pair h0n,
      sub_zero, sub_self, uniGrade_zero, uniGrade_zero, ← Algebra.smul_def, map_smul, smul_eq_mul,
      mul_comm (uniGrade c n x), ← Algebra.smul_def, map_smul, smul_eq_mul,
      mul_comm (d (uniGrade c n x))]
    intro p _ hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    by_cases hp0 : 0 ≤ p
    · by_cases hpn : 0 ≤ (n : ℤ) - p
      · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hp0
        have hin : (n : ℤ) - i = ((n - i : ℕ) : ℤ) := by omega
        rw [hin]
        exact hmul i (n - i) (by omega) (by omega) (by omega) _ (LinearMap.mem_range_self _ _) _
          (LinearMap.mem_range_self _ _)
      · rw [uniGrade_eq_zero_of_not_nonneg c hpn, mul_zero, map_zero]
    · rw [uniGrade_eq_zero_of_not_nonneg c hp0, zero_mul, map_zero]
  let D : PointDerivation k A :=
    { toLinearMap := d ∘ₗ uniGrade c n ∘ₗ (Ideal.Quotient.mkₐ k I_Q).toLinearMap
      leibniz := fun a b => by
        change d (uniGrade c n (Ideal.Quotient.mk I_Q (a * b))) = _
        rw [map_mul, hleib, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
        rfl }
  have hD : ∀ a, D a = d (uniGrade c n (Ideal.Quotient.mk I_Q a)) := fun _ => rfl
  refine ⟨D, ⟨fun g hg => ?_, fun a ha => ?_⟩, fun m hm a ha => ?_, fun a ha => ?_⟩
  · ext a
    rw [Ad_apply, hD, hD, uniGrade_mk, uniGrade_mk, dynCoeff_conjAlgEquiv (hJ hg)]
    refine hinv g hg _ ?_
    rw [← uniGrade_mk]
    exact LinearMap.mem_range_self _ _
  · rw [hD, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero, map_zero]
  · rw [hD, uniGrade_of_mem c ha, ite_eq_right (by exact_mod_cast hm.symm), map_zero]
  · rw [hD, (mem_uniGradeSubmodule_iff c).1 ha]

end Functional

section Main

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [IsAlgClosed k]
  [Algebra.FiniteType k A] {c : Cocharacter k (Spec[k] A)}

local notation "I_Q" => dynamicUnipotentIdeal k A c

/-- **Leading terms.** Let `J ≤ L_λ(k)` with `dim (Q ∩ C_G(J)) = dim (Lie Q)^J`, and let
`D ∈ (Lie Q)^J` and `n > 0`. Then there is `φ ∈ Q(k)` centralising `J` which vanishes on the
elements of `k[Q]` of degree `m` for `0 < m < n`, and agrees with `D` on those of degree `n`. (Only
the weight-`n` component of `D` matters, so `D` need not be homogeneous.) -/
theorem exists_leadingTerm {J : Subgroup (WithConv (A →ₐ[k] k))} (hJ : J ≤ leviSubgroup k k c)
    (hdim : algDim (A ⧸ (I_Q ⊔ centraliserPtsIdeal J)) =
      Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k) I_Q :
        Submodule k (PointDerivation k A)))
    {n : ℕ} (hn : 0 < n) {D : PointDerivation k A}
    (hD : D ∈ (lieFixed J ⊓ pointDerivationKill (k := k) I_Q :
      Submodule k (PointDerivation k A))) :
    ∃ φ ∈ uniSubgroup k k c, (∀ j ∈ J, φ * j = j * φ) ∧
      (∀ m : ℕ, 0 < m → m < n → ∀ a : A,
        Ideal.Quotient.mk I_Q a ∈ uniGradeSubmodule c m → φ.ofConv a = 0) ∧
      ∀ a : A, Ideal.Quotient.mk I_Q a ∈ uniGradeSubmodule c n → φ.ofConv a = D a := by
  classical
  set I_C := (centraliserPtsIdeal J).radical
  have hD' := lieFixed_inf_le_of_algDim_eq hJ hdim hD
  have _ : _root_.IsReduced (A ⧸ I_C) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  obtain ⟨χ⟩ := nonempty_unipotentChart c I_C (cocharFactorsThrough_radical_centraliserPtsIdeal hJ)
  have hlift : ∀ s : Fin χ.d, ∃ z : A, χ.P (Ideal.Quotient.mk I_Q z) = X s := fun s => by
    obtain ⟨b, hb⟩ := χ.surj (X s)
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨z, hb⟩
  choose z hz using hlift
  -- the point with coordinates `D(zₛ)` in weight `n` and `0` elsewhere
  set x : Fin χ.d → k := fun s => if χ.w s = n then D (z s) else 0 with hx
  set φ : WithConv (A →ₐ[k] k) :=
    toConv ((aeval x).comp (χ.P.comp (Ideal.Quotient.mkₐ k I_Q)))
  have hφ : ∀ a, φ.ofConv a = eval x (χ.P (Ideal.Quotient.mk I_Q a)) := fun a => by
    rw [← coe_aeval_eq_eval]; rfl
  have hkill : KillsIdeal k A (I_C ⊔ I_Q) φ := fun a ha => by
    rw [hφ, (χ.ker_iff a).2 ha, map_zero]
  have hcent : φ ∈ Subgroup.centralizer (J : Set (WithConv (A →ₐ[k] k))) :=
    (forall_ofConv_centraliserPtsIdeal_iff J φ).1 fun a ha =>
      hkill a (Ideal.mem_sup_left (Ideal.le_radical ha))
  -- in degree `0 < m ≤ n` only the linear part contributes
  have hlin : ∀ m : ℕ, 0 < m → m ≤ n → ∀ a : A,
      Ideal.Quotient.mk I_Q a ∈ uniGradeSubmodule c m → φ.ofConv a =
        ∑ s, (χ.P (Ideal.Quotient.mk I_Q a)).coeff (Finsupp.single s 1) * x s := by
    intro m hm hmn a ha
    have h := eval_sub_eval_of_isWeightedHomogeneous χ.pos (χ.graded m _ ha) 0 x
      fun s hs => by rw [hx]; exact ite_eq_right (by omega)
    have h0 : eval (0 : Fin χ.d → k) (χ.P (Ideal.Quotient.mk I_Q a)) = 0 := by
      rw [eval_zero, χ.counit, counit_of_mem_uniGradeSubmodule c hm.ne' ha]
    rw [h0, sub_zero] at h
    rw [hφ, h]
    simp only [Pi.zero_apply, sub_zero]
  -- a linear coefficient in degree `m` belongs to a variable of weight `m`
  have hw : ∀ (m : ℕ) (a : A), Ideal.Quotient.mk I_Q a ∈ uniGradeSubmodule c m → ∀ s,
      χ.w s ≠ m → (χ.P (Ideal.Quotient.mk I_Q a)).coeff (Finsupp.single s 1) = 0 := by
    intro m a ha s hs
    by_contra hne
    have := χ.graded m _ ha hne
    rw [Finsupp.weight_single, one_smul] at this
    exact hs this
  refine ⟨φ, (killsIdeal_unipotent_iff (R := k) (A := A) (c := c) k φ).1 fun a ha =>
    hkill a (Ideal.mem_sup_right ha), fun j hj => (Subgroup.mem_centralizer_iff.1 hcent j hj).symm,
    fun m hm hmn a ha => ?_, fun a ha => ?_⟩
  · rw [hlin m hm hmn.le a ha]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : χ.w s = m
    · rw [hx]; simp only; rw [ite_eq_right (by omega), mul_zero]
    · rw [hw m a ha s hs, zero_mul]
  · rw [hlin n hn le_rfl a ha, χ.pointDerivation_eq_sum hz hD' a]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : χ.w s = n
    · rw [hx]; simp only; rw [ite_eq_left hs, mul_comm]
    · rw [hw n a ha s hs, zero_mul, mul_zero]

/-- **Leading terms, for functionals.** Let `J ≤ L_λ(k)` with
`dim (Q ∩ C_G(J)) = dim (Lie Q)^J`, let `n > 0`, and let `d` be a linear functional on `k[Q]` which,
in degree `n`, kills products of homogeneous elements of positive degrees and is invariant under
conjugation by `J`. Then some `φ ∈ Q(k)` centralising `J` vanishes in degrees `0 < m < n` and agrees
with `d` in degree `n`. -/
theorem exists_leadingTerm_of_functional {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : J ≤ leviSubgroup k k c)
    (hdim : algDim (A ⧸ (I_Q ⊔ centraliserPtsIdeal J)) =
      Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k) I_Q :
        Submodule k (PointDerivation k A)))
    {n : ℕ} (hn : 0 < n) (d : (A ⧸ I_Q) →ₗ[k] k)
    (hmul : ∀ i j : ℕ, 0 < i → 0 < j → i + j = n → ∀ x ∈ uniGradeSubmodule c i,
      ∀ y ∈ uniGradeSubmodule c j, d (x * y) = 0)
    (hinv : ∀ g ∈ J, ∀ a : A, Ideal.Quotient.mk I_Q a ∈ uniGradeSubmodule c n →
      d (Ideal.Quotient.mk I_Q (conjAlgEquiv g a)) = d (Ideal.Quotient.mk I_Q a)) :
    ∃ φ ∈ uniSubgroup k k c, (∀ j ∈ J, φ * j = j * φ) ∧
      (∀ m : ℕ, 0 < m → m < n → ∀ a : A,
        Ideal.Quotient.mk I_Q a ∈ uniGradeSubmodule c m → φ.ofConv a = 0) ∧
      ∀ a : A, Ideal.Quotient.mk I_Q a ∈ uniGradeSubmodule c n →
        φ.ofConv a = d (Ideal.Quotient.mk I_Q a) := by
  obtain ⟨D, hD, -, hDd⟩ := exists_pointDerivation_of_weight hJ hn d hmul hinv
  obtain ⟨φ, hφ, hφJ, hφ0, hφn⟩ := exists_leadingTerm hJ hdim hn hD
  exact ⟨φ, hφ, hφJ, hφ0, fun a ha => (hφn a ha).trans (hDd a ha)⟩

end Main

end LeadingTerm

end AlgebraicGeometry.GroupScheme
