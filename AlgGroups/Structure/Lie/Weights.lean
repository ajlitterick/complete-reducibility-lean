import AlgGroups.Foundations.Lie.Adjoint
import AlgGroups.Structure.Dynamic.DynamicCell
import AlgGroups.Structure.Reflections

/-!
# The adjoint action of a dynamic Levi subgroup and the weight decomposition of `Lie G`

Let `G = Spec A` be an affine group scheme over a field `k`, `λ` a cocharacter of `G`, and
`L_λ`, `Q_λ = U_G(λ)` the dynamic Levi and dynamic unipotent subgroups. The `λ`-weight
projections `pdWeightProj λ n` on `Lie G = PointDerivation k A` are `D ↦ D ∘ dynCoeff λ n`.

## Main results

* `dynCoeff_conjAlgEquiv`: for `g ∈ L_λ(k)`, conjugation `conj_g : A ≃ₐ[k] A` commutes with each
  `dynCoeff λ n` (since `g` commutes with `λ(t)`).
* `pdWeightProj_Ad`: hence `Ad g` commutes with every weight projection, and preserves each weight
  space `dynWeightSpace λ n` (`Ad_mem_dynWeightSpace`).
* `pointDerivationKill_dynamicLevi_eq`: `Lie L_λ` is the weight-`0` space;
  `pointDerivationKill_dynamicUnipotent_eq`: `Lie Q_λ = ⨆_{n > 0}` weight spaces;
  `pointDerivationKill_dynamicUnipotent_neg_eq`: `Lie Q_{-λ} = ⨆_{n < 0}` weight spaces.
* `Ad_mem_pointDerivationKill_dynamicLevi`, `..._dynamicUnipotent`, `..._dynamicUnipotent_neg`:
  the three summands are `Ad(L_λ(k))`-stable.
* `exists_lie_decomp`, `lie_decomp_eq_zero`: `Lie G = Lie Q_{-λ} ⊕ Lie L_λ ⊕ Lie Q_λ` (internal
  direct sum of `k`-subspaces).
* `exists_lie_decomp_lieFixed`: for a subgroup `J ≤ L_λ(k)`, the decomposition restricts to the
  `J`-fixed vectors `lieFixed J`.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv

namespace AlgebraicGeometry

namespace GroupScheme

section LieWeights

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- Naturality of `orbitHom` under post-composition with an algebra map `ψ : T₁ → T₂`. -/
lemma orbitHom_convPost {T₁ T₂ : Type u} [CommRing T₁] [CommRing T₂] [Algebra k T₁]
    [Algebra k T₂] (ψ : T₁ →ₐ[k] T₂) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (g : WithConv (A →ₐ[k] T₁)) :
    orbitHom k T₂ c (convPost k A ψ g) =
      convPost k A (laurentMap k ψ) (orbitHom k T₁ c g) := by
  rcases g with ⟨g⟩
  rw [convPost_apply, orbitHom_eq_convPost k T₂ c, orbitHom_eq_convPost k T₁ c, convPost_comp,
    ← laurentMap_comp]

/-- A `k`-point of the dynamic Levi subgroup, viewed as a `T`-point, is fixed by the `λ`-orbit
map: its orbit is the constant `T[t, t⁻¹]`-point. -/
lemma orbitHom_convPost_ofId_of_mem_leviSubgroup (T : Type u) [CommRing T] [Algebra k T]
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {g : WithConv (A →ₐ[k] k)}
    (hg : g ∈ leviSubgroup k k c) :
    orbitHom k T c (convPost k A (Algebra.ofId k T) g) =
      convPost k A (Algebra.ofId k (GmHopf T)) g := by
  have hg' : orbitHom k k c g = convPost k A (laurentConst k k) g := hg
  rw [orbitHom_convPost, hg', convPost_comp]
  have hψ : (laurentMap k (Algebra.ofId k T)).comp (laurentConst k k) =
      Algebra.ofId k (GmHopf T) :=
    AlgHom.ext fun r => (((laurentMap k (Algebra.ofId k T)).comp (laurentConst k k)).commutes r).trans
      ((Algebra.ofId k (GmHopf T)).commutes r).symm
  rw [hψ]

/-- For `g ∈ L_λ(k)`, the universal `λ`-orbit commutes with conjugation by `g`. -/
lemma univOrbit_conjAlgEquiv {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ leviSubgroup k k c) (a : A) :
    univOrbit k c (conjAlgEquiv g a) =
      laurentMap k (conjAlgEquiv g).toAlgHom (univOrbit k c a) := by
  set u : WithConv (A →ₐ[k] A) := toConv (AlgHom.id k A)
  have h1 := comp_conjAlgEquiv_of_algebra (orbitHom k A c u) g
  have h2 : toConv (conjAlgEquiv g).toAlgHom =
      convPost k A (Algebra.ofId k A) g * u * (convPost k A (Algebra.ofId k A) g)⁻¹ := by
    have := comp_conjAlgEquiv_of_algebra u g
    apply ofConv_injective
    rw [← this]
    rfl
  have h3 : convPost k A (laurentMap k (conjAlgEquiv g).toAlgHom) (orbitHom k A c u) =
      orbitHom k A c (toConv (conjAlgEquiv g).toAlgHom) := by
    rw [orbitHom_eq_convPost k A c (toConv (conjAlgEquiv g).toAlgHom)]
  have h4 : orbitHom k A c (toConv (conjAlgEquiv g).toAlgHom) =
      convPost k A (Algebra.ofId k (GmHopf A)) g * orbitHom k A c u *
        (convPost k A (Algebra.ofId k (GmHopf A)) g)⁻¹ := by
    rw [h2, map_mul, map_mul, map_inv, orbitHom_convPost_ofId_of_mem_leviSubgroup A hg]
  change (orbitHom k A c u).ofConv (conjAlgEquiv g a) = _
  have e1 := AlgHom.congr_fun h1 a
  rw [AlgHom.comp_apply] at e1
  change (orbitHom k A c u).ofConv ((conjAlgEquiv g).toAlgHom a) = _
  rw [e1, ← h4, ← h3, convPost_ofConv_apply]
  rfl

/-- For `g ∈ L_λ(k)`, `dynCoeff λ n ∘ conj_g = conj_g ∘ dynCoeff λ n`. -/
lemma dynCoeff_conjAlgEquiv {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ leviSubgroup k k c) (n : ℤ) (a : A) :
    dynCoeff k c n (conjAlgEquiv g a) = conjAlgEquiv g (dynCoeff k c n a) := by
  rw [dynCoeff, univOrbit_conjAlgEquiv hg, laurentMap_coeff]
  rfl

/-- **(a)** For `g ∈ L_λ(k)`, `Ad g` commutes with every `λ`-weight projection. -/
theorem pdWeightProj_Ad {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ leviSubgroup k k c) (n : ℤ) (D : PointDerivation k A) :
    pdWeightProj c n (Ad g D) = Ad g (pdWeightProj c n D) := by
  ext a
  rw [pdWeightProj_apply, Ad_apply, Ad_apply, pdWeightProj_apply, dynCoeff_conjAlgEquiv hg]

/-- The `λ`-weight-`n` subspace of `Lie G`: the image of `pdWeightProj λ n`. -/
noncomputable def dynWeightSpace (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (n : ℤ) :
    Submodule k (PointDerivation k A) :=
  LinearMap.range (pdWeightProj c n)

lemma mem_dynWeightSpace_iff (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (n : ℤ)
    (D : PointDerivation k A) : D ∈ dynWeightSpace c n ↔ pdWeightProj c n D = D := by
  constructor
  · rintro ⟨E, rfl⟩
    rw [pdWeightProj_comp, ite_eq_left rfl]
  · intro h; exact ⟨D, h⟩

lemma pdWeightProj_of_mem_dynWeightSpace {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    {n : ℤ} {D : PointDerivation k A} (hD : D ∈ dynWeightSpace c n) (m : ℤ) :
    pdWeightProj c m D = if m = n then D else 0 := by
  obtain ⟨E, rfl⟩ := hD
  rw [pdWeightProj_comp]

/-- **(a)** `Ad g` preserves each `λ`-weight space for `g ∈ L_λ(k)`. -/
theorem Ad_mem_dynWeightSpace {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ leviSubgroup k k c) {n : ℤ} {D : PointDerivation k A}
    (hD : D ∈ dynWeightSpace c n) : Ad g D ∈ dynWeightSpace c n := by
  rw [mem_dynWeightSpace_iff] at hD ⊢
  rw [pdWeightProj_Ad hg, hD]

/-! ### Weight-space descriptions of `Lie L_λ`, `Lie Q_λ`, `Lie Q_{-λ}` -/

lemma eq_zero_of_forall_pdWeightProj_eq_zero [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) {D : PointDerivation k A}
    (h : ∀ n : ℤ, pdWeightProj c n D = 0) : D = 0 := by
  obtain ⟨S, hS⟩ := exists_finset_pdWeightProj_eq_zero (k := k) (A := A) c
  rw [← pdWeightProj_sum c hS D]
  exact Finset.sum_eq_zero fun n _ => h n

lemma pdWeightProj_sum_apply (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (T : Finset ℤ) (D : PointDerivation k A) (m : ℤ) :
    pdWeightProj c m (∑ n ∈ T, pdWeightProj c n D) = if m ∈ T then pdWeightProj c m D else 0 := by
  classical
  rw [map_sum]
  simp_rw [pdWeightProj_comp]
  by_cases hm : m ∈ T
  · rw [Finset.sum_eq_single m (fun n _ hnm => ite_eq_right (fun h => absurd h (Ne.symm hnm)))
      (fun h => absurd hm h)]
    simp [hm]
  · simp only [hm, ↓reduceIte]
    exact Finset.sum_eq_zero fun n hn => ite_eq_right (fun (h : m = n) => hm (h ▸ hn))

/-- **(b)** `Lie L_λ` is the `λ`-weight-`0` space. -/
theorem pointDerivationKill_dynamicLevi_eq [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    pointDerivationKill (k := k) (dynamicLeviIdeal k A c) = dynWeightSpace c 0 := by
  ext D
  rw [mem_pointDerivationKill_dynamicLevi_iff, mem_dynWeightSpace_iff]
  constructor
  · intro h
    have : pdWeightProj c 0 D - D = 0 := eq_zero_of_forall_pdWeightProj_eq_zero c fun n => by
      rw [map_sub, pdWeightProj_comp]
      by_cases hn : n = 0
      · subst hn; simp
      · rw [ite_eq_right hn, h n hn, sub_zero]
    exact sub_eq_zero.mp this
  · intro h n hn
    rw [← h, pdWeightProj_comp, ite_eq_right hn]

/-- A derivation lies in the span of the weight spaces `n ∈ P` as soon as its weights outside `P`
vanish. -/
lemma mem_iSup_dynWeightSpace_of [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (P : ℤ → Prop) {D : PointDerivation k A}
    (h : ∀ n : ℤ, ¬ P n → pdWeightProj c n D = 0) :
    D ∈ ⨆ (n : ℤ) (_ : P n), dynWeightSpace c n := by
  obtain ⟨S, hS⟩ := exists_finset_pdWeightProj_eq_zero (k := k) (A := A) c
  rw [← pdWeightProj_sum c hS D]
  refine Submodule.sum_mem _ fun n _ => ?_
  by_cases hn : P n
  · exact Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn ⟨D, rfl⟩)
  · rw [h n hn]; exact Submodule.zero_mem _

/-- **(b)** `Lie Q_λ = ⨆_{n > 0}` (`λ`-weight-`n` space). -/
theorem pointDerivationKill_dynamicUnipotent_eq [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) =
      ⨆ (n : ℤ) (_ : 0 < n), dynWeightSpace c n := by
  apply le_antisymm
  · intro D hD
    rw [mem_pointDerivationKill_dynamicUnipotent_iff] at hD
    exact mem_iSup_dynWeightSpace_of c _ fun n hn => hD n (not_lt.mp hn)
  · refine iSup_le fun n => iSup_le fun hn => fun D hD => ?_
    rw [mem_pointDerivationKill_dynamicUnipotent_iff]
    intro m hm
    rw [pdWeightProj_of_mem_dynWeightSpace hD, ite_eq_right (by omega)]

/-- **(b)** `Lie Q_{-λ} = ⨆_{n < 0}` (`λ`-weight-`n` space). -/
theorem pointDerivationKill_dynamicUnipotent_neg_eq [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c.neg) =
      ⨆ (n : ℤ) (_ : n < 0), dynWeightSpace c n := by
  apply le_antisymm
  · intro D hD
    rw [mem_pointDerivationKill_dynamicUnipotent_neg_iff] at hD
    exact mem_iSup_dynWeightSpace_of c _ fun n hn => hD n (not_lt.mp hn)
  · refine iSup_le fun n => iSup_le fun hn => fun D hD => ?_
    rw [mem_pointDerivationKill_dynamicUnipotent_neg_iff]
    intro m hm
    rw [pdWeightProj_of_mem_dynWeightSpace hD, ite_eq_right (by omega)]

/-! ### `Ad(L_λ(k))`-stability of the three summands -/

theorem Ad_mem_pointDerivationKill_dynamicLevi {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ leviSubgroup k k c) {D : PointDerivation k A}
    (hD : D ∈ pointDerivationKill (k := k) (dynamicLeviIdeal k A c)) :
    Ad g D ∈ pointDerivationKill (k := k) (dynamicLeviIdeal k A c) := by
  rw [mem_pointDerivationKill_dynamicLevi_iff] at hD ⊢
  intro n hn
  rw [pdWeightProj_Ad hg, hD n hn, map_zero]

theorem Ad_mem_pointDerivationKill_dynamicUnipotent
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ leviSubgroup k k c) {D : PointDerivation k A}
    (hD : D ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c)) :
    Ad g D ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) := by
  rw [mem_pointDerivationKill_dynamicUnipotent_iff] at hD ⊢
  intro n hn
  rw [pdWeightProj_Ad hg, hD n hn, map_zero]

theorem Ad_mem_pointDerivationKill_dynamicUnipotent_neg
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ leviSubgroup k k c) {D : PointDerivation k A}
    (hD : D ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c.neg)) :
    Ad g D ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c.neg) := by
  rw [mem_pointDerivationKill_dynamicUnipotent_neg_iff] at hD ⊢
  intro n hn
  rw [pdWeightProj_Ad hg, hD n hn, map_zero]

/-! ### `Lie G = Lie Q_{-λ} ⊕ Lie L_λ ⊕ Lie Q_λ` -/

/-- **(c)** Every `D ∈ Lie G` is a sum `D₁ + D₂ + D₃` with `D₁ ∈ Lie Q_{-λ}`, `D₂ ∈ Lie L_λ`,
`D₃ ∈ Lie Q_λ`. -/
theorem exists_lie_decomp [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (D : PointDerivation k A) :
    ∃ D₁ ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c.neg),
    ∃ D₂ ∈ pointDerivationKill (k := k) (dynamicLeviIdeal k A c),
    ∃ D₃ ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c),
      D₁ + D₂ + D₃ = D := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_pdWeightProj_eq_zero (k := k) (A := A) c
  set D₁ := ∑ n ∈ S.filter (· < 0), pdWeightProj c n D
  set D₂ := pdWeightProj c 0 D
  refine ⟨D₁, ?_, D₂, ?_, D - D₁ - D₂, ?_, by abel⟩
  · rw [mem_pointDerivationKill_dynamicUnipotent_neg_iff]
    intro m hm
    rw [pdWeightProj_sum_apply]
    exact ite_eq_right fun hmem => absurd (Finset.mem_filter.mp hmem).2 (by omega)
  · rw [mem_pointDerivationKill_dynamicLevi_iff]
    intro m hm
    rw [pdWeightProj_comp, ite_eq_right hm]
  · rw [mem_pointDerivationKill_dynamicUnipotent_iff]
    intro m hm
    rw [map_sub, map_sub, pdWeightProj_sum_apply, pdWeightProj_comp]
    rcases lt_or_eq_of_le hm with hlt | rfl
    · rw [ite_eq_right hlt.ne]
      by_cases hmS : m ∈ S
      · rw [ite_eq_left (Finset.mem_filter.mpr ⟨hmS, hlt⟩)]; simp
      · rw [ite_eq_right (fun h => hmS (Finset.mem_filter.mp h).1), hS D m hmS]; simp
    · simp

/-- **(c)** Independence: if `D₁ + D₂ + D₃ = 0` with `D₁ ∈ Lie Q_{-λ}`, `D₂ ∈ Lie L_λ`,
`D₃ ∈ Lie Q_λ`, then all three vanish. -/
theorem lie_decomp_eq_zero [Algebra.FiniteType k A]
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {D₁ D₂ D₃ : PointDerivation k A}
    (h₁ : D₁ ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c.neg))
    (h₂ : D₂ ∈ pointDerivationKill (k := k) (dynamicLeviIdeal k A c))
    (h₃ : D₃ ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c))
    (h : D₁ + D₂ + D₃ = 0) : D₁ = 0 ∧ D₂ = 0 ∧ D₃ = 0 := by
  rw [mem_pointDerivationKill_dynamicUnipotent_neg_iff] at h₁
  rw [mem_pointDerivationKill_dynamicLevi_iff] at h₂
  rw [mem_pointDerivationKill_dynamicUnipotent_iff] at h₃
  have hp : ∀ n : ℤ, pdWeightProj c n D₁ + pdWeightProj c n D₂ + pdWeightProj c n D₃ = 0 :=
    fun n => by rw [← map_add, ← map_add, h, map_zero]
  have e₁ : D₁ = 0 := eq_zero_of_forall_pdWeightProj_eq_zero c fun n => by
    rcases lt_or_ge n 0 with hn | hn
    · have := hp n
      rwa [h₂ n hn.ne, h₃ n hn.le, add_zero, add_zero] at this
    · exact h₁ n hn
  have e₃ : D₃ = 0 := eq_zero_of_forall_pdWeightProj_eq_zero c fun n => by
    rcases le_or_gt n 0 with hn | hn
    · exact h₃ n hn
    · have := hp n
      rwa [h₁ n hn.le, h₂ n hn.ne', zero_add, zero_add] at this
  refine ⟨e₁, ?_, e₃⟩
  rw [e₁, e₃, zero_add, add_zero] at h
  exact h

/-- **(c)** Uniqueness of the decomposition `Lie G = Lie Q_{-λ} ⊕ Lie L_λ ⊕ Lie Q_λ`. -/
theorem lie_decomp_unique [Algebra.FiniteType k A]
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {D₁ D₂ D₃ E₁ E₂ E₃ : PointDerivation k A}
    (h₁ : D₁ ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c.neg))
    (h₂ : D₂ ∈ pointDerivationKill (k := k) (dynamicLeviIdeal k A c))
    (h₃ : D₃ ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c))
    (k₁ : E₁ ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c.neg))
    (k₂ : E₂ ∈ pointDerivationKill (k := k) (dynamicLeviIdeal k A c))
    (k₃ : E₃ ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c))
    (h : D₁ + D₂ + D₃ = E₁ + E₂ + E₃) : D₁ = E₁ ∧ D₂ = E₂ ∧ D₃ = E₃ := by
  obtain ⟨e₁, e₂, e₃⟩ := lie_decomp_eq_zero (Submodule.sub_mem _ h₁ k₁)
    (Submodule.sub_mem _ h₂ k₂) (Submodule.sub_mem _ h₃ k₃)
    (by rw [← sub_eq_zero] at h; rw [← h]; abel)
  exact ⟨sub_eq_zero.mp e₁, sub_eq_zero.mp e₂, sub_eq_zero.mp e₃⟩

/-! ### Restriction to fixed vectors of a subgroup of `L_λ(k)` -/

/-- The `J`-fixed vectors in `Lie G` for a subgroup `J ≤ G(k)` acting by `Ad`. -/
def lieFixed (J : Subgroup (WithConv (A →ₐ[k] k))) : Submodule k (PointDerivation k A) where
  carrier := {D | ∀ g ∈ J, Ad g D = D}
  add_mem' {D₁ D₂} h₁ h₂ g hg := by rw [map_add, h₁ g hg, h₂ g hg]
  zero_mem' g _ := map_zero _
  smul_mem' r {D} hD g hg := by rw [map_smul, hD g hg]

lemma mem_lieFixed_iff (J : Subgroup (WithConv (A →ₐ[k] k))) (D : PointDerivation k A) :
    D ∈ lieFixed J ↔ ∀ g ∈ J, Ad g D = D := Iff.rfl

/-- **(c)** For `J ≤ L_λ(k)`, the decomposition `Lie G = Lie Q_{-λ} ⊕ Lie L_λ ⊕ Lie Q_λ` restricts to
the `J`-fixed vectors: each component of a `J`-fixed vector is `J`-fixed. -/
theorem lie_decomp_mem_lieFixed [Algebra.FiniteType k A]
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : J ≤ leviSubgroup k k c) {D₁ D₂ D₃ : PointDerivation k A}
    (h₁ : D₁ ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c.neg))
    (h₂ : D₂ ∈ pointDerivationKill (k := k) (dynamicLeviIdeal k A c))
    (h₃ : D₃ ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c))
    (hD : D₁ + D₂ + D₃ ∈ lieFixed J) :
    D₁ ∈ lieFixed J ∧ D₂ ∈ lieFixed J ∧ D₃ ∈ lieFixed J := by
  have key : ∀ g ∈ J, Ad g D₁ = D₁ ∧ Ad g D₂ = D₂ ∧ Ad g D₃ = D₃ := fun g hg =>
    lie_decomp_unique (Ad_mem_pointDerivationKill_dynamicUnipotent_neg (hJ hg) h₁)
      (Ad_mem_pointDerivationKill_dynamicLevi (hJ hg) h₂)
      (Ad_mem_pointDerivationKill_dynamicUnipotent (hJ hg) h₃) h₁ h₂ h₃
      (by rw [← map_add, ← map_add]; exact hD g hg)
  exact ⟨fun g hg => (key g hg).1, fun g hg => (key g hg).2.1, fun g hg => (key g hg).2.2⟩

/-- **(c)** Every `J`-fixed vector (`J ≤ L_λ(k)`) decomposes as a sum of `J`-fixed vectors in
`Lie Q_{-λ}`, `Lie L_λ`, `Lie Q_λ`. -/
theorem exists_lie_decomp_lieFixed [Algebra.FiniteType k A]
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : J ≤ leviSubgroup k k c) {D : PointDerivation k A} (hD : D ∈ lieFixed J) :
    ∃ D₁ ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c.neg) ⊓ lieFixed J,
    ∃ D₂ ∈ pointDerivationKill (k := k) (dynamicLeviIdeal k A c) ⊓ lieFixed J,
    ∃ D₃ ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) ⊓ lieFixed J,
      D₁ + D₂ + D₃ = D := by
  obtain ⟨D₁, h₁, D₂, h₂, D₃, h₃, rfl⟩ := exists_lie_decomp c D
  obtain ⟨f₁, f₂, f₃⟩ := lie_decomp_mem_lieFixed hJ h₁ h₂ h₃ hD
  exact ⟨D₁, ⟨h₁, f₁⟩, D₂, ⟨h₂, f₂⟩, D₃, ⟨h₃, f₃⟩, rfl⟩

end LieWeights

end GroupScheme

end AlgebraicGeometry
