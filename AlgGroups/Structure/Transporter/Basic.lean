import AlgGroups.Structure.CocharImage
import AlgGroups.Structure.RootSubgroups.Graded
import AlgGroups.Structure.Reflections
import AlgGroups.Structure.Roots

/-!
# The transporter scheme `Z_J(Q, R)`

Let `G = Spec A` (`A` a commutative Hopf algebra over a field `k`), let `Q = Spec (A ⧸ I_Q)` and
`R = Spec (A ⧸ I_R)` be closed subschemes, and let `J` be a set of `k`-points of `G`. The
*transporter* is the closed subscheme
`Z = Z_J(Q, R) = {u ∈ Q : u⁻¹ (j u j⁻¹) ∈ R for all j ∈ J}`.
It is the preimage in `Q` of the `J`-fixed locus of `Q/R`, and replaces that quotient in
`AlgGroups.Structure.Transporter.Main`.

## Main definitions

* `ptT T j`: a `k`-point `j` pushed to a `T`-point, `j_T = ι_T ∘ j`.
* `transporterAlgHom j : A →ₐ[k] A`: the comorphism of `u ↦ u⁻¹ (j u j⁻¹)`, defined in the
  convolution group `WithConv (A →ₐ[k] A)` as `id⁻¹ * conj_j`.
* `transporterIdeal I_Q I_R J = I_Q ⊔ span {τ_j f | j ∈ J, f ∈ I_R}`: the ideal of `Z`.
* `transporterTangent I_R J`: the subspace `{x | (Ad j - 1) x ∈ Lie R for all j ∈ J}`.
* `DynStable c I`: the ideal `I` is stable under every weight projection `γₙ = dynCoeff k c n`
  (i.e. `Spec (A ⧸ I)` is `c`-homogeneous).

## Main results

* `comp_transporterAlgHom` (points of `τ_j`): for every `k`-algebra `T` and `u ∈ G(T)`,
  `u ∘ τ_j = u⁻¹ * j_T * u * j_T⁻¹`.
* `killsIdeal_transporterIdeal_iff` (points of `Z`): `u` kills `transporterIdeal I_Q I_R J` iff
  `u` kills `I_Q` and `u⁻¹ j_T u j_T⁻¹` kills `I_R` for every `j ∈ J`. (No Hopf hypotheses.)
* `pointDerivation_transporterAlgHom` (the derivative of `u ↦ u⁻¹ c_j(u)` at `1`):
  `D ∘ τ_j = Ad j D - D`.
* `pointDerivationKill_transporterIdeal` (tangent space of `Z` at `1`): if `I_R` lies in the
  augmentation ideal, `Lie Z = Lie Q ∩ {D | ∀ j ∈ J, Ad j D - D ∈ Lie R}`;
  `pointDerivationKill_transporterIdeal_le` gives `≤` with no hypothesis, and
  `mem_pointDerivationKill_of_mem_transporterIdeal` the pointwise form.
* `dynCoeff_transporterAlgHom`: for `j ∈ L_λ(k)`, `γₙ ∘ τ_j = τ_j ∘ γₙ`.
* `dynStable_transporterIdeal` (homogeneity of `Z`): if `J ⊆ L_λ(k)` and `I_Q`, `I_R` are
  `γₙ`-stable, so is `transporterIdeal I_Q I_R J`.
* `dynStable_of_cocharFactorsThrough`: if `λ` factors through `H = Spec (A ⧸ I_H)` (`I_H` Hopf),
  then `I_H` is `γₙ`-stable; `dynStable_dynamicUnipotentIdeal`: `I_{U(λ)}` is `γₙ`-stable;
  `DynStable.sup`, `dynStable_span`.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry

namespace GroupScheme

open CommutingCocharacters

section TransporterMap

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- A `k`-point `j` of `G` as a `T`-point: `j_T = ι_T ∘ j`. -/
noncomputable abbrev ptT (T : Type u) [CommRing T] [Algebra k T] (j : WithConv (A →ₐ[k] k)) :
    WithConv (A →ₐ[k] T) :=
  convPost k A (Algebra.ofId k T) j

/-- The comorphism `τ_j : A →ₐ[k] A` of the morphism `G → G`, `u ↦ u⁻¹ (j u j⁻¹)`: in the
convolution group `WithConv (A →ₐ[k] A)`, `τ_j = id⁻¹ * conj_j`. -/
noncomputable def transporterAlgHom (j : WithConv (A →ₐ[k] k)) : A →ₐ[k] A :=
  ((toConv (AlgHom.id k A))⁻¹ * toConv (conjAlgEquiv j).toAlgHom).ofConv

/-- **Points of `τ_j`**: `u ∘ τ_j = u⁻¹ * j_T * u * j_T⁻¹` for every `T`-point `u`. -/
theorem comp_transporterAlgHom {T : Type u} [CommRing T] [Algebra k T]
    (u : WithConv (A →ₐ[k] T)) (j : WithConv (A →ₐ[k] k)) :
    u.ofConv.comp (transporterAlgHom j) = (u⁻¹ * ptT T j * u * (ptT T j)⁻¹).ofConv := by
  rw [transporterAlgHom, AlgHom.comp_convMul_distrib, comp_conjAlgEquiv_of_algebra]
  have h : toConv (u.ofConv.comp ((toConv (AlgHom.id k A))⁻¹).ofConv) = u⁻¹ := rfl
  rw [h, toConv_ofConv, mul_assoc, mul_assoc, mul_assoc]

lemma transporterAlgHom_apply_eq {T : Type u} [CommRing T] [Algebra k T]
    (u : WithConv (A →ₐ[k] T)) (j : WithConv (A →ₐ[k] k)) (a : A) :
    u.ofConv (transporterAlgHom j a) = (u⁻¹ * ptT T j * u * (ptT T j)⁻¹).ofConv a := by
  rw [← comp_transporterAlgHom]; rfl

/-- `τ_j` as an element of the convolution group: `τ_j = id⁻¹ * j_A * id * j_A⁻¹`. -/
lemma toConv_transporterAlgHom (j : WithConv (A →ₐ[k] k)) :
    toConv (transporterAlgHom j) =
      (toConv (AlgHom.id k A))⁻¹ * ptT A j * toConv (AlgHom.id k A) * (ptT A j)⁻¹ := by
  rw [← toConv_ofConv ((toConv (AlgHom.id k A))⁻¹ * ptT A j * toConv (AlgHom.id k A) *
    (ptT A j)⁻¹), ← comp_transporterAlgHom]
  rfl

/-- `τ_j` preserves the counit (it is the comorphism of a pointed map `1 ↦ 1`). -/
lemma counit_transporterAlgHom (j : WithConv (A →ₐ[k] k)) (a : A) :
    Coalgebra.counit (R := k) (transporterAlgHom j a) = Coalgebra.counit (R := k) a := by
  have h := transporterAlgHom_apply_eq (1 : WithConv (A →ₐ[k] k)) j a
  have hj : ptT k j = j := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
    rw [convPost_ofConv_apply]; rfl
  rw [hj, inv_one, one_mul, mul_one, mul_inv_cancel] at h
  exact h

end TransporterMap

/-! ### The transporter ideal and its points -/

section TransporterIdeal

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- The generators `τ_j f` (`j ∈ J`, `f ∈ I_R`) of the condition `u⁻¹ j u j⁻¹ ∈ R`. -/
def transporterGens (I_R : Ideal A) (J : Set (WithConv (A →ₐ[k] k))) : Set A :=
  {x | ∃ j ∈ J, ∃ f ∈ I_R, transporterAlgHom j f = x}

/-- The ideal of the transporter `Z_J(Q, R) = {u ∈ Q : u⁻¹ j u j⁻¹ ∈ R, ∀ j ∈ J}`. -/
def transporterIdeal (I_Q I_R : Ideal A) (J : Set (WithConv (A →ₐ[k] k))) : Ideal A :=
  I_Q ⊔ Ideal.span (transporterGens I_R J)

lemma le_transporterIdeal (I_Q I_R : Ideal A) (J : Set (WithConv (A →ₐ[k] k))) :
    I_Q ≤ transporterIdeal I_Q I_R J := le_sup_left

lemma transporterAlgHom_mem_transporterIdeal (I_Q : Ideal A) {I_R : Ideal A}
    {J : Set (WithConv (A →ₐ[k] k))} {j : WithConv (A →ₐ[k] k)} (hj : j ∈ J) {f : A}
    (hf : f ∈ I_R) : transporterAlgHom j f ∈ transporterIdeal I_Q I_R J :=
  Ideal.mem_sup_right (Ideal.subset_span ⟨j, hj, f, hf, rfl⟩)

lemma killsIdeal_iff_le_ker (I : Ideal A) {T : Type u} [CommRing T] [Algebra k T]
    (u : WithConv (A →ₐ[k] T)) : KillsIdeal k A I u ↔ I ≤ RingHom.ker (u.ofConv : A →+* T) :=
  Iff.rfl

lemma killsIdeal_sup_iff (I I' : Ideal A) {T : Type u} [CommRing T] [Algebra k T]
    (u : WithConv (A →ₐ[k] T)) :
    KillsIdeal k A (I ⊔ I') u ↔ KillsIdeal k A I u ∧ KillsIdeal k A I' u := by
  simp only [killsIdeal_iff_le_ker, sup_le_iff]

/-- **Points of the transporter**: `u ∈ Z(T)` iff `u ∈ Q(T)` and `u⁻¹ j_T u j_T⁻¹ ∈ R(T)` for
every `j ∈ J`. -/
theorem killsIdeal_transporterIdeal_iff (I_Q I_R : Ideal A) (J : Set (WithConv (A →ₐ[k] k)))
    {T : Type u} [CommRing T] [Algebra k T] (u : WithConv (A →ₐ[k] T)) :
    KillsIdeal k A (transporterIdeal I_Q I_R J) u ↔
      KillsIdeal k A I_Q u ∧ ∀ j ∈ J, KillsIdeal k A I_R (u⁻¹ * ptT T j * u * (ptT T j)⁻¹) := by
  rw [transporterIdeal, killsIdeal_sup_iff, killsIdeal_span_iff]
  refine and_congr Iff.rfl ⟨fun h j hj f hf => ?_, fun h x hx => ?_⟩
  · rw [← transporterAlgHom_apply_eq]
    exact h _ ⟨j, hj, f, hf, rfl⟩
  · obtain ⟨j, hj, f, hf, rfl⟩ := hx
    rw [transporterAlgHom_apply_eq]
    exact h j hj f hf

end TransporterIdeal

/-! ### The tangent space of the transporter at `1` -/

section Tangent

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- Derivative of a convolution product of counit-preserving maps at the identity:
`D ∘ (P * Q) = D ∘ P + D ∘ Q`. -/
lemma pointDerivation_convMul_apply (D : PointDerivation k A) (P Q : WithConv (A →ₐ[k] A))
    (hP : ∀ a, Coalgebra.counit (R := k) (P.ofConv a) = Coalgebra.counit (R := k) a)
    (hQ : ∀ a, Coalgebra.counit (R := k) (Q.ofConv a) = Coalgebra.counit (R := k) a) (a : A) :
    D ((P * Q).ofConv a) = D (P.ofConv a) + D (Q.ofConv a) := by
  classical
  let 𝓡 := Coalgebra.Repr.arbitrary k a
  have h1 : (P * Q).ofConv a = ∑ i ∈ 𝓡.index, P.ofConv (𝓡.left i) * Q.ofConv (𝓡.right i) := by
    have := Coalgebra.Repr.convMul_apply 𝓡 (toConv P.ofConv.toLinearMap)
      (toConv Q.ofConv.toLinearMap)
    rw [← AlgHom.toLinearMap_convMul] at this
    exact this
  have hl : ∑ i ∈ 𝓡.index, Coalgebra.counit (R := k) (𝓡.left i) • 𝓡.right i = a :=
    Coalgebra.sum_counit_smul 𝓡
  have hr : ∑ i ∈ 𝓡.index, Coalgebra.counit (R := k) (𝓡.right i) • 𝓡.left i = a := by
    have := congrArg (TensorProduct.rid k A) (Coalgebra.sum_tmul_counit_eq 𝓡)
    rw [map_sum] at this
    simpa only [TensorProduct.rid_tmul, one_smul] using this
  have eP : D (P.ofConv a) =
      ∑ i ∈ 𝓡.index, D (P.ofConv (𝓡.left i)) * Coalgebra.counit (R := k) (𝓡.right i) := by
    calc D (P.ofConv a) =
        D (P.ofConv (∑ i ∈ 𝓡.index, Coalgebra.counit (R := k) (𝓡.right i) • 𝓡.left i)) := by
          rw [hr]
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  have eQ : D (Q.ofConv a) =
      ∑ i ∈ 𝓡.index, Coalgebra.counit (R := k) (𝓡.left i) * D (Q.ofConv (𝓡.right i)) := by
    calc D (Q.ofConv a) =
        D (Q.ofConv (∑ i ∈ 𝓡.index, Coalgebra.counit (R := k) (𝓡.left i) • 𝓡.right i)) := by
          rw [hl]
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  rw [h1, map_sum, eP, eQ, add_comm]
  simp only [PointDerivation.apply_mul, hP, hQ, Finset.sum_add_distrib]

/-- `D ∘ S = -D` for the antipode `S`. -/
lemma pointDerivation_antipode (D : PointDerivation k A) (a : A) :
    D (((toConv (AlgHom.id k A))⁻¹ : WithConv (A →ₐ[k] A)).ofConv a) = -D a := by
  have hS : ∀ a, Coalgebra.counit (R := k)
      (((toConv (AlgHom.id k A))⁻¹ : WithConv (A →ₐ[k] A)).ofConv a) =
        Coalgebra.counit (R := k) a := fun a =>
    AlgHom.congr_fun (AlgHom.counitAlgHom_comp_antipodeAlgHom (R := k) (A := A)) a
  have h := pointDerivation_convMul_apply D ((toConv (AlgHom.id k A))⁻¹) (toConv (AlgHom.id k A))
    hS (fun _ => rfl) a
  rw [inv_mul_cancel] at h
  change D (algebraMap k A (Coalgebra.counit (R := k) a)) = _ at h
  rw [PointDerivation.apply_algebraMap] at h
  change (0 : k) = _ + D a at h
  linear_combination -h

/-- **The derivative of `u ↦ u⁻¹ (j u j⁻¹)` at `1`**: `D ∘ τ_j = Ad j D - D`. -/
theorem pointDerivation_transporterAlgHom (D : PointDerivation k A)
    (j : WithConv (A →ₐ[k] k)) (a : A) :
    D (transporterAlgHom j a) = Ad j D a - D a := by
  have hS : ∀ a, Coalgebra.counit (R := k)
      (((toConv (AlgHom.id k A))⁻¹ : WithConv (A →ₐ[k] A)).ofConv a) =
        Coalgebra.counit (R := k) a := fun a =>
    AlgHom.congr_fun (AlgHom.counitAlgHom_comp_antipodeAlgHom (R := k) (A := A)) a
  have h := pointDerivation_convMul_apply D ((toConv (AlgHom.id k A))⁻¹)
    (toConv (conjAlgEquiv j).toAlgHom) hS (fun a => counit_conjAlgEquiv j a) a
  change D (transporterAlgHom j a) = _ at h
  rw [h, pointDerivation_antipode, Ad_apply]
  change -D a + D (conjAlgEquiv j a) = _
  ring

/-- The `J`-transporter condition on tangent vectors: `{D | ∀ j ∈ J, Ad j D - D ∈ Lie R}`. -/
noncomputable def transporterTangent (I_R : Ideal A) (J : Set (WithConv (A →ₐ[k] k))) :
    Submodule k (PointDerivation k A) :=
  ⨅ j ∈ J, (pointDerivationKill I_R).comap ((Ad j).toLinearMap - LinearMap.id)

lemma mem_transporterTangent_iff (I_R : Ideal A) (J : Set (WithConv (A →ₐ[k] k)))
    (D : PointDerivation k A) :
    D ∈ transporterTangent I_R J ↔ ∀ j ∈ J, Ad j D - D ∈ pointDerivationKill I_R := by
  simp only [transporterTangent, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.sub_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.id_apply]

/-- **Tangent bound**: a tangent vector `D` to `Z` at `1` lies in `Lie Q` and satisfies
`(Ad j - 1) D ∈ Lie R` for every `j ∈ J`. -/
theorem mem_pointDerivationKill_of_mem_transporterIdeal {I_Q I_R : Ideal A}
    {J : Set (WithConv (A →ₐ[k] k))} {D : PointDerivation k A}
    (hD : D ∈ pointDerivationKill (transporterIdeal I_Q I_R J)) :
    D ∈ pointDerivationKill I_Q ∧ ∀ j ∈ J, Ad j D - D ∈ pointDerivationKill I_R := by
  refine ⟨fun x hx => hD x (le_transporterIdeal I_Q I_R J hx), fun j hj f hf => ?_⟩
  have h := hD _ (transporterAlgHom_mem_transporterIdeal I_Q hj hf)
  rw [pointDerivation_transporterAlgHom] at h
  rw [sub_eq_add_neg, PointDerivation.add_apply, PointDerivation.neg_apply, ← sub_eq_add_neg]
  exact h

theorem pointDerivationKill_transporterIdeal_le (I_Q I_R : Ideal A)
    (J : Set (WithConv (A →ₐ[k] k))) :
    pointDerivationKill (transporterIdeal I_Q I_R J) ≤
      pointDerivationKill I_Q ⊓ transporterTangent I_R J := fun D hD => by
  obtain ⟨h1, h2⟩ := mem_pointDerivationKill_of_mem_transporterIdeal hD
  exact ⟨h1, (mem_transporterTangent_iff I_R J D).2 h2⟩

/-- A point derivation vanishing on a set `S` of augmentation-ideal elements vanishes on
`span S`. -/
lemma pointDerivation_span_eq_zero (D : PointDerivation k A) (S : Set A)
    (hS : ∀ x ∈ S, Coalgebra.counit (R := k) x = 0) (hD : ∀ x ∈ S, D x = 0) :
    ∀ x ∈ Ideal.span S, D x = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hD y hy
  | zero => exact map_zero D
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul a y hy' hy =>
    rw [smul_eq_mul, PointDerivation.apply_mul, hy, mul_zero, zero_add]
    have : Coalgebra.counit (R := k) y = 0 := by
      have hle : Ideal.span S ≤ RingHom.ker (Bialgebra.counitAlgHom k A : A →+* k) := by
        rw [Ideal.span_le]; intro z hz; exact hS z hz
      exact hle hy'
    rw [this, mul_zero]

/-- **Tangent space of the transporter at `1`**: if `I_R` lies in the augmentation ideal
(`1 ∈ R`), then `Lie Z = Lie Q ∩ {D | ∀ j ∈ J, (Ad j - 1) D ∈ Lie R}`. -/
theorem pointDerivationKill_transporterIdeal (I_Q I_R : Ideal A)
    (J : Set (WithConv (A →ₐ[k] k))) (hR : ∀ f ∈ I_R, Coalgebra.counit (R := k) f = 0) :
    pointDerivationKill (transporterIdeal I_Q I_R J) =
      pointDerivationKill I_Q ⊓ transporterTangent I_R J := by
  refine le_antisymm (pointDerivationKill_transporterIdeal_le I_Q I_R J) ?_
  rintro D ⟨hQ, hT⟩ x hx
  replace hT := (mem_transporterTangent_iff I_R J D).1 hT
  rw [transporterIdeal, Submodule.mem_sup] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  rw [map_add, hQ y hy, zero_add]
  refine pointDerivation_span_eq_zero D _ ?_ ?_ z hz
  · rintro _ ⟨j, -, f, hf, rfl⟩
    rw [counit_transporterAlgHom]; exact hR f hf
  · rintro _ ⟨j, hj, f, hf, rfl⟩
    rw [pointDerivation_transporterAlgHom]
    have := hT j hj f hf
    rwa [sub_eq_add_neg, PointDerivation.add_apply, PointDerivation.neg_apply,
      ← sub_eq_add_neg] at this

end Tangent

/-! ### Homogeneity under a cocharacter -/

section Homogeneity

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))

/-- The ideal `I` is stable under every weight projection `γₙ = dynCoeff k c n`, i.e.
`Spec (A ⧸ I)` is homogeneous for the `c`-grading. -/
def DynStable (I : Ideal A) : Prop :=
  ∀ (n : ℤ), ∀ x ∈ I, dynCoeff k c n x ∈ I

variable {c}

lemma DynStable.sup {I I' : Ideal A} (h : DynStable c I) (h' : DynStable c I') :
    DynStable c (I ⊔ I') := by
  intro n x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [dynCoeff_add]
  exact add_mem (Ideal.mem_sup_left (h n y hy)) (Ideal.mem_sup_right (h' n z hz))

/-- An ideal generated by a set `S` whose weight components lie in the ideal is stable. -/
lemma dynStable_span (S : Set A) (h : ∀ x ∈ S, ∀ n : ℤ, dynCoeff k c n x ∈ Ideal.span S) :
    DynStable c (Ideal.span S) := by
  intro n x hx
  induction hx using Submodule.span_induction generalizing n with
  | mem y hy => exact h y hy n
  | zero => rw [dynCoeff_zero_elt]; exact zero_mem _
  | add y z _ _ hy hz => rw [dynCoeff_add]; exact add_mem (hy n) (hz n)
  | smul r y _ hy => exact mulMem_dynCoeff k c _ r y n fun q r' _ => Or.inr (hy r')

lemma dynStable_dynamicUnipotentIdeal : DynStable c (dynamicUnipotentIdeal k A c) :=
  fun n _ hx => dynCoeff_mem_dynamicUnipotentIdeal c hx n

/-- If `c` factors through the closed subgroup `H = Spec (A ⧸ I_H)`, then `I_H` is `γₙ`-stable. -/
lemma dynStable_of_cocharFactorsThrough (I_H : Ideal A) [I_H.IsHopfIdeal k]
    (hc : CocharFactorsThrough I_H c) : DynStable c I_H := by
  intro n x hx
  have h := dynCoeff_cocharRestrict I_H c hc n x
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, dynCoeff_zero_elt] at h
  exact Ideal.Quotient.eq_zero_iff_mem.mp h.symm

private lemma algHom_from_base_eq_of_comp {T : Type u} [CommRing T] [Algebra k T] (φ ψ : k →ₐ[k] T) :
    φ = ψ :=
  AlgHom.ext fun r => (φ.commutes r).trans (ψ.commutes r).symm

/-- A `k`-point of `L_λ` stays in `L_λ` after extending scalars. -/
lemma ptT_mem_leviSubgroup (T : Type u) [CommRing T] [Algebra k T] {j : WithConv (A →ₐ[k] k)}
    (hj : j ∈ leviSubgroup k k c) : ptT T j ∈ leviSubgroup k T c := by
  rw [mem_leviSubgroup_iff] at hj ⊢
  intro a n hn
  rw [convPost_ofConv_apply, hj a n hn, map_zero]

/-- For `j ∈ L_λ(k)`, the orbit map fixes `j_T`. -/
lemma orbitHom_ptT {T : Type u} [CommRing T] [Algebra k T] {j : WithConv (A →ₐ[k] k)}
    (hj : j ∈ leviSubgroup k k c) : orbitHom k T c (ptT T j) = ptT (GmHopf T) j := by
  have h := ptT_mem_leviSubgroup T hj
  change orbitHom k T c (ptT T j) = convPost k A (laurentConst k T) (ptT T j) at h
  rw [h, convPost_comp, algHom_from_base_eq_of_comp ((laurentConst k T).comp (Algebra.ofId k T))
    (Algebra.ofId k (GmHopf T))]

/-- For `j ∈ L_λ(k)`, `τ_j` commutes with the weight projections: `γₙ ∘ τ_j = τ_j ∘ γₙ`. -/
theorem dynCoeff_transporterAlgHom {j : WithConv (A →ₐ[k] k)} (hj : j ∈ leviSubgroup k k c)
    (n : ℤ) (a : A) :
    dynCoeff k c n (transporterAlgHom j a) = transporterAlgHom j (dynCoeff k c n a) := by
  set e : WithConv (A →ₐ[k] A) := toConv (AlgHom.id k A)
  set v := orbitHom k A c e
  have hO : orbitHom k A c (toConv (transporterAlgHom j)) =
      v⁻¹ * ptT (GmHopf A) j * v * (ptT (GmHopf A) j)⁻¹ := by
    rw [toConv_transporterAlgHom, map_mul, map_mul, map_mul, map_inv, map_inv, orbitHom_ptT hj]
  have h1 : dynCoeff k c n (transporterAlgHom j a) =
      ((v.ofConv.comp (transporterAlgHom j)) a).coeff n := rfl
  rw [h1, comp_transporterAlgHom, ← hO, orbitHom_coeff]

/-- **Homogeneity of the transporter**: if `J ⊆ L_λ(k)` and `I_Q`, `I_R` are `γₙ`-stable, so is
`transporterIdeal I_Q I_R J`. -/
theorem dynStable_transporterIdeal {I_Q I_R : Ideal A} {J : Set (WithConv (A →ₐ[k] k))}
    (hJ : J ⊆ leviSubgroup k k c) (hQ : DynStable c I_Q) (hR : DynStable c I_R) :
    DynStable c (transporterIdeal I_Q I_R J) := by
  refine hQ.sup (dynStable_span _ ?_)
  rintro _ ⟨j, hj, f, hf, rfl⟩ n
  rw [dynCoeff_transporterAlgHom (hJ hj)]
  exact Ideal.subset_span ⟨j, hj, _, hR n f hf, rfl⟩

end Homogeneity

end GroupScheme

end AlgebraicGeometry
