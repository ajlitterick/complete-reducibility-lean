import AlgGroups.Structure.Transporter.Main
import AlgGroups.Structure.Dynamic.CommutingCocharacters
import AlgGroups.Structure.UnipotentRadicalParabolic
import CompleteReducibility.GCR

/-!
# Complete reducibility from unipotent conjugacy into the limit image

For `G = Spec A` over a field `k`, a cocharacter `λ` and `X ≤ P_λ(k)`, `c_λ(X)` (`limitImage`) is
the image of `X` under the limit map `c_λ : P_λ → L_λ`, `x ↦ lim_{t→0} λ(t) x λ(t)⁻¹`.

## Main results

* `isGCompletelyReducible_of_forall_conj_eq_limitImage`: if for every cocharacter `λ` with
  `X ≤ P_λ(k)` the subgroup `X` is `U_λ(k)`-conjugate to `c_λ(X)`, then `X` is `G`-completely
  reducible (`isGCompletelyReducible_of_forall_conj_le_leviSubgroup`: the same with `c_λ(X)`
  replaced by any subgroup of `L_λ(k)`).
* `isGCompletelyReducible_quotient_of_forall_conj_eq_limitImage`: the same for a closed subgroup
  `H = Spec (A ⧸ I_H)` and `X ≤ H(k)`, with the hypothesis stated in `G`: for every `λ ∈ Y(H)`
  with `X ≤ P_λ(H)`, `X` is `R_u(P_λ(H))`-conjugate to `c_λ(X)`; here `R_u(P_λ(H))` is
  `U_H(λ) = Spec (A ⧸ (I_H ⊔ I_Q))`. Then `X` is `H`-completely reducible.

No reductivity, characteristic or connectedness hypothesis is needed.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme


/-! ### The limit map on `k`-points of `P_λ` -/

section LimitConv

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))

/-- `P_λ(k)` in the `WithConv` model, mapped into the points model. -/
noncomputable def parToDynamicParabolic : parSubgroup k k c →* dynamicParabolic k A c :=
  ((Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom.comp
    (parSubgroup k k c).subtype).codRestrict _
    (fun g => (mem_dynamicParabolic_mapMulEquiv_iff k A c g.1).2 g.2)

/-- The limit map `c_λ : P_λ(k) → L_λ(k)`, `x ↦ lim_{t→0} λ(t) x λ(t)⁻¹`, on `WithConv` points. -/
noncomputable def limitMapPoints : parSubgroup k k c →* WithConv (A →ₐ[k] k) :=
  (Spec.mapMulEquiv (R := k) (S := A) (T := k)).symm.toMonoidHom.comp
    ((limitMap k A c).comp (parToDynamicParabolic c))

lemma mapMulEquiv_limitMapPoints (g : parSubgroup k k c) :
    Spec.mapMulEquiv (limitMapPoints c g) =
      limitMap k A c ⟨Spec.mapMulEquiv g.1,
        (mem_dynamicParabolic_mapMulEquiv_iff k A c g.1).2 g.2⟩ := by
  simp only [limitMapPoints, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  rfl

/-- `c_λ(x)(a) = x(γ₀ a)`, with `γ₀` the weight-zero component for `λ`. -/
lemma limitMapPoints_ofConv_apply (g : parSubgroup k k c) (a : A) :
    (limitMapPoints c g).ofConv a = g.1.ofConv (dynCoeff k c 0 a) := by
  obtain ⟨ℓ, hℓ, hlim⟩ := CommutingCocharacters.limitMap_mapMulEquiv k A c g.1 g.2
  have h : limitMapPoints c g = ℓ := by
    apply (Spec.mapMulEquiv (R := k) (S := A) (T := k)).injective
    rw [mapMulEquiv_limitMapPoints, hlim]
  rw [h, hℓ]

lemma limitMapPoints_mem_leviSubgroup (g : parSubgroup k k c) :
    limitMapPoints c g ∈ leviSubgroup k k c := by
  rw [← mem_dynamicLevi_mapMulEquiv_iff, mapMulEquiv_limitMapPoints]
  exact limitMap_mem_dynamicLevi k A c _

/-- If `λ ∈ Y(H)` then `c_λ` maps `P_λ(k) ∩ H(k)` into `H(k)`. -/
lemma killsIdeal_limitMapPoints (I_H : Ideal A) [I_H.IsHopfIdeal k] (hc : CocharFactorsThrough I_H c)
    (g : parSubgroup k k c) (hg : KillsIdeal k A I_H g.1) :
    KillsIdeal k A I_H (limitMapPoints c g) := fun a ha => by
  change (limitMapPoints c g).ofConv a = 0
  rw [limitMapPoints_ofConv_apply]
  exact hg _ (dynStable_of_cocharFactorsThrough I_H hc 0 a ha)

/-- `c_λ(X)`: the image of `X ∩ P_λ(k)` under the limit map. -/
noncomputable def limitImage (X : Subgroup (WithConv (A →ₐ[k] k))) :
    Subgroup (WithConv (A →ₐ[k] k)) :=
  (X.subgroupOf (parSubgroup k k c)).map (limitMapPoints c)

lemma mem_limitImage_iff {X : Subgroup (WithConv (A →ₐ[k] k))} (hX : X ≤ parSubgroup k k c)
    (j : WithConv (A →ₐ[k] k)) :
    j ∈ limitImage c X ↔ ∃ (x : WithConv (A →ₐ[k] k)) (hx : x ∈ X), limitMapPoints c ⟨x, hX hx⟩ = j := by
  constructor
  · rintro ⟨⟨x, hxP⟩, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hX hx⟩, hx, rfl⟩

lemma limitImage_le_leviSubgroup (X : Subgroup (WithConv (A →ₐ[k] k))) :
    limitImage c X ≤ leviSubgroup k k c := by
  rintro _ ⟨g, -, rfl⟩
  exact limitMapPoints_mem_leviSubgroup c g

end LimitConv

/-! ### Complete reducibility from unipotent conjugacy -/

section UnipotentConj

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- If for every cocharacter `λ` with `X ≤ P_λ(k)` some `r ∈ U_λ(k)` has `r X r⁻¹ ≤ L_λ(k)`, then
`X` is `G`-completely reducible. -/
theorem isGCompletelyReducible_of_forall_conj_le_leviSubgroup {X : Subgroup (WithConv (A →ₐ[k] k))}
    (h : ∀ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)), X ≤ parSubgroup k k c →
      ∃ r ∈ uniSubgroup k k c, conjSubgroup r X ≤ leviSubgroup k k c) :
    IsGCompletelyReducible k A
      (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  set φ := Spec.mapMulEquiv (R := k) (S := A) (T := k)
  apply isGCompletelyReducible_of_unipotentConjCondition
  intro c _ hc
  obtain ⟨r, hr, hrX⟩ := h c fun y hy =>
    (mem_dynamicParabolic_mapMulEquiv_iff k A c y).1 (hc ⟨y, hy, rfl⟩)
  refine ⟨(φ r)⁻¹, ⟨(dynamicUnipotent k A c).inv_mem
    ((mem_dynamicUnipotent_mapMulEquiv_iff k A c r).2 hr), trivial⟩, ?_⟩
  rw [← conjSubgroup_dynamicLevi]
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_conjSubgroup_iff, inv_inv]
  change φ r * φ y * (φ r)⁻¹ ∈ _
  rw [← map_inv, ← map_mul, ← map_mul, mem_dynamicLevi_mapMulEquiv_iff]
  exact hrX ⟨y, hy, rfl⟩

/-- **Complete reducibility from unipotent conjugacy into the limit image**: if for every
cocharacter `λ` with `X ≤ P_λ(k)` the subgroup `X` is `U_λ(k)`-conjugate to `c_λ(X)`, then `X` is
`G`-completely reducible. No reductivity or characteristic hypothesis. -/
theorem isGCompletelyReducible_of_forall_conj_eq_limitImage {X : Subgroup (WithConv (A →ₐ[k] k))}
    (h : ∀ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)), X ≤ parSubgroup k k c →
      ∃ r ∈ uniSubgroup k k c, conjSubgroup r X = limitImage c X) :
    IsGCompletelyReducible k A
      (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) :=
  isGCompletelyReducible_of_forall_conj_le_leviSubgroup fun c hc =>
    (h c hc).imp fun _ ⟨hr, he⟩ => ⟨hr, he ▸ limitImage_le_leviSubgroup c X⟩

variable (I_H : Ideal A) [I_H.IsHopfIdeal k]

local notation "pull" => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I_H)

/-- The closed-subgroup form of `isGCompletelyReducible_of_forall_conj_le_leviSubgroup`, with the
hypothesis stated in `G`. Let `H = Spec (A ⧸ I_H)` and `X ≤ H(k)`. Suppose that for every
cocharacter `λ` of `G` factoring through `H` with `X ≤ P_λ(k)`, some `r ∈ U_H(λ)(k)` (a point of
`G` killing `I_H ⊔ I_Q`) has `r X r⁻¹ ≤ L_λ(k)`. Then `X` is `H`-completely reducible. -/
theorem isGCompletelyReducible_quotient_of_forall_conj_le_leviSubgroup
    (X : Subgroup (WithConv ((A ⧸ I_H) →ₐ[k] k)))
    (h : ∀ (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))), CocharFactorsThrough I_H c →
      X.map pull ≤ parSubgroup k k c →
      ∃ r : WithConv (A →ₐ[k] k), KillsIdeal k A (I_H ⊔ dynamicUnipotentIdeal k A c) r ∧
        conjSubgroup r (X.map pull) ≤ leviSubgroup k k c) :
    IsGCompletelyReducible k (A ⧸ I_H)
      (X.map (Spec.mapMulEquiv (R := k) (S := A ⧸ I_H) (T := k)).toMonoidHom) := by
  apply isGCompletelyReducible_of_forall_conj_le_leviSubgroup
  intro ν hν
  obtain ⟨c, hc, rfl⟩ : ∃ c hc, cocharRestrict I_H c hc = ν :=
    ⟨_, _, cocharRestrict_cocharOfQuotient I_H ν (cocharFactorsThrough_cocharOfQuotient_self I_H ν)⟩
  have hXGP : X.map pull ≤ parSubgroup k k c := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← killsIdeal_parabolic_iff, ← killsIdeal_map_mk_iff_pull,
      map_mk_dynamicParabolicIdeal (J := I_H) c hc, killsIdeal_parabolic_iff]
    exact hν hy
  obtain ⟨r, hr, hrX⟩ := h c hc hXGP
  obtain ⟨rB, hrB⟩ := exists_kPointsPullHom_mk_eq I_H fun a ha => hr a (Ideal.mem_sup_left ha)
  refine ⟨rB, ?_, ?_⟩
  · rw [← killsIdeal_unipotent_iff, ← map_mk_dynamicUnipotentIdeal (J := I_H) c hc,
      killsIdeal_map_mk_iff_pull, hrB]
    exact fun a ha => hr a (Ideal.mem_sup_right ha)
  · rintro _ ⟨y, hy, rfl⟩
    rw [← killsIdeal_levi_iff, ← map_mk_dynamicLeviIdeal (J := I_H) c hc, killsIdeal_map_mk_iff_pull,
      killsIdeal_levi_iff]
    refine hrX ⟨pull y, ⟨y, hy, rfl⟩, ?_⟩
    simp [MulAut.conj_apply, hrB]

/-- **Complete reducibility from unipotent conjugacy into the limit image, for a closed
subgroup**. Let
`H = Spec (A ⧸ I_H)` and `X ≤ H(k)`. Suppose that for every cocharacter `λ` of `G` factoring through
`H` (that is, `λ ∈ Y(H)`) with `X ≤ P_λ(H)`, the subgroup `X` is `R_u(P_λ(H))`-conjugate to
`c_λ(X)`, where `R_u(P_λ(H)) = U_H(λ)` is the subgroup of `G` with ideal `I_H ⊔ I_Q`. Then `X` is
`H`-completely reducible. No reductivity, characteristic or connectedness hypothesis.

The hypothesis is stated for `pull X ≤ G(k)`; `c_λ(pull X)` is computed in `G`. -/
theorem isGCompletelyReducible_quotient_of_forall_conj_eq_limitImage
    (X : Subgroup (WithConv ((A ⧸ I_H) →ₐ[k] k)))
    (h : ∀ (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))), CocharFactorsThrough I_H c →
      X.map pull ≤ parSubgroup k k c →
      ∃ r : WithConv (A →ₐ[k] k), KillsIdeal k A (I_H ⊔ dynamicUnipotentIdeal k A c) r ∧
        conjSubgroup r (X.map pull) = limitImage c (X.map pull)) :
    IsGCompletelyReducible k (A ⧸ I_H)
      (X.map (Spec.mapMulEquiv (R := k) (S := A ⧸ I_H) (T := k)).toMonoidHom) :=
  isGCompletelyReducible_quotient_of_forall_conj_le_leviSubgroup I_H X fun c hc hXP =>
    (h c hc hXP).imp fun _ ⟨hr, he⟩ => ⟨hr, he ▸ limitImage_le_leviSubgroup c _⟩

end UnipotentConj

end GroupScheme

end AlgebraicGeometry
