import AlgGroups.Structure.SubgroupCorootLength
import AlgGroups.RootData.CorootRatioThree

/-!
# No coroot length ratio `3` in a simple subgroup of rank at least `3`

Setting of `AlgGroups.Structure.SubgroupCorootLength`: `G = Spec A` connected reductive with maximal
torus `T = Spec (A ⧸ I)` and `W(G)`-invariant form `B = weylInvariantForm` on `Y(T) ⊗ ℚ`;
`K = Spec (A ⧸ I_K)` a connected reductive closed subgroup with maximal torus `T_K ≤ T`.

* `weylInvariantForm_cocharLatticeOf_ne_zero_of_coroot_lift`: the image in `G` of a coroot of `K`
  has non-zero `B`-length.
* `weylInvariantForm_coroot_lift_ne_three_mul`: if the root system of `K` is irreducible and
  `rank Y(T_K) ≥ 3`, then no two coroots `β^∨, η^∨` of `K` satisfy
  `B(η^∨, η^∨) = 3 B(β^∨, β^∨)`.  The form `B` restricted to `Y(T_K) ⊗ ℚ` is `W(K)`-invariant
  (`subgroupCorootForm_reflectionPerm`), so this is
  `RootPairing.exists_span_eq_top_of_form_coroot_eq_three_mul` for the root datum of `K`: the ratio
  `3` would force `dim Y(T_K) ⊗ ℚ ≤ 2`.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (IK : Ideal A) [IK.IsHopfIdeal k] [IsDomain (A ⧸ IK)]
variable (TK : Ideal (A ⧸ IK)) [TK.IsHopfIdeal k] [IsDomain ((A ⧸ IK) ⧸ TK)]

/-- The image in `G` of a coroot of `K` has non-zero length for the Weyl-invariant form of `G`. -/
theorem weylInvariantForm_cocharLatticeOf_ne_zero_of_coroot_lift (hT : IsMaxTorusIdeal k A I)
    (hKred : IsReductive k ((Spec ↧(A ⧸ IK)).asOver (Spec ↧k)))
    (hTK : IsMaxTorusIdeal k (A ⧸ IK) TK)
    (β : CharLattice k TK) (hβ : β ∈ rootSet TK hTK.isTorus)
    (cβ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hcβ : CocharFactorsThrough I cβ)
    (γβ : Cocharacter k ((Spec ↧(A ⧸ IK)).asOver (Spec ↧k))) (hγβ : CocharFactorsThrough TK γβ)
    (hγβeq : cocharLatticeOf TK γβ hγβ =
      (rootDatum TK hKred hTK (hasReflections TK hKred hTK)).coroot β)
    (hβlift : ∀ a, cocharAlg k cβ a = cocharAlg k γβ (Ideal.Quotient.mk IK a)) :
    weylInvariantForm hT (cocharToRat (cocharLatticeOf I cβ hcβ))
      (cocharToRat (cocharLatticeOf I cβ hcβ)) ≠ 0 := by
  have := finiteType_quotient (k := k) IK
  intro h0
  have hne : cocharToRat (cocharLatticeOf I cβ hcβ) = 0 := by
    by_contra h
    exact (weylInvariantForm_self_pos hT h).ne' h0
  have hz : cocharLatticeOf I cβ hcβ = 0 := by
    refine AddMonoidHom.ext fun x => ?_
    have := DFunLike.congr_fun hne x
    rw [cocharToRat_apply, AddMonoidHom.zero_apply] at this
    rw [AddMonoidHom.zero_apply]
    exact_mod_cast this
  have htriv : cβ = trivialCocharacter k _ :=
    cocharLatticeOf_injective I hT.isTorus hcβ (cocharFactorsThrough_trivialCocharacter I)
      (by rw [hz, cocharLatticeOf_trivialCocharacter])
  have hev : ∀ t : kˣ, cocharEval (k := k) γβ t = 1 := by
    intro t
    have h1 := cocharEval_eq_pointsPullHom_of_lift IK cβ γβ hβlift t
    rw [htriv, cocharEval_trivialCocharacter] at h1
    have h1' : pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) IK) k 1 =
        pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) IK) k (cocharEval (k := k) γβ t) := by
      rw [map_one]; exact h1
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact (congrArg (fun g => g.ofConv a) h1').symm
  have hz' := cocharLatticeOf_eq_zero_of_cocharEval TK γβ hγβ hev
  have hc0 : (weylRootDatum TK hKred hTK).coroot β = 0 := hγβeq.symm.trans hz'
  have h2 := (weylRootDatum TK hKred hTK).coroot_self hβ
  rw [hc0] at h2
  simp at h2

/-- **No coroot length ratio `3` in a simple subgroup of rank at least `3`** (see the module
docstring).  `K` is simple (`RootsIrreducible`) with `rank Y(T_K) ≥ 3`; `cβ`, `c` are cocharacters
of `G` realising the coroots `β^∨`, `η^∨` of `K`.  Then `B(c, c) ≠ 3 B(cβ, cβ)`. -/
theorem weylInvariantForm_coroot_lift_ne_three_mul (hT : IsMaxTorusIdeal k A I)
    (hKred : IsReductive k ((Spec ↧(A ⧸ IK)).asOver (Spec ↧k)))
    (hTK : IsMaxTorusIdeal k (A ⧸ IK) TK) (hle : I ≤ TK.comap (Ideal.Quotient.mk IK))
    (hirr : haveI := finiteType_quotient (k := k) IK; RootsIrreducible TK hKred hTK)
    (hrank : 3 ≤ Module.finrank ℤ (CocharLattice k TK))
    (β : CharLattice k TK) (hβ : β ∈ rootSet TK hTK.isTorus)
    (cβ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hcβ : CocharFactorsThrough I cβ)
    (γβ : Cocharacter k ((Spec ↧(A ⧸ IK)).asOver (Spec ↧k))) (hγβ : CocharFactorsThrough TK γβ)
    (hγβeq : cocharLatticeOf TK γβ hγβ =
      (rootDatum TK hKred hTK (hasReflections TK hKred hTK)).coroot β)
    (hβlift : ∀ a, cocharAlg k cβ a = cocharAlg k γβ (Ideal.Quotient.mk IK a))
    (η : CharLattice k TK) (hη : η ∈ rootSet TK hTK.isTorus)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (γ : Cocharacter k ((Spec ↧(A ⧸ IK)).asOver (Spec ↧k))) (hγ : CocharFactorsThrough TK γ)
    (hγeq : cocharLatticeOf TK γ hγ =
      (rootDatum TK hKred hTK (hasReflections TK hKred hTK)).coroot η)
    (hlift : ∀ a, cocharAlg k c a = cocharAlg k γ (Ideal.Quotient.mk IK a)) :
    weylInvariantForm hT (cocharToRat (cocharLatticeOf I c hc))
        (cocharToRat (cocharLatticeOf I c hc)) ≠
      3 * weylInvariantForm hT (cocharToRat (cocharLatticeOf I cβ hcβ))
        (cocharToRat (cocharLatticeOf I cβ hcβ)) := by
  intro h3
  have := finiteType_quotient (k := k) IK
  have := finite_weylGroup TK hTK.isTorus
  have := moduleFinite_charLattice TK hTK.isTorus
  have := free_charLattice TK hTK.isTorus
  have := moduleFinite_cocharLattice TK hTK.isTorus
  set D := weylRootDatum TK hKred hTK with hD
  set P := reductiveRootDatum TK hKred hTK with hP
  have := finite_rootSet_subtype TK hTK
  have := isReduced_reductiveRootDatum TK hKred hTK
  set Q := subgroupCorootForm IK TK hT hle with hQdef
  let φ : CocharLattice k TK →+ (CharLattice k TK →+ ℚ) :=
    AddMonoidHom.mk' cocharToRat fun a b => by ext; simp
  let ρ : rootSet TK hTK.isTorus → (CharLattice k TK →+ ℚ) →ₗ[ℚ] ℚ := fun i =>
    { toFun := fun v => v i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcompat := cocharToRat_cocharLatticeOf_eq_charRestrictRat (k := k) IK TK (I := I) hle
  have hinv : ∀ i j l,
      Q (φ (P.coroot (P.reflectionPerm i j))) (φ (P.coroot (P.reflectionPerm i l))) =
        Q (φ (P.coroot j)) (φ (P.coroot l)) :=
    subgroupCorootForm_reflectionPerm IK TK hT hKred hTK hle
  have hQ : Q.IsSymm := subgroupCorootForm_isSymm IK TK hT hle
  have hρ : ∀ i y, ρ i (φ y) = (P.toLinearMap (P.root i) y : ℚ) := fun _ _ => rfl
  have hirr' : ∀ W : Submodule ℚ (CharLattice k TK →+ ℚ),
      (∀ i, ∀ v ∈ W, v - ρ i v • φ (P.coroot i) ∈ W) → W ≠ ⊥ → W = ⊤ :=
    fun W hW hne => hirr.2 W (fun α hα v hv => hW ⟨α, hα⟩ v hv) hne
  have hβ0 := weylInvariantForm_cocharLatticeOf_ne_zero_of_coroot_lift IK TK hT hKred hTK β hβ cβ
    hcβ γβ hγβ hγβeq hβlift
  have eβ := hcompat cβ hcβ γβ hγβ hβlift
  rw [hγβeq] at eβ
  have eη := hcompat c hc γ hγ hlift
  rw [hγeq] at eη
  have hpos : 0 < Q (φ (P.coroot ⟨β, hβ⟩)) (φ (P.coroot ⟨β, hβ⟩)) := by
    change 0 < weylInvariantForm hT (charRestrictRat IK TK hle (cocharToRat (D.coroot β)))
      (charRestrictRat IK TK hle (cocharToRat (D.coroot β)))
    rw [hD, weylRootDatum, ← eβ]
    rcases eq_or_ne (cocharToRat (cocharLatticeOf I cβ hcβ)) 0 with h0 | h0
    · rw [h0] at hβ0; simp at hβ0
    · exact weylInvariantForm_self_pos hT h0
  have h3' : Q (φ (P.coroot ⟨η, hη⟩)) (φ (P.coroot ⟨η, hη⟩)) =
      3 * Q (φ (P.coroot ⟨β, hβ⟩)) (φ (P.coroot ⟨β, hβ⟩)) := by
    change weylInvariantForm hT (charRestrictRat IK TK hle (cocharToRat (D.coroot η)))
        (charRestrictRat IK TK hle (cocharToRat (D.coroot η))) =
      3 * weylInvariantForm hT (charRestrictRat IK TK hle (cocharToRat (D.coroot β)))
        (charRestrictRat IK TK hle (cocharToRat (D.coroot β)))
    rw [hD, weylRootDatum, ← eβ, ← eη]
    exact h3
  obtain ⟨a, b, hab⟩ := P.exists_span_eq_top_of_form_coroot_eq_three_mul φ ρ hρ Q hQ hinv hirr'
    ⟨β, hβ⟩ ⟨η, hη⟩ hpos h3'
  have h2 : Module.finrank ℤ (CocharLattice k TK) ≤ 2 :=
    finrank_addMonoidHom_int_le_two_of_span_eq_top (CharLattice k TK) hab
  omega

end GroupScheme
end AlgebraicGeometry
