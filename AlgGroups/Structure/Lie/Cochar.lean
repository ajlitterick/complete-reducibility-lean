import AlgGroups.Foundations.Lie.AdDiff
import AlgGroups.Structure.RootSubgroups.Product

/-!
# Differentials of cocharacters

For a cocharacter `γ` of `G = Spec A`, with comorphism `cocharBialgHom γ : A →ₐc[k] k[t, t⁻¹]`,
`cocharDer γ ∈ Lie G = PointDerivation k A` is the differential `dγ(1)`: the derivative at
`t = 1` composed with the comorphism.

## Main results

* `cocharDer_apply`, `cocharDer_apply_of_groupLike`: `dγ(1)(a) = Σₙ cₙ n` where
  `γ^*(a) = Σₙ cₙ tⁿ`; on a character `χ` of a torus `T` through which `γ` factors,
  `dγ(1)(χ) = ⟨χ, γ⟩` (`cocharDer_groupLike`, pairing of `cocharLatticeOf`).
* `cocharDer_mem_pointDerivationKill`: if `γ` factors through `Spec (A ⧸ I)`, `dγ(1)` kills `I`.
* `Ad_cocharEval_of_mem_pdWeightSpace`: `Ad(γ(s)) D = s ^ ⟨β, γ⟩ • D` for `D ∈ 𝔤_β`.
* `lie_cocharDer_of_mem_pdWeightSpace`: `⁅dγ(1), D⁆ = ⟨β, γ⟩ • D` for `D ∈ 𝔤_β`.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry

namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A]

variable (k) in
/-- The differential `dγ(1) ∈ Lie G` of a cocharacter `γ` of `G`: the derivative at `t = 1`
of the comorphism `A → k[t, t⁻¹]`. -/
noncomputable def cocharDer (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    PointDerivation k A :=
  PointDerivation.map (cocharBialgHom γ) ((PointDerivation.gmEquiv k).symm (1 : k))

omit [IsAlgClosed k] in
lemma gmDer_single (n : ℤ) (c : k) :
    ((PointDerivation.gmEquiv k).symm (1 : k) : PointDerivation k (GmHopf k))
      (AddMonoidAlgebra.single n c) = c * (n : k) := by
  change (AddMonoidAlgebra.single n c).coeff.sum (fun n c => c * ((n : k) * 1)) = _
  rw [show (AddMonoidAlgebra.single n c).coeff = Finsupp.single n c from rfl,
    Finsupp.sum_single_index (by ring)]
  ring

omit [IsAlgClosed k] in
lemma cocharDer_apply (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (a : A) :
    cocharDer k γ a =
      ((PointDerivation.gmEquiv k).symm (1 : k) : PointDerivation k (GmHopf k))
        (cocharAlg k γ a) := by
  change ((PointDerivation.gmEquiv k).symm (1 : k) : PointDerivation k (GmHopf k))
    (cocharBialgHom γ a) = _
  rw [← cocharBialgHom_toAlgHom]; rfl

omit [IsAlgClosed k] in
/-- **(i)** If `γ` factors through `Spec (A ⧸ I)`, then `dγ(1)` kills `I`, i.e. lies in `Lie` of
the subgroup. -/
theorem cocharDer_mem_pointDerivationKill (I : Ideal A)
    {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hγ : CocharFactorsThrough I γ) :
    cocharDer k γ ∈ pointDerivationKill (k := k) I := fun a ha => by
  rw [cocharDer_apply, hγ a ha, map_zero]

omit [IsAlgClosed k] in
/-- **(ii)** `dγ(1)` evaluates on a character `χ` of `T` to the pairing `⟨χ, γ⟩`
(`a ∈ A` any lift of `χ ∈ A ⧸ I`). -/
theorem cocharDer_groupLike (I : Ideal A) [I.IsHopfIdeal k]
    {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hγ : CocharFactorsThrough I γ)
    (x : GroupLike k (A ⧸ I)) (a : A) (ha : Ideal.Quotient.mk I a = x.val) :
    cocharDer k γ a = ((cocharLatticeOf I γ hγ (Additive.ofMul x) : ℤ) : k) := by
  rw [cocharDer_apply, ← cocharQuot_mk I γ hγ a, ha, cocharQuot_groupLike, gmDer_single, one_mul]

omit [IsAlgClosed k] in
lemma cocharEval_ofConv_eq_zero (I : Ideal A) {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (hγ : CocharFactorsThrough I γ) (s : kˣ) : ∀ a ∈ I, (cocharEval (k := k) γ s).ofConv a = 0 :=
  fun a ha => by rw [cocharEval_apply, hγ a ha, map_zero]

variable (I : Ideal A) [I.IsHopfIdeal k]

/-- **(iii)** `Ad(γ(s)) D = s ^ ⟨β, γ⟩ • D` for `D ∈ 𝔤_β`. -/
theorem Ad_cocharEval_of_mem_pdWeightSpace [Algebra.FiniteType k A] [_root_.IsReduced A]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hγ : CocharFactorsThrough I γ) (s : kˣ)
    {β : CharLattice k I} {D : PointDerivation k A} (hD : D ∈ pdWeightSpace I hT β) :
    Ad (cocharEval (k := k) γ s) D = (s : k) ^ (cocharLatticeOf I γ hγ β : ℤ) • D := by
  rw [Ad_of_mem_pdWeightSpace I hT _ (cocharEval_ofConv_eq_zero I hγ s) hD,
    torusPtChar_cocharEval I γ hγ]

section Lie

omit [IsAlgClosed k] in
/-- The unit `1 + ε` of the dual numbers. -/
noncomputable def dualUnit : (DualNumbers k)ˣ where
  val := 1 + TrivSqZeroExt.inr 1
  inv := 1 - TrivSqZeroExt.inr 1
  val_inv := by
    have he : (TrivSqZeroExt.inr 1 : DualNumbers k) * TrivSqZeroExt.inr 1 = 0 := by
      ext <;> simp
    linear_combination (-1 : DualNumbers k) * he
  inv_val := by
    have he : (TrivSqZeroExt.inr 1 : DualNumbers k) * TrivSqZeroExt.inr 1 = 0 := by
      ext <;> simp
    linear_combination (-1 : DualNumbers k) * he

omit [IsAlgClosed k] in
lemma dualUnit_zpow (n : ℤ) :
    (((dualUnit (k := k)) ^ n : (DualNumbers k)ˣ) : DualNumbers k) =
      1 + TrivSqZeroExt.inr (n : k) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    change _ * (1 + TrivSqZeroExt.inr 1) = _
    (ext <;> simp); ring
  | pred m ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    change _ * (1 - TrivSqZeroExt.inr 1) = _
    (ext <;> simp [sub_eq_add_neg]); ring

/-- Evaluation `t ↦ 1 + ε` of `k[t, t⁻¹]` in the dual numbers. -/
private noncomputable abbrev dualEval : GmHopf k →ₐ[k] DualNumbers k :=
  GmHopf.evalUnit k (dualUnit (k := k))

omit [IsAlgClosed k] in
private lemma dualEval_apply (f : GmHopf k) :
    dualEval f = TrivSqZeroExt.inl (Coalgebra.counit (R := k) f) +
      TrivSqZeroExt.inr (((PointDerivation.gmEquiv k).symm (1 : k) :
        PointDerivation k (GmHopf k)) f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, hf, hg]
    simp only [map_add, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]
    abel
  | single n c =>
    have hs : (AddMonoidAlgebra.single n c : GmHopf k) = c • LaurentPolynomial.T n := by
      change AddMonoidAlgebra.single n c = c • AddMonoidAlgebra.single n (1 : k)
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have h : dualEval (AddMonoidAlgebra.single n c : GmHopf k) =
        c • (1 + TrivSqZeroExt.inr (n : k)) := by
      rw [hs, map_smul, GmHopf.evalUnit_T, dualUnit_zpow]
    rw [h, gmDer_single, AddMonoidAlgebra.counit_single]
    ext <;> simp

variable [Algebra.FiniteType k A] [_root_.IsReduced A]

/-- **(iv)** `⁅dγ(1), D⁆ = ⟨β, γ⟩ • D` for `D ∈ 𝔤_β`: the differential of (iii) at `s = 1`. -/
theorem lie_cocharDer_of_mem_pdWeightSpace
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hγ : CocharFactorsThrough I γ)
    {β : CharLattice k I} {D : PointDerivation k A} (hD : D ∈ pdWeightSpace I hT β) :
    ⁅cocharDer k γ, D⁆ = ((cocharLatticeOf I γ hγ β : ℤ) : k) • D := by
  generalize hn : cocharLatticeOf I γ hγ β = n
  ext a
  set g : WithConv (A →ₐ[k] GmHopf k) := toConv (cocharAlg k γ)
  -- the generic point: `AdR g D a = (D a) tⁿ`
  have h1 : PointDerivation.AdR g D a = AddMonoidAlgebra.single n (D a) := by
    apply sub_eq_zero.mp
    apply eq_zero_of_forall_laurentEvalT_eq_zero
    intro s
    have h : laurentEvalT (k := k) k s (PointDerivation.AdR g D a) =
        Ad (cocharEval (k := k) γ s) D a := by
      rw [← PointDerivation.AdR_eq_Ad_apply]; rfl
    rw [map_sub, h, Ad_cocharEval_of_mem_pdWeightSpace I hT hγ s hD, hn, laurentEvalT_single]
    simp
  -- the point `1 + ε dγ(1)` of `G(k[ε])`
  have h2 : (dualEval (k := k)).comp (cocharAlg k γ) = (cocharDer k γ).toDualAlgHom := by
    apply AlgHom.ext; intro b
    change dualEval (cocharAlg k γ b) = _
    rw [dualEval_apply, ← cocharDer_apply]
    have hc : Coalgebra.counit (R := k) (cocharAlg k γ b) = Coalgebra.counit (R := k) b := by
      rw [← cocharBialgHom_toAlgHom]
      exact CoalgHomClass.counit_comp_apply (cocharBialgHom γ) b
    rw [hc]; rfl
  have h3 := PointDerivation.AdR_toDualAlgHom (cocharDer k γ) D a
  rw [← h2] at h3
  have h4 : PointDerivation.AdR (toConv ((dualEval (k := k)).comp (cocharAlg k γ))) D a =
      dualEval (PointDerivation.AdR g D a) := rfl
  rw [h4, h1, dualEval_apply, gmDer_single, AddMonoidAlgebra.counit_single] at h3
  have h5 := congrArg TrivSqZeroExt.snd h3
  simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] at h5
  change ⁅cocharDer k γ, D⁆ a = ((n : ℤ) : k) * D a
  rw [← h5]; ring

end Lie

end GroupScheme

end AlgebraicGeometry
