/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Tori.SolvableUnipotentPart

/-!
# Centralisers of diagonalisable subgroups of solvable groups

The surjection `C_B(D)° ↠ B / Z₀` for a diagonalisable subgroup `D` of a connected solvable group `B`, in every characteristic
(`surj_quotient_of_diagCentraliser_identityComponent`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Diagonalisable Closure of Commuting Semisimple Sets & Surjection `C_B(D)° ↠ B / Z₀` -/

section DiagCentralizerSurjection

open scoped commutatorElement

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **Zariski closure of a commuting semisimple subset is reduced diagonalisable**:
for any commuting set `S ⊆ G(k)` of semisimple elements in a finite-type affine algebraic group
`G = Spec A` over `k = k̄`, the Zariski closure `I_S := vanishingIdeal k A (Subgroup.closure S)`
is a radical Hopf ideal such that:
1. `A ⧸ I_S ≃ₐc[k] DiagHopf k M` for a finitely generated abelian group `M`;
2. every `k`-point `g ∈ G(k)` killing `I_S` is semisimple, and `S ⊆ {g | KillsIdeal k A I_S g}`;
3. a point `x ∈ G(k)` commutes with all `g` killing `I_S` iff `x` commutes with all `s ∈ S`. -/
theorem exists_diagHopf_of_comm_semisimple_set {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (S : Set (WithConv (A →ₐ[k] k)))
    (hcomm : ∀ g ∈ S, ∀ h ∈ S, g * h = h * g)
    (hss : ∀ g ∈ S, IsSemisimplePoint g) :
    let H := Subgroup.closure S
    let I := vanishingIdeal k A H
    I.IsHopfIdeal k ∧
    _root_.IsReduced (A ⧸ I) ∧
    (∃ (M : Type u) (_ : AddCommGroup M) (_ : AddGroup.FG M),
      Nonempty ((A ⧸ I) ≃ₐc[k] DiagHopf k M)) ∧
    (∀ s ∈ S, KillsIdeal k A I s) ∧
    (∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I g → IsSemisimplePoint g) ∧
    (∀ x : WithConv (A →ₐ[k] k),
      (∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I g → x * g = g * x) ↔
      (∀ s ∈ S, x * s = s * x)) := by
  classical
  intro H I
  have hH_comm : ∀ g ∈ H, ∀ h ∈ H, g * h = h * g := by
    intro g hg
    refine Subgroup.closure_induction
      (p := fun g _ => ∀ h ∈ H, g * h = h * g)
      (fun s hs h hh => by
        refine Subgroup.closure_induction
          (p := fun h _ => s * h = h * s)
          (fun t ht => hcomm s hs t ht)
          (by simp)
          (fun x y _ _ hx hy => by rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc])
          (fun x _ hx => by
            calc s * x⁻¹ = x⁻¹ * (x * s) * x⁻¹ := by group
              _ = x⁻¹ * (s * x) * x⁻¹ := by rw [hx]
              _ = x⁻¹ * s := by group)
          hh)
      (fun h _ => by simp)
      (fun x y _ _ hx hy h hh => by rw [mul_assoc, hy h hh, ← mul_assoc, hx h hh, mul_assoc])
      (fun x _ hx h hh => by
        calc x⁻¹ * h = x⁻¹ * (h * x) * x⁻¹ := by group
          _ = x⁻¹ * (x * h) * x⁻¹ := by rw [hx h hh]
          _ = h * x⁻¹ := by group)
      hg
  have hH_ss : ∀ g ∈ H, IsSemisimplePoint g := by
    intro g hg
    refine Subgroup.closure_induction
      (p := fun g _ => IsSemisimplePoint g)
      (fun s hs => hss s hs)
      isSemisimplePoint_one
      (fun x y hx hy hxs hys => isSemisimplePoint_mul_of_commute hxs hys (hH_comm x hx y hy))
      (fun x _ hxs => isSemisimplePoint_inv hxs)
      hg
  have hI_hopf : I.IsHopfIdeal k := isHopfIdeal_vanishingIdeal k A H
  have hI_red : _root_.IsReduced (A ⧸ I) := by
    rw [isReduced_iff]
    intro x ⟨r, hr⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hr
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro g hg
    have hgr : (g.ofConv a) ^ r = 0 := by rw [← map_pow]; exact hr g hg
    exact eq_zero_of_pow_eq_zero hgr
  -- Faithful finite-dimensional subcomodule `W` containing a generating set `T` of `A`.
  obtain ⟨T, hT⟩ := (inferInstance : Algebra.FiniteType k A).out
  obtain ⟨W, hWfin, hTW⟩ := (regularComodule k A).exists_fg_subcomodule_containing T
  have _ : FiniteDimensional k W.toSubmodule := hWfin
  have hfaith : Function.Injective W.toComodule.toAutHom := by
    intro g₁ g₂ h12
    have h1 : W.toComodule.toAutHom (g₁⁻¹ * g₂) = 1 := by
      rw [map_mul, map_inv, h12, inv_mul_cancel]
    exact eq_of_inv_mul_eq_one (eq_one_of_toAutHom_eq_one_on_generating hT W hTW h1)
  let SEnd : Set (Module.End k W.toSubmodule) :=
    { f | ∃ h ∈ H, f = (W.toComodule.toAutHom h).toLinearMap }
  have hSEnd_ss : ∀ f ∈ SEnd, f.IsSemisimple := by
    rintro _ ⟨h, hh, rfl⟩
    have h1 : IsSemisimpleElem (W.toComodule.toAutHom h) :=
      (isSemisimplePoint_iff_of_faithful W.toComodule hfaith h).mp (hH_ss h hh)
    exact h1
  have hSEnd_comm : ∀ f₁ ∈ SEnd, ∀ f₂ ∈ SEnd, Commute f₁ f₂ := by
    rintro _ ⟨h₁, hh₁, rfl⟩ _ ⟨h₂, hh₂, rfl⟩
    change (W.toComodule.toAutHom h₁).toLinearMap * (W.toComodule.toAutHom h₂).toLinearMap =
      (W.toComodule.toAutHom h₂).toLinearMap * (W.toComodule.toAutHom h₁).toLinearMap
    apply LinearMap.ext; intro v
    change W.toComodule.toAutHom h₁ (W.toComodule.toAutHom h₂ v) =
      W.toComodule.toAutHom h₂ (W.toComodule.toAutHom h₁ v)
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, hH_comm h₁ hh₁ h₂ hh₂]
  obtain ⟨b, hb⟩ := exists_simultaneous_eigenbasis_of_commute SEnd hSEnd_ss hSEnd_comm
  let n := Module.finrank k W.toSubmodule
  have hc_eval : ∀ (g : WithConv (A →ₐ[k] k)) (i j : Fin n),
      g.ofConv (W.toComodule.matrixCoeff b i j) =
        LinearMap.toMatrix b b (W.toComodule.toAutHom g).toLinearMap i j := by
    intro g i j
    rw [LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap, comodule_toAutHom_apply_basis W.toComodule b g j,
      map_sum, _root_.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro l _ hli; rw [map_smul, FunLike.coe_smul, Pi.smul_apply, b.repr_self,
        Finsupp.single_eq_of_ne hli.symm, smul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hoff_mem : ∀ i j : Fin n, i ≠ j → W.toComodule.matrixCoeff b i j ∈ I := by
    intro i j hij h hh
    rw [hc_eval h i j, LinearMap.toMatrix_apply]
    obtain ⟨c_eig, hc_eig⟩ := hb (W.toComodule.toAutHom h).toLinearMap ⟨h, hh, rfl⟩ j
    change b.repr ((W.toComodule.toAutHom h).toLinearMap (b j)) i = 0
    rw [hc_eig, map_smul, FunLike.coe_smul, Pi.smul_apply, b.repr_self]
    simp [hij.symm]
  have hdiag_of_kill : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I g →
      ∀ j : Fin n, W.toComodule.toAutHom g (b j) =
        (g.ofConv (W.toComodule.matrixCoeff b j j)) • b j := by
    intro g hg j
    rw [comodule_toAutHom_apply_basis W.toComodule b g j, Finset.sum_eq_single j]
    · intro i _ hij
      rw [hg _ (hoff_mem i j hij), zero_smul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hss_kill : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I g → IsSemisimplePoint g := by
    intro g hg
    rw [isSemisimplePoint_iff_of_faithful W.toComodule hfaith g]
    -- Diagonal linear map on basis `b` is semisimple.
    have hdiag := hdiag_of_kill g hg
    exact isSemisimple_of_eigenbasis b
      (fun j => g.ofConv (W.toComodule.matrixCoeff b j j)) hdiag
  have hcomm_kill : ∀ g₁ g₂ : WithConv (A →ₐ[k] k),
      KillsIdeal k A I g₁ → KillsIdeal k A I g₂ → g₁ * g₂ = g₂ * g₁ := by
    intro g₁ g₂ hg₁ hg₂
    apply hfaith
    apply LinearEquiv.toLinearMap_injective
    apply b.ext; intro j
    change W.toComodule.toAutHom (g₁ * g₂) (b j) = W.toComodule.toAutHom (g₂ * g₁) (b j)
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      hdiag_of_kill g₂ hg₂ j, map_smul, hdiag_of_kill g₁ hg₁ j,
      map_smul, hdiag_of_kill g₂ hg₂ j, smul_smul, smul_smul, mul_comm]
  have hQ_ft : Algebra.FiniteType k (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  let mkI : A →ₐc[k] (A ⧸ I) := Bialgebra.Quotient.mkBialgHom I
  have hQ_comm : ∀ x₁ x₂ : WithConv ((A ⧸ I) →ₐ[k] k), x₁ * x₂ = x₂ * x₁ := by
    intro x₁ x₂
    let g₁ : WithConv (A →ₐ[k] k) := WithConv.toConv (x₁.ofConv.comp mkI.toAlgHom)
    let g₂ : WithConv (A →ₐ[k] k) := WithConv.toConv (x₂.ofConv.comp mkI.toAlgHom)
    have hg₁ : KillsIdeal k A I g₁ := fun a ha => by
      change x₁.ofConv (Ideal.Quotient.mk I a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have hg₂ : KillsIdeal k A I g₂ := fun a ha => by
      change x₂.ofConv (Ideal.Quotient.mk I a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have h12 := hcomm_kill g₁ g₂ hg₁ hg₂
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hcomp : ∀ u v : WithConv ((A ⧸ I) →ₐ[k] k),
        (WithConv.toConv (u.ofConv.comp mkI.toAlgHom) * WithConv.toConv (v.ofConv.comp mkI.toAlgHom)).ofConv a =
          (u * v).ofConv (Ideal.Quotient.mk I a) := by
      intro u v
      have h1 := LinearMap.congr_fun mkI.map_comp_comul a
      simp only [LinearMap.comp_apply] at h1
      change (TensorProduct.map mkI.toLinearMap mkI.toLinearMap) (Coalgebra.comul (R := k) a) =
        Coalgebra.comul (R := k) (mkI a) at h1
      change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map (u.ofConv.comp mkI.toAlgHom)
        (v.ofConv.comp mkI.toAlgHom)) (Coalgebra.comul (R := k) a)) =
        (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map u.ofConv v.ofConv)
          (Coalgebra.comul (R := k) (mkI a)))
      rw [← h1]
      have h2 : (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
          TensorProduct.map (u.ofConv.comp mkI.toAlgHom).toLinearMap
            (v.ofConv.comp mkI.toAlgHom).toLinearMap =
          (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
            (TensorProduct.map u.ofConv.toLinearMap v.ofConv.toLinearMap ∘ₗ
              TensorProduct.map mkI.toLinearMap mkI.toLinearMap) := by
        apply TensorProduct.ext'; intro a₁ a₂; rfl
      exact LinearMap.congr_fun h2 (Coalgebra.comul (R := k) a)
    rw [← hcomp x₁ x₂, ← hcomp x₂ x₁]
    exact AlgHom.congr_fun (congrArg WithConv.ofConv h12) a
  have hQ_ss : ∀ x : WithConv ((A ⧸ I) →ₐ[k] k), IsSemisimplePoint x := by
    intro x
    let gx : WithConv (A →ₐ[k] k) := WithConv.toConv (x.ofConv.comp mkI.toAlgHom)
    have hgx : KillsIdeal k A I gx := fun a ha => by
      change x.ofConv (Ideal.Quotient.mk I a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have hgx_ss : IsSemisimplePoint gx := hss_kill gx hgx
    have hmap := (jordan_map_bialgHom mkI x).1
    have heq : WithConv.toConv (x.ofConv.comp mkI.toAlgHom) =
        WithConv.toConv ((jordanSemisimple x).ofConv.comp mkI.toAlgHom) := by
      calc WithConv.toConv (x.ofConv.comp mkI.toAlgHom) = gx := rfl
        _ = jordanSemisimple gx := hgx_ss
        _ = WithConv.toConv ((jordanSemisimple x).ofConv.comp mkI.toAlgHom) := hmap
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact AlgHom.congr_fun (congrArg WithConv.ofConv heq) a
  have hdiag := exists_diagHopf_bialgEquiv_of_comm_semisimple (k := k) (A := A ⧸ I) hQ_comm hQ_ss
  refine ⟨hI_hopf, hI_red, hdiag, fun s hs a ha => ha s (Subgroup.subset_closure hs), hss_kill, ?_⟩
  intro x
  constructor
  · intro hall s hs; exact hall s (fun a ha => ha s (Subgroup.subset_closure hs))
  · intro hScomm g hg
    have hHcomm : ∀ h ∈ H, x * h = h * x := by
      intro h hh
      refine Subgroup.closure_induction
        (p := fun h _ => x * h = h * x)
        (fun s hs => hScomm s hs)
        (by simp)
        (fun u v _ _ hu hv => by rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc])
        (fun u _ hu => by
          calc x * u⁻¹ = u⁻¹ * (u * x) * u⁻¹ := by group
            _ = u⁻¹ * (x * u) * u⁻¹ := by rw [hu]
            _ = u⁻¹ * x := by group)
        hh
    have hconj_eq : x * g * x⁻¹ = g := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      have hmem : conjAlgEquiv x a - a ∈ I := fun h hh => by
        rw [map_sub, sub_eq_zero]
        have h1 := AlgHom.congr_fun (comp_conjAlgEquiv h x) a
        change h.ofConv (conjAlgEquiv x a) = (x * h * x⁻¹).ofConv a at h1
        rw [h1, hHcomm h hh, mul_inv_cancel_right]
      have h0 := hg _ hmem
      rw [map_sub, sub_eq_zero] at h0
      have h1 := AlgHom.congr_fun (comp_conjAlgEquiv g x) a
      change g.ofConv (conjAlgEquiv x a) = (x * g * x⁻¹).ofConv a at h1
      rw [← h1]; exact h0
    calc x * g = (x * g * x⁻¹) * x := by group
      _ = g * x := by rw [hconj_eq]

omit [IsAlgClosed k] in
open Classical in
/-- **Idempotence & orthogonality of `diagConjCoeff`**:
`diagConjCoeff φ n (diagConjCoeff φ m a) = if m = n then diagConjCoeff φ m a else 0`. -/
lemma diagConjCoeff_comp {A M : Type u} [CommRing A] [HopfAlgebra k A] [AddCommGroup M]
    (φ : A →ₐc[k] AddMonoidAlgebra k M) (m n : M) (a : A) :
    diagConjCoeff φ n (diagConjCoeff φ m a) = if m = n then diagConjCoeff φ m a else 0 := by
  classical
  let R₁ := AddMonoidAlgebra A M
  let R₂ := AddMonoidAlgebra R₁ M
  let idA : WithConv (A →ₐ[k] A) := WithConv.toConv (AlgHom.id k A)
  let orbA : WithConv (A →ₐ[k] R₁) := diagOrbitHom A φ idA
  let τ₁ : R₁ →ₐ[k] R₂ := AddMonoidAlgebra.singleZeroAlgHom
  let τ₂ : R₁ →ₐ[k] R₂ := AddMonoidAlgebra.mapAlgHom M AddMonoidAlgebra.singleZeroAlgHom
  let mulTTG : Multiplicative M →* R₂ :=
    { toFun := fun q => AddMonoidAlgebra.single (Multiplicative.toAdd q)
        (AddMonoidAlgebra.single (Multiplicative.toAdd q) (1 : A))
      map_one' := by
        change AddMonoidAlgebra.single (0 : M) (AddMonoidAlgebra.single (0 : M) (1 : A)) = 1
        rw [← AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.one_def]
      map_mul' := fun m₁ m₂ => by
        change AddMonoidAlgebra.single (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂)
          (AddMonoidAlgebra.single (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂) (1 : A)) =
          AddMonoidAlgebra.single (Multiplicative.toAdd m₁)
            (AddMonoidAlgebra.single (Multiplicative.toAdd m₁) (1 : A)) *
          AddMonoidAlgebra.single (Multiplicative.toAdd m₂)
            (AddMonoidAlgebra.single (Multiplicative.toAdd m₂) (1 : A))
        rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul] }
  let mulTT : R₁ →ₐ[k] R₂ :=
    AddMonoidAlgebra.liftNCAlgHom (τ₁.comp AddMonoidAlgebra.singleZeroAlgHom) mulTTG (fun _ _ => Commute.all _ _)
  have hmulTT_single : ∀ (q : M) (x : A),
      mulTT (AddMonoidAlgebra.single q x) = AddMonoidAlgebra.single q (AddMonoidAlgebra.single q x) := by
    intro q x
    change AddMonoidAlgebra.liftNC (τ₁.comp AddMonoidAlgebra.singleZeroAlgHom).toRingHom mulTTG
      (AddMonoidAlgebra.single q x) = _
    rw [AddMonoidAlgebra.liftNC_single]
    change AddMonoidAlgebra.single (0 : M) (AddMonoidAlgebra.single (0 : M) x) *
      AddMonoidAlgebra.single q (AddMonoidAlgebra.single q (1 : A)) = _
    rw [AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.single_mul_single,
      zero_add, mul_one]
  have hmulTT_coeff : ∀ (f : R₁), ((mulTT f).coeff m).coeff n = if m = n then f.coeff m else 0 := by
    intro f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ =>
      rw [map_add]
      conv_lhs => rw [AddMonoidAlgebra.coeff_add, add_apply,
        AddMonoidAlgebra.coeff_add, add_apply]
      rw [h₁, h₂, AddMonoidAlgebra.coeff_add, add_apply]
      split_ifs <;> simp
    | single q x =>
      rw [hmulTT_single, AddMonoidAlgebra.coeff_single]
      by_cases hmq : m = q
      · subst hmq
        rw [Finsupp.single_eq_same, AddMonoidAlgebra.coeff_single]
        by_cases hmn : m = n
        · subst hmn; simp
        · rw [Finsupp.single_eq_of_ne (Ne.symm hmn), ite_eq_right (fun h => absurd h hmn)]
      · rw [Finsupp.single_eq_of_ne hmq, AddMonoidAlgebra.coeff_zero, zero_apply]
        split_ifs
        · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hmq]
        · rfl
  have hmul_c : convPost k A mulTT (diagCharT A φ) =
      convPost k A τ₂ (diagCharT A φ) * convPost k A τ₁ (diagCharT A φ) := by
    apply WithConv.ext; apply AlgHom.ext; intro x
    rw [convPost_ofConv_apply]
    change mulTT (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A) (φ x)) =
      (Algebra.TensorProduct.lmul' k (S := R₂)).toLinearMap
        (TensorProduct.map (convPost k A τ₂ (diagCharT A φ)).ofConv.toLinearMap
          (convPost k A τ₁ (diagCharT A φ)).ofConv.toLinearMap (Coalgebra.comul (R := k) x))
    have h2 : (convPost k A τ₂ (diagCharT A φ)).ofConv.toLinearMap =
        (τ₂.comp (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A))).toLinearMap ∘ₗ φ.toLinearMap := by
      apply LinearMap.ext; intro y
      rw [AlgHom.toLinearMap_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, convPost_ofConv_apply]
      rfl
    have h1 : (convPost k A τ₁ (diagCharT A φ)).ofConv.toLinearMap =
        (τ₁.comp (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A))).toLinearMap ∘ₗ φ.toLinearMap := by
      apply LinearMap.ext; intro y
      rw [AlgHom.toLinearMap_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, convPost_ofConv_apply]
      rfl
    rw [h2, h1, TensorProduct.map_comp, LinearMap.comp_apply]
    have hcom := LinearMap.congr_fun φ.map_comp_comul x
    simp only [LinearMap.comp_apply] at hcom
    rw [hcom]
    have hlin : (mulTT.comp (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A))).toLinearMap =
        (Algebra.TensorProduct.lmul' k (S := R₂)).toLinearMap ∘ₗ
          TensorProduct.map (τ₂.comp (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A))).toLinearMap
            (τ₁.comp (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A))).toLinearMap ∘ₗ
          Coalgebra.comul (R := k) := by
      apply LinearMap.ext; intro f
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add f₁ f₂ hf₁ hf₂ => simp only [map_add, hf₁, hf₂]
      | single q r =>
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply]
        have hq_eq : AddMonoidAlgebra.single q r = r • AddMonoidAlgebra.single q (1 : k) := by
          rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        have hq_comul : Coalgebra.comul (R := k) (AddMonoidAlgebra.single q r) =
            r • (AddMonoidAlgebra.single q (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single q (1 : k)) := by
          rw [hq_eq, map_smul, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
            Algebra.TensorProduct.one_def, TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply]
        rw [hq_comul, map_smul, map_smul, TensorProduct.map_tmul]
        simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, Algebra.TensorProduct.lmul'_apply_tmul, τ₁, τ₂]
        rw [AddMonoidAlgebra.mapAlgHom_single, hmulTT_single, AddMonoidAlgebra.mapAlgHom_single, map_one,
          AddMonoidAlgebra.mapAlgHom_single, AddMonoidAlgebra.singleZeroAlgHom_apply,
          AddMonoidAlgebra.singleZeroAlgHom_apply, AddMonoidAlgebra.single_mul_single, add_zero,
          AddMonoidAlgebra.single_mul_single, zero_add, mul_one,
          AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single, Algebra.smul_def, mul_one]
        rfl
    exact LinearMap.congr_fun hlin (φ x)
  have hτ₂_c : convPost k A τ₂ (diagCharT A φ) = diagCharT R₁ φ := by
    apply WithConv.ext; apply AlgHom.ext; intro x
    rw [convPost_ofConv_apply]
    change AddMonoidAlgebra.mapAlgHom M AddMonoidAlgebra.singleZeroAlgHom
        (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A) (φ x)) =
      AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k R₁) (φ x)
    have hcomp : (AddMonoidAlgebra.mapAlgHom M AddMonoidAlgebra.singleZeroAlgHom).comp
        (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A)) =
        AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k R₁) := by
      apply AddMonoidAlgebra.algHom_ext
      · intro q
        simp only [AlgHom.comp_apply, AddMonoidAlgebra.mapAlgHom_single, map_one]
      · exact Subsingleton.elim _ _
    exact AlgHom.congr_fun hcomp (φ x)
  have hmul_const : convPost k A mulTT (convPost k A AddMonoidAlgebra.singleZeroAlgHom idA) =
      convPost k A τ₁ (convPost k A AddMonoidAlgebra.singleZeroAlgHom idA) := by
    apply WithConv.ext; apply AlgHom.ext; intro x
    rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
    change mulTT (AddMonoidAlgebra.single (0 : M) x) =
      AddMonoidAlgebra.single (0 : M) (AddMonoidAlgebra.single (0 : M) x)
    exact hmulTT_single 0 x
  have horb_eq : diagOrbitHom R₁ φ orbA = convPost k A mulTT orbA := by
    dsimp only [orbA, diagOrbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hmul_c, hmul_const, hτ₂_c]
    rw [show convPost k A AddMonoidAlgebra.singleZeroAlgHom (diagCharT A φ) =
        convPost k A τ₁ (diagCharT A φ) from rfl]
    rw [show convPost k A AddMonoidAlgebra.singleZeroAlgHom (convPost k A AddMonoidAlgebra.singleZeroAlgHom idA) =
        convPost k A τ₁ (convPost k A AddMonoidAlgebra.singleZeroAlgHom idA) from rfl]
    group
  have hswap := congrArg (fun f : R₁ => f.coeff n) (diagOrbitHom_coeff R₁ φ orbA a m)
  rw [horb_eq, convPost_ofConv_apply] at hswap
  have hcoeff_mn : ((mulTT (orbA.ofConv a)).coeff m).coeff n =
      if m = n then (orbA.ofConv a).coeff m else 0 := hmulTT_coeff (orbA.ofConv a)
  rw [hcoeff_mn] at hswap
  have hrhs : (orbA.ofConv (diagConjCoeff φ m a)).coeff n = diagConjCoeff φ n (diagConjCoeff φ m a) := by
    rw [diagOrbitHom_coeff A φ idA (diagConjCoeff φ m a) n]; rfl
  rw [hrhs] at hswap
  have hlhs : (orbA.ofConv a).coeff m = diagConjCoeff φ m a := by
    rw [diagOrbitHom_coeff A φ idA a m]; rfl
  rw [hlhs] at hswap
  exact hswap.symm

omit [IsAlgClosed k] in
/-- Weight-`m` sum identity: `∑ m ∈ (diagUnivOrbit φ a).coeff.support, diagConjCoeff φ m a = a`. -/
lemma diagConjCoeff_sum {A M : Type u} [CommRing A] [HopfAlgebra k A] [AddCommGroup M]
    (φ : A →ₐc[k] AddMonoidAlgebra k M) (a : A) :
    ∑ m ∈ (diagUnivOrbit φ a).coeff.support, diagConjCoeff φ m a = a := by
  classical
  let ev1 : AddMonoidAlgebra A M →ₐ[k] A := AddMonoidAlgebra.liftNCAlgHom
    (AlgHom.id k A) (1 : Multiplicative M →* A) (fun _ _ => Commute.all _ _)
  have hev1_single : ∀ (q : M) (x : A), ev1 (AddMonoidAlgebra.single q x) = x := fun q x => by
    simp [ev1]
  have hev1_char : convPost k A ev1 (diagCharT A φ) = 1 := by
    apply WithConv.ext; apply AlgHom.ext; intro x
    rw [convPost_ofConv_apply]
    change ev1 (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A) (φ x)) =
      algebraMap k A (Coalgebra.counit (R := k) x)
    have hcomp : ev1.comp (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A)) =
        (Algebra.ofId k A).comp (Bialgebra.counitAlgHom k (AddMonoidAlgebra k M)) := by
      apply AddMonoidAlgebra.algHom_ext
      · intro q; simp [ev1, AddMonoidAlgebra.mapAlgHom_single]
      · exact Subsingleton.elim _ _
    rw [← AlgHom.comp_apply, hcomp, AlgHom.comp_apply]
    change algebraMap k A (Coalgebra.counit (R := k) (φ x)) =
      algebraMap k A (Coalgebra.counit (R := k) x)
    exact congrArg (algebraMap k A) (LinearMap.congr_fun φ.counit_comp x)
  have hev1_orb : convPost k A ev1 (diagOrbitHom A φ (WithConv.toConv (AlgHom.id k A))) =
      WithConv.toConv (AlgHom.id k A) := by
    dsimp only [diagOrbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [map_mul, map_mul, map_inv, hev1_char, inv_one, one_mul, mul_one]
    apply WithConv.ext; apply AlgHom.ext; intro x
    rw [convPost_ofConv_apply, convPost_ofConv_apply]
    exact hev1_single 0 x
  have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hev1_orb) a
  rw [convPost_ofConv_apply] at h1
  change ev1 (diagUnivOrbit φ a) = a at h1
  have has_sum : diagUnivOrbit φ a =
      ∑ m ∈ (diagUnivOrbit φ a).coeff.support, AddMonoidAlgebra.single m ((diagUnivOrbit φ a).coeff m) := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro q
    rw [AddMonoidAlgebra.coeff_sum]
    change (diagUnivOrbit φ a).coeff q = (∑ m ∈ (diagUnivOrbit φ a).coeff.support,
      Finsupp.single m ((diagUnivOrbit φ a).coeff m)) q
    rw [_root_.sum_apply]
    by_cases hq : q ∈ (diagUnivOrbit φ a).coeff.support
    · rw [Finset.sum_eq_single q]
      · simp
      · intro m _ hmq; simp [hmq]
      · intro h; exact absurd hq h
    · rw [Finsupp.notMem_support_iff.mp hq, Finset.sum_eq_zero]
      intro m hm
      have hmq : m ≠ q := fun h => hq (h ▸ hm)
      simp [hmq]
  conv_rhs => rw [← h1, has_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hev1_single]; rfl

/-- Weight-`m` projection on `PointDerivation k A` for a diagonalisable subgroup `φ : A →ₐc[k] k[M]`. -/
noncomputable def pdDiagWeightProj {A M : Type u} [CommRing A] [HopfAlgebra k A] [AddCommGroup M]
    (φ : A →ₐc[k] AddMonoidAlgebra k M) (m : M) :
    PointDerivation k A →ₗ[k] PointDerivation k A where
  toFun D :=
    { toLinearMap := D.toLinearMap ∘ₗ diagConjCoeff φ m
      leibniz := fun a b => by
        classical
        change D ((diagUnivOrbit φ (a * b)).coeff m) = _
        rw [map_mul, AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, map_sum]
        have hterm : ∀ m₁ : M, D (((diagUnivOrbit φ a).coeff m₁) * ((diagUnivOrbit φ b).coeff (-m₁ + m))) =
            (if m₁ = 0 then Coalgebra.counit (R := k) a * D (diagConjCoeff φ m b) else 0) +
            (if m₁ = m then D (diagConjCoeff φ m a) * Coalgebra.counit (R := k) b else 0) := by
          intro m₁
          rw [D.apply_mul]
          change Coalgebra.counit (R := k) (diagConjCoeff φ m₁ a) * D (diagConjCoeff φ (-m₁ + m) b) +
              D (diagConjCoeff φ m₁ a) * Coalgebra.counit (R := k) (diagConjCoeff φ (-m₁ + m) b) = _
          rw [counit_diagConjCoeff, counit_diagConjCoeff]
          have hneg : (-m₁ + m = 0) ↔ (m₁ = m) :=
            ⟨fun h => neg_add_eq_zero.mp h, fun h => h ▸ neg_add_cancel m₁⟩
          congr 1
          · split_ifs with h0
            · subst h0; simp
            · simp
          · by_cases h2 : m₁ = m
            · subst h2; simp
            · simp [h2, hneg]
        let S := insert (0 : M) (insert m (diagUnivOrbit φ a).coeff.support)
        have hsub : (diagUnivOrbit φ a).coeff.support ⊆ S := fun x hx =>
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
        rw [Finset.sum_subset hsub (fun x _ hnot => by
          rw [Finsupp.notMem_support_iff.mp hnot, zero_mul, map_zero])]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single 0]
          · simp only [↓reduceIte]; rfl
          · intro x _ hx; simp [hx]
          · intro hnot; exact absurd (Finset.mem_insert_self 0 _) hnot
        · rw [Finset.sum_eq_single m]
          · simp only [↓reduceIte]; rfl
          · intro x _ hx; simp [hx]
          · intro hnot; exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_self m _)) hnot }
  map_add' _ _ := by ext a; rfl
  map_smul' _ _ := by ext a; rfl

omit [IsAlgClosed k] in
lemma pdDiagWeightProj_apply {A M : Type u} [CommRing A] [HopfAlgebra k A] [AddCommGroup M]
    (φ : A →ₐc[k] AddMonoidAlgebra k M) (m : M) (D : PointDerivation k A) (a : A) :
    pdDiagWeightProj φ m D a = D (diagConjCoeff φ m a) := rfl

omit [IsAlgClosed k] in
lemma pdDiagWeightProj_zero_mem_kill {A M : Type u} [CommRing A] [HopfAlgebra k A] [AddCommGroup M]
    (φ : A →ₐc[k] AddMonoidAlgebra k M) (D : PointDerivation k A) :
    pdDiagWeightProj φ 0 D ∈ pointDerivationKill (k := k) (diagCentraliserIdeal k A φ) := by
  intro x hx
  rw [diagCentraliserIdeal] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, m, hm, rfl⟩
    rw [pdDiagWeightProj_apply, diagConjCoeff_comp, ite_eq_right (fun h => absurd h hm), map_zero]
  · exact map_zero _
  · intro u v _ _ hu hv; rw [map_add, hu, hv, add_zero]
  · intro r u _ hu
    rw [smul_eq_mul, (pdDiagWeightProj φ 0 D).apply_mul, hu, mul_zero, zero_add]
    -- Also `diagConjCoeff φ m a` has counit `0` for `m ≠ 0`, so every `x ∈ diagCentraliserIdeal` has counit `0`.
    have hkill_counit : ∀ y ∈ diagCentraliserIdeal k A φ, Coalgebra.counit (R := k) y = 0 :=
      fun y hy => Submodule.IsCoideal.counit_eq_zero (I := (diagCentraliserIdeal k A φ).restrictScalars k) hy
    rw [hkill_counit u ‹_›, mul_zero]

omit [IsAlgClosed k] in
lemma exists_finset_pdDiagWeightProj_eq_zero {A M : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [AddCommGroup M] (φ : A →ₐc[k] AddMonoidAlgebra k M) :
    ∃ S : Finset M, ∀ (D : PointDerivation k A) (m : M), m ∉ S → pdDiagWeightProj φ m D = 0 := by
  classical
  obtain ⟨T, hT⟩ := (inferInstance : Algebra.FiniteType k A).out
  refine ⟨T.biUnion fun a => (diagUnivOrbit φ a).coeff.support, ?_⟩
  intro D m hm
  have hzero : ∀ a ∈ Algebra.adjoin k (T : Set A), pdDiagWeightProj φ m D a = 0 := by
    intro a ha
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · intro x hx
      have hx_not : m ∉ (diagUnivOrbit φ x).coeff.support := fun h =>
        hm (Finset.mem_biUnion.mpr ⟨x, hx, h⟩)
      rw [pdDiagWeightProj_apply]
      change D ((diagUnivOrbit φ x).coeff m) = 0
      rw [Finsupp.notMem_support_iff.mp hx_not, map_zero]
    · intro r; exact (pdDiagWeightProj φ m D).apply_algebraMap r
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro x y _ _ hx hy; rw [(pdDiagWeightProj φ m D).apply_mul, hx, hy, mul_zero, zero_mul, add_zero]
  ext a; exact hzero a (hT.symm ▸ Algebra.mem_top)

omit [IsAlgClosed k] in
lemma pdDiagWeightProj_sum {A M : Type u} [CommRing A] [HopfAlgebra k A] [AddCommGroup M]
    (φ : A →ₐc[k] AddMonoidAlgebra k M) {S : Finset M}
    (hS : ∀ (D : PointDerivation k A) (m : M), m ∉ S → pdDiagWeightProj φ m D = 0)
    (D : PointDerivation k A) :
    ∑ m ∈ S, pdDiagWeightProj φ m D = D := by
  classical
  ext a
  have hsum_apply : ∀ (T : Finset M) (f : M → PointDerivation k A),
      (∑ m ∈ T, f m) a = ∑ m ∈ T, f m a := by
    intro T f
    induction T using Finset.cons_induction with
    | empty => simp
    | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg (f x a + ·) ih
  rw [hsum_apply]
  let supp := (diagUnivOrbit φ a).coeff.support
  have h1 : ∑ m ∈ S, pdDiagWeightProj φ m D a = ∑ m ∈ S ∪ supp, pdDiagWeightProj φ m D a := by
    refine Finset.sum_subset Finset.subset_union_left fun m _ hnot => ?_
    rw [hS D m hnot]; rfl
  have h2 : ∑ m ∈ supp, pdDiagWeightProj φ m D a = ∑ m ∈ S ∪ supp, pdDiagWeightProj φ m D a := by
    refine Finset.sum_subset Finset.subset_union_right fun m _ hnot => ?_
    rw [pdDiagWeightProj_apply]
    change D ((diagUnivOrbit φ a).coeff m) = 0
    rw [Finsupp.notMem_support_iff.mp hnot, map_zero]
  rw [h1, ← h2]
  simp_rw [pdDiagWeightProj_apply]
  rw [← map_sum, diagConjCoeff_sum]

/-- **Characteristic-free Lie algebra decomposition `Lie(B) = Lie(C_B(D)) + Lie(Z₀)`**:
if `B = Spec A` is reduced of finite type over `k = k̄`, `Z₀ = Spec (A ⧸ I_Z)` is a reduced
closed subgroup containing `[B(k), B(k)]`, and `D = Spec (A ⧸ I_D)` is a reduced diagonalisable
closed subgroup (`(A ⧸ I_D) ≃ₐc[k] DiagHopf k M`), then:
1. every nonzero `D`-weight projection `pdDiagWeightProj φ m X` (`m ≠ 0`) kills `I_Z`;
2. `pointDerivationKill (centraliserIdeal k A I_D) ⊔ pointDerivationKill I_Z = ⊤`. -/
theorem pointDerivation_sup_diagCentraliser_eq_top {A M : Type u} [CommRing A] [_root_.IsReduced A]
    [HopfAlgebra k A] [Algebra.FiniteType k A] [AddCommGroup M]
    (I_Z : Ideal A) [I_Z.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I_Z)]
    (hcomm_Z : ∀ g₁ g₂ : WithConv (A →ₐ[k] k), KillsIdeal k A I_Z ⁅g₁, g₂⁆)
    (I_D : Ideal A) [I_D.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I_D)]
    (eD : (A ⧸ I_D) ≃ₐc[k] DiagHopf k M) :
    pointDerivationKill (k := k) (centraliserIdeal k A I_D) ⊔ pointDerivationKill (k := k) I_Z = ⊤ := by
  classical
  let φ : A →ₐc[k] AddMonoidAlgebra k M := eD.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_D)
  rw [centraliserIdeal_eq_diagCentraliserIdeal I_D eD]
  have hred_M : _root_.IsReduced (DiagHopf k M) := by
    rw [isReduced_iff]
    intro x ⟨r, hr⟩
    have h1 : (eD.symm x) ^ r = 0 := by rw [← map_pow, hr, map_zero]
    have h2 : eD.symm x = 0 := IsReduced.eq_zero _ ⟨r, h1⟩
    simpa using congrArg eD h2
  have hft_M : Algebra.FiniteType k (DiagHopf k M) :=
    Algebra.FiniteType.of_surjective (eD.toAlgEquiv.toAlgHom.comp (Ideal.Quotient.mkₐ k I_D))
      (eD.surjective.comp Ideal.Quotient.mk_surjective)
  -- Universal commutator `comm_univ := u_D * u_G * u_D⁻¹ * u_G⁻¹` in `G(A[M])` kills `I_Z`.
  let R := AddMonoidAlgebra A M
  let u_D : WithConv (A →ₐ[k] R) := diagCharT A φ
  let u_G : WithConv (A →ₐ[k] R) := convPost k A AddMonoidAlgebra.singleZeroAlgHom (WithConv.toConv (AlgHom.id k A))
  let comm_univ : WithConv (A →ₐ[k] R) := u_D * u_G * u_D⁻¹ * u_G⁻¹
  have hcomm_kills_IZ : ∀ a ∈ I_Z, comm_univ.ofConv a = 0 := by
    intro a ha
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
    change (comm_univ.ofConv a).coeff m = 0
    -- Use Nullstellensatz on `A`: check `g ((comm_univ.ofConv a).coeff m) = 0` for all `g : A →ₐ[k] k`.
    suffices hnil : IsNilpotent ((comm_univ.ofConv a).coeff m) from IsReduced.eq_zero _ hnil
    refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun g => ?_
    -- For fixed `g : A →ₐ[k] k`, `mapAlgHom M g (comm_univ.ofConv a) ∈ DiagHopf k M` vanishes at all `d : DiagHopf k M →ₐ[k] k`.
    let evalG : R →ₐ[k] DiagHopf k M := AddMonoidAlgebra.mapAlgHom M g
    have hevalG_nil : IsNilpotent (evalG (comm_univ.ofConv a)) := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun d => ?_
      let d_pt : WithConv (A →ₐ[k] k) := WithConv.toConv (d.comp φ.toAlgHom)
      let g_pt : WithConv (A →ₐ[k] k) := WithConv.toConv g
      let θ : R →ₐ[k] k := d.comp evalG
      have hθ_uD : convPost k A θ u_D = d_pt := by
        apply WithConv.ext; apply AlgHom.ext; intro x
        rw [convPost_ofConv_apply]
        change d (AddMonoidAlgebra.mapAlgHom M g (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A) (φ x))) = d (φ x)
        have hcomp : (AddMonoidAlgebra.mapAlgHom M g).comp (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A)) =
            AlgHom.id k (DiagHopf k M) := by
          apply AddMonoidAlgebra.algHom_ext
          · intro q; simp [AddMonoidAlgebra.mapAlgHom_single]
          · exact Subsingleton.elim _ _
        change d (((AddMonoidAlgebra.mapAlgHom M g).comp (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A))) (φ x)) =
          d (φ x)
        rw [hcomp]; rfl
      have hθ_uG : convPost k A θ u_G = g_pt := by
        apply WithConv.ext; apply AlgHom.ext; intro x
        rw [convPost_ofConv_apply, convPost_ofConv_apply]
        change d (AddMonoidAlgebra.mapAlgHom M g (AddMonoidAlgebra.single (0 : M) x)) = g x
        rw [AddMonoidAlgebra.mapAlgHom_single]
        change d (algebraMap k (DiagHopf k M) (g x)) = g x
        exact AlgHom.commutes d (g x)
      have hθ_comm : convPost k A θ comm_univ = ⁅d_pt, g_pt⁆ := by
        dsimp only [comm_univ]
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, hθ_uD, hθ_uG]; rfl
      have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hθ_comm) a
      rw [convPost_ofConv_apply] at h1
      change d (evalG (comm_univ.ofConv a)) = ⁅d_pt, g_pt⁆.ofConv a at h1
      rw [h1]
      exact hcomm_Z d_pt g_pt a ha
    have hevalG_zero : evalG (comm_univ.ofConv a) = 0 := IsReduced.eq_zero _ hevalG_nil
    have hm_zero := congrArg (fun f : DiagHopf k M => f.coeff m) hevalG_zero
    rw [AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_mapAlgHom] at hm_zero
    exact hm_zero
  -- Also at counit `ε : A →ₐ[k] k`, `comm_univ` evaluates to `1`.
  have hcomm_counit : ∀ (x : A) (m : M),
      Coalgebra.counit (R := k) ((comm_univ.ofConv x).coeff m) =
        if m = 0 then Coalgebra.counit (R := k) x else 0 := by
    intro x m
    let evEps : R →ₐ[k] DiagHopf k M := AddMonoidAlgebra.mapAlgHom M (Bialgebra.counitAlgHom k A)
    have hevEps_uG : convPost k A evEps u_G = 1 := by
      apply WithConv.ext; apply AlgHom.ext; intro y
      rw [convPost_ofConv_apply, convPost_ofConv_apply]
      change AddMonoidAlgebra.mapAlgHom M (Bialgebra.counitAlgHom k A) (AddMonoidAlgebra.single (0 : M) y) =
        algebraMap k (DiagHopf k M) (Coalgebra.counit (R := k) y)
      rw [AddMonoidAlgebra.mapAlgHom_single]
      rfl
    have hevEps_comm : convPost k A evEps comm_univ = 1 := by
      dsimp only [comm_univ]
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hevEps_uG, inv_one, mul_one, mul_one, mul_inv_cancel]
    have h1 := congrArg (fun f : DiagHopf k M => f.coeff m)
      (AlgHom.congr_fun (congrArg WithConv.ofConv hevEps_comm) x)
    rw [convPost_ofConv_apply, AddMonoidAlgebra.coeff_mapAlgHom] at h1
    change Coalgebra.counit (R := k) ((comm_univ.ofConv x).coeff m) =
      (AddMonoidAlgebra.single (0 : M) (Coalgebra.counit (R := k) x)).coeff m at h1
    rw [h1, AddMonoidAlgebra.coeff_single]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [Finsupp.single_eq_of_ne hm, ite_eq_right (fun h => absurd h hm)]
  -- Polymorphic convolution factorisation for any commutative `k`-algebra `T` and `f : A →ₐ[k] T`:
  have horb_split_gen : ∀ (T : Type u) [CommRing T] [Algebra k T] (f : A →ₐ[k] T) (a : A),
      (diagOrbitHom T φ (WithConv.toConv f)).ofConv a =
        (Algebra.TensorProduct.lmul' k (S := AddMonoidAlgebra T M))
          ((Algebra.TensorProduct.map
            ((AddMonoidAlgebra.mapAlgHom M f).comp comm_univ.ofConv)
            ((AddMonoidAlgebra.mapAlgHom M f).comp u_G.ofConv))
            (Coalgebra.comul (R := k) a)) := by
    intro T _ _ f a
    let mapF : AddMonoidAlgebra A M →ₐ[k] AddMonoidAlgebra T M := AddMonoidAlgebra.mapAlgHom M f
    let pushF := convPost (T₁ := AddMonoidAlgebra A M) (T₂ := AddMonoidAlgebra T M) k A mapF
    have hfactor : diagOrbitHom A φ (WithConv.toConv (AlgHom.id k A)) = comm_univ * u_G := by
      dsimp only [diagOrbitHom, comm_univ, u_D, u_G, MonoidHom.coe_mk, OneHom.coe_mk]
      group
    have hpush := congrArg pushF hfactor
    rw [map_mul] at hpush
    have heq : diagOrbitHom T φ (WithConv.toConv f) = pushF comm_univ * pushF u_G := by
      rw [← hpush]
      dsimp only [diagOrbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [map_mul, map_mul, map_inv]
      have hD : pushF (diagCharT A φ) = diagCharT T φ := by
        apply WithConv.ext; apply AlgHom.ext; intro y
        dsimp only [pushF]
        rw [convPost_ofConv_apply]
        change AddMonoidAlgebra.mapAlgHom M f
            (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A) (φ y)) =
          AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k T) (φ y)
        have hcomp : (AddMonoidAlgebra.mapAlgHom M f).comp
            (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A)) =
            AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k T) := by
          apply AddMonoidAlgebra.algHom_ext
          · intro q; simp [AddMonoidAlgebra.mapAlgHom_single]
          · exact Subsingleton.elim _ _
        exact AlgHom.congr_fun hcomp (φ y)
      have hG : pushF (convPost k A AddMonoidAlgebra.singleZeroAlgHom (WithConv.toConv (AlgHom.id k A))) =
          convPost k A AddMonoidAlgebra.singleZeroAlgHom (WithConv.toConv f) := by
        apply WithConv.ext; apply AlgHom.ext; intro y
        dsimp only [pushF]
        rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
        change AddMonoidAlgebra.mapAlgHom M f (AddMonoidAlgebra.single (0 : M) y) =
          AddMonoidAlgebra.single (0 : M) (f y)
        rw [AddMonoidAlgebra.mapAlgHom_single]
      rw [hD, hG]
    rw [heq]
    have h1 : (pushF comm_univ).ofConv = (AddMonoidAlgebra.mapAlgHom M f).comp comm_univ.ofConv := by
      apply AlgHom.ext; intro y; exact convPost_ofConv_apply k mapF comm_univ y
    have h2 : (pushF u_G).ofConv = (AddMonoidAlgebra.mapAlgHom M f).comp u_G.ofConv := by
      apply AlgHom.ext; intro y; exact convPost_ofConv_apply k mapF u_G y
    change (Algebra.TensorProduct.lmul' k (S := AddMonoidAlgebra T M))
      ((Algebra.TensorProduct.map (pushF comm_univ).ofConv (pushF u_G).ofConv)
        (Coalgebra.comul (R := k) a)) = _
    rw [h1, h2]
  -- Now prove: for every `X : PointDerivation k A` and every `m ≠ 0`, `pdDiagWeightProj φ m X ∈ pointDerivationKill I_Z`.
  have hnonzero_kills_IZ : ∀ (X : PointDerivation k A) (m : M), m ≠ 0 →
      pdDiagWeightProj φ m X ∈ pointDerivationKill (k := k) I_Z := by
    intro X m hm a ha
    rw [pdDiagWeightProj_apply]
    let α_alg : A →ₐ[k] AddMonoidAlgebra (DualNumber k) M :=
      (AddMonoidAlgebra.mapAlgHom M X.toDualAlgHom).comp comm_univ.ofConv
    let β_alg : A →ₐ[k] AddMonoidAlgebra (DualNumber k) M :=
      (AddMonoidAlgebra.mapAlgHom M X.toDualAlgHom).comp u_G.ofConv
    -- Extract the `.snd` of the `m`-coefficient of `(diagOrbitHom (DualNumber k) φ X.toDualAlgHom).ofConv a`:
    have hlhs : TrivSqZeroExt.snd (((diagOrbitHom (DualNumber k) φ (WithConv.toConv X.toDualAlgHom)).ofConv a).coeff m) =
        X (diagConjCoeff φ m a) := by
      rw [diagOrbitHom_coeff (DualNumber k) φ (WithConv.toConv X.toDualAlgHom) a m]
      exact X.toDualAlgHom_snd (diagConjCoeff φ m a)
    rw [← hlhs, horb_split_gen (DualNumber k) X.toDualAlgHom a]
    -- Define `L_m : A ⊗[k] A →ₗ[k] k`, `x ⊗ₜ y ↦ snd ((α_alg x * β_alg y).coeff m)`.
    let coeffM : AddMonoidAlgebra (DualNumber k) M →ₗ[k] DualNumber k :=
      { toFun := fun f => f.coeff m
        map_add' := fun f₁ f₂ => DFunLike.congr_fun (AddMonoidAlgebra.coeff_add f₁ f₂) m
        map_smul' := fun r f => DFunLike.congr_fun (AddMonoidAlgebra.coeff_smul r f) m }
    let Lm : TensorProduct k A A →ₗ[k] k :=
      (TrivSqZeroExt.sndHom k k) ∘ₗ coeffM ∘ₗ
        (Algebra.TensorProduct.lmul' k (S := AddMonoidAlgebra (DualNumber k) M)).toLinearMap ∘ₗ
        TensorProduct.map α_alg.toLinearMap β_alg.toLinearMap
    change Lm (Coalgebra.comul (R := k) a) = 0
    -- Show `Lm (x ⊗ₜ y) = X ((comm_univ.ofConv x).coeff m) * Coalgebra.counit y`.
    let fm : A →ₗ[k] k :=
      { toFun := fun x => X ((comm_univ.ofConv x).coeff m)
        map_add' := fun x₁ x₂ => by
          rw [map_add, AddMonoidAlgebra.coeff_add, add_apply, map_add]
        map_smul' := fun r x => by
          rw [map_smul, AddMonoidAlgebra.coeff_smul, smul_apply, map_smul]; rfl }
    have hLm_eq : Lm = (Algebra.TensorProduct.lmul' k (S := k)).toLinearMap ∘ₗ
        TensorProduct.map fm (Coalgebra.counit (R := k) (A := A)) := by
      apply TensorProduct.ext'; intro x y
      simp only [Lm, LinearMap.comp_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
        Algebra.TensorProduct.lmul'_apply_tmul, coeffM, TrivSqZeroExt.sndHom_apply]
      have hβy : β_alg y = AddMonoidAlgebra.single (0 : M) (X.toDualAlgHom y) := by
        dsimp only [β_alg, u_G]
        rw [AlgHom.comp_apply, convPost_ofConv_apply]
        change AddMonoidAlgebra.mapAlgHom M X.toDualAlgHom (AddMonoidAlgebra.single (0 : M) y) = _
        rw [AddMonoidAlgebra.mapAlgHom_single]
      have hαx_coeff : (α_alg x).coeff m = X.toDualAlgHom ((comm_univ.ofConv x).coeff m) := by
        dsimp only [α_alg]
        rw [AlgHom.comp_apply]
        exact AddMonoidAlgebra.coeff_mapAlgHom X.toDualAlgHom (comm_univ.ofConv x) m
      rw [hβy]
      have hmul_single : (α_alg x * AddMonoidAlgebra.single (0 : M) (X.toDualAlgHom y)).coeff m =
          (α_alg x).coeff m * X.toDualAlgHom y := by
        rw [AddMonoidAlgebra.coeff_mul_apply_right, Finsupp.sum]
        rw [Finset.sum_eq_single (0 : M)]
        · rw [neg_zero, add_zero, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
        · intro q hq hq0
          simp [AddMonoidAlgebra.coeff_single, hq0]
        · intro hnot
          have h0 : (AddMonoidAlgebra.single (0 : M) (X.toDualAlgHom y)).coeff 0 = 0 :=
            Finsupp.notMem_support_iff.mp hnot
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h0
          simp [h0]
      change TrivSqZeroExt.snd ((α_alg x * AddMonoidAlgebra.single (0 : M) (X.toDualAlgHom y)).coeff m) = _
      rw [hmul_single, hαx_coeff, TrivSqZeroExt.snd_mul, X.toDualAlgHom_fst, X.toDualAlgHom_snd,
        X.toDualAlgHom_fst, X.toDualAlgHom_snd, hcomm_counit x m, ite_eq_right (fun h => absurd h hm)]
      simp [fm]
    -- Both `fm` and `counit` vanish on `I_Z`, so `Lm` factors through `map mkQ mkQ`.
    have hfm_kill : I_Z.restrictScalars k ≤ LinearMap.ker fm := fun x hx => by
      rw [LinearMap.mem_ker]
      change X ((comm_univ.ofConv x).coeff m) = 0
      rw [hcomm_kills_IZ x hx, AddMonoidAlgebra.coeff_zero, zero_apply, map_zero]
    have hε_kill : I_Z.restrictScalars k ≤ LinearMap.ker (Coalgebra.counit (R := k) (A := A)) := fun x hx =>
      Submodule.IsCoideal.counit_eq_zero (I := I_Z.restrictScalars k) hx
    let fmQ : (A ⧸ I_Z.restrictScalars k) →ₗ[k] k := (I_Z.restrictScalars k).liftQ fm hfm_kill
    let εQ : (A ⧸ I_Z.restrictScalars k) →ₗ[k] k :=
      (I_Z.restrictScalars k).liftQ (Coalgebra.counit (R := k) (A := A)) hε_kill
    have hLm_fact : Lm = (Algebra.TensorProduct.lmul' k (S := k)).toLinearMap ∘ₗ
        TensorProduct.map fmQ εQ ∘ₗ
        TensorProduct.map (I_Z.restrictScalars k).mkQ (I_Z.restrictScalars k).mkQ := by
      rw [hLm_eq]; apply TensorProduct.ext'; intro x y; rfl
    rw [hLm_fact, LinearMap.comp_apply, LinearMap.comp_apply]
    have hco : (TensorProduct.map (I_Z.restrictScalars k).mkQ (I_Z.restrictScalars k).mkQ)
        (Coalgebra.comul (R := k) a) = 0 :=
      Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := I_Z.restrictScalars k) ha
    rw [hco, map_zero, map_zero]
  -- Conclude `pointDerivationKill (diagCentraliserIdeal k A φ) ⊔ pointDerivationKill I_Z = ⊤`.
  rw [eq_top_iff]
  intro X _
  obtain ⟨S, hS⟩ := exists_finset_pdDiagWeightProj_eq_zero (k := k) φ
  let S' := insert (0 : M) S
  have hS' : ∀ (D : PointDerivation k A) (m : M), m ∉ S' → pdDiagWeightProj φ m D = 0 :=
    fun D m hm => hS D m (fun h => hm (Finset.mem_insert_of_mem h))
  have hsum := pdDiagWeightProj_sum φ hS' X
  have hsplit : X = pdDiagWeightProj φ 0 X + ∑ m ∈ S'.erase 0, pdDiagWeightProj φ m X := by
    conv_lhs => rw [← hsum]
    exact (Finset.add_sum_erase S' (fun m => pdDiagWeightProj φ m X) (Finset.mem_insert_self 0 S)).symm
  rw [hsplit]
  refine Submodule.add_mem_sup (pdDiagWeightProj_zero_mem_kill φ X) ?_
  refine Submodule.sum_mem _ fun m hm => ?_
  exact hnonzero_kills_IZ X m (Finset.ne_of_mem_erase hm)

/-- **Characteristic-free surjection `C_B(D)°(k) ↠ Q(k)`**:
if `B = Spec A` is connected (`[IsDomain A]`, finite type over `k = k̄`), `Z₀ = Spec (A ⧸ I_Z)` is a
reduced closed normal subgroup containing `[B(k), B(k)]`, `Q = Spec Q_ring` (`incl : Q_ring →ₐc[k] A`)
is a connected quotient with kernel `Z₀` (`algDim (A ⧸ I_Z) + algDim Q_ring = algDim A`), and
`D = Spec (A ⧸ I_D)` is any reduced diagonalisable closed subgroup of `B`, then the identity
component `C_B(D)°` surjects onto `Q` on `k`-points. -/
theorem surj_quotient_of_diagCentraliser_identityComponent {A Q_ring M : Type u}
    [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    [CommRing Q_ring] [IsDomain Q_ring] [HopfAlgebra k Q_ring] [Algebra.FiniteType k Q_ring]
    [AddCommGroup M]
    (I_Z : Ideal A) [I_Z.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I_Z)]
    (hcomm_Z : ∀ g₁ g₂ : WithConv (A →ₐ[k] k), KillsIdeal k A I_Z ⁅g₁, g₂⁆)
    (incl : Q_ring →ₐc[k] A)
    (hker_Z : ∀ g : WithConv (A →ₐ[k] k),
      WithConv.toConv (g.ofConv.comp incl.toAlgHom) = 1 ↔ KillsIdeal k A I_Z g)
    (hdim_Q : algDim (A ⧸ I_Z) + algDim Q_ring = algDim A)
    (I_D : Ideal A) [I_D.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I_D)]
    (eD : (A ⧸ I_D) ≃ₐc[k] DiagHopf k M) :
    let I_C := centraliserIdeal k A I_D
    let I_C0 := (identityComponentIdeal k (A ⧸ I_C)).comap (Ideal.Quotient.mk I_C)
    ∀ y : WithConv (Q_ring →ₐ[k] k), ∃ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A I_C0 g ∧ WithConv.toConv (g.ofConv.comp incl.toAlgHom) = y := by
  classical
  intro I_C I_C0
  have _ : Algebra.FiniteType k (A ⧸ I_Z) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Z) Ideal.Quotient.mk_surjective
  have _ : Algebra.FiniteType k (A ⧸ I_C) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_C) Ideal.Quotient.mk_surjective
  have hC_red : _root_.IsReduced (A ⧸ I_C) := isReduced_centraliser_of_diagEquiv I_D eD
  have hC_smooth : Algebra.FormallySmooth k (A ⧸ I_C) := by
    have _ : Algebra.Smooth k A := smooth_of_reduced_hopfAlgebra
    exact formallySmooth_centraliser_of_diagEquiv I_D eD
  let p₀ : Ideal (A ⧸ I_C) := identityComponentIdeal k (A ⧸ I_C)
  have _ : p₀.IsHopfIdeal k := isHopfIdeal_identityComponentIdeal k (A ⧸ I_C)
  have hp₀_prime : p₀.IsPrime := (identityComponentIdeal_mem_minimalPrimes k (A ⧸ I_C)).1.1
  let eC0 : (A ⧸ I_C0) ≃ₐ[k] ((A ⧸ I_C) ⧸ p₀) :=
    AlgEquiv.ofBijective
      (Ideal.Quotient.liftₐ I_C0 ((Ideal.Quotient.mkₐ k p₀).comp (Ideal.Quotient.mkₐ k I_C))
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
      intro x y h
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      apply Ideal.Quotient.eq.mpr
      change Ideal.Quotient.mk I_C (a - b) ∈ p₀
      rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact h, by
      intro z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk I_C0 a, rfl⟩⟩
  have _ : I_C0.IsHopfIdeal k := by
    refine
      { counit_eq_zero := fun a ha => ?_
        map_mkQ_comul_eq_zero := fun a ha => ?_
        antipode_mem := fun a ha => ?_ }
    · have h1 := Submodule.IsCoideal.counit_eq_zero (I := p₀.restrictScalars k) ha
      rwa [Bialgebra.Quotient.counit_mk] at h1
    · have h1 := Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := p₀.restrictScalars k) ha
      change TensorProduct.map (Ideal.Quotient.mkₐ k p₀).toLinearMap (Ideal.Quotient.mkₐ k p₀).toLinearMap
        (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_C a)) = 0 at h1
      rw [Bialgebra.Quotient.comul_mk] at h1
      change TensorProduct.map (Ideal.Quotient.mkₐ k I_C0).toLinearMap (Ideal.Quotient.mkₐ k I_C0).toLinearMap
        (Coalgebra.comul (R := k) a) = 0
      apply (TensorProduct.congr eC0.toLinearEquiv eC0.toLinearEquiv).injective
      rw [map_zero]
      change (TensorProduct.map eC0.toLinearMap eC0.toLinearMap ∘ₗ
        TensorProduct.map (Ideal.Quotient.mkₐ k I_C0).toLinearMap (Ideal.Quotient.mkₐ k I_C0).toLinearMap)
        (Coalgebra.comul (R := k) a) = 0
      have hcomp2 : TensorProduct.map eC0.toLinearMap eC0.toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k I_C0).toLinearMap (Ideal.Quotient.mkₐ k I_C0).toLinearMap =
          TensorProduct.map (Ideal.Quotient.mkₐ k p₀).toLinearMap (Ideal.Quotient.mkₐ k p₀).toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k I_C).toLinearMap (Ideal.Quotient.mkₐ k I_C).toLinearMap := by
        apply TensorProduct.ext'; intro x y; rfl
      rw [hcomp2, LinearMap.comp_apply]; exact h1
    · change Ideal.Quotient.mk I_C (HopfAlgebra.antipode k a) ∈ p₀
      rw [← HopfAlgebra.Quotient.antipode_mk]
      exact Ideal.IsHopfIdeal.antipode_mem (R := k) ha
  have _ : IsDomain (A ⧸ I_C0) := by
    have _ : IsDomain ((A ⧸ I_C) ⧸ p₀) := (Ideal.Quotient.isDomain_iff_prime p₀).mpr hp₀_prime
    exact Function.Injective.isDomain eC0.toRingEquiv.toRingHom eC0.injective
  have _ : Algebra.FiniteType k (A ⧸ I_C0) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_C0) Ideal.Quotient.mk_surjective
  have hdim_C0 : algDim (A ⧸ I_C0) = algDim (A ⧸ I_C) := by
    rw [algDim_eq_of_ringEquiv eC0.toRingEquiv, algDim_quotient_identityComponentIdeal]
  -- Consider `ψ : Q_ring →ₐc[k] (A ⧸ I_C0)` and show `ker ψ = ⊥` via tangent-space dimension count.
  let mkC0 : A →ₐc[k] (A ⧸ I_C0) := Bialgebra.Quotient.mkBialgHom I_C0
  let ψ : Q_ring →ₐc[k] (A ⧸ I_C0) := mkC0.comp incl
  let Kψ : Ideal (A ⧸ I_C0) := Ideal.map ψ.toAlgHom.toRingHom
    (RingHom.ker (Bialgebra.counitAlgHom k Q_ring).toRingHom)
  have hdim_sum := algDim_eq_algDim_ker_add_algDim_image (k := k) ψ
  change algDim ((A ⧸ I_C0) ⧸ Kψ) + algDim (Q_ring ⧸ RingHom.ker ψ.toAlgHom.toRingHom) =
    algDim (A ⧸ I_C0) at hdim_sum
  -- Compare `algDim ((A ⧸ I_C0) ⧸ Kψ)` with `finrank (pointDerivationKill I_C ⊓ pointDerivationKill I_Z)`.
  let L_raw : Ideal A := I_C0 ⊔ I_Z
  let L : Ideal A := L_raw.radical
  have _ : L.IsHopfIdeal k := by
    have _ : L_raw.IsHopfIdeal k := by
      refine
        { counit_eq_zero := fun x hx => ?_
          map_mkQ_comul_eq_zero := fun x hx => ?_
          antipode_mem := fun x hx => ?_ }
      · rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
        rw [map_add,
          Submodule.IsCoideal.counit_eq_zero (I := I_C0.restrictScalars k) ha,
          Submodule.IsCoideal.counit_eq_zero (I := I_Z.restrictScalars k) hb, add_zero]
      · rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
        rw [map_add, map_add]
        have hfa : (TensorProduct.map (L_raw.restrictScalars k).mkQ (L_raw.restrictScalars k).mkQ)
            (Coalgebra.comul (R := k) a) = 0 := by
          let q₁ : (A ⧸ I_C0.restrictScalars k) →ₗ[k] (A ⧸ L_raw.restrictScalars k) :=
            (I_C0.restrictScalars k).liftQ (L_raw.restrictScalars k).mkQ (fun x hx =>
              (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_sup_left hx))
          have hcomp : TensorProduct.map (L_raw.restrictScalars k).mkQ (L_raw.restrictScalars k).mkQ =
              TensorProduct.map q₁ q₁ ∘ₗ
                TensorProduct.map (I_C0.restrictScalars k).mkQ (I_C0.restrictScalars k).mkQ := by
            apply TensorProduct.ext'; intro x₁ x₂; rfl
          rw [hcomp, LinearMap.comp_apply,
            Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := I_C0.restrictScalars k) ha, map_zero]
        have hfb : (TensorProduct.map (L_raw.restrictScalars k).mkQ (L_raw.restrictScalars k).mkQ)
            (Coalgebra.comul (R := k) b) = 0 := by
          let q₂ : (A ⧸ I_Z.restrictScalars k) →ₗ[k] (A ⧸ L_raw.restrictScalars k) :=
            (I_Z.restrictScalars k).liftQ (L_raw.restrictScalars k).mkQ (fun x hx =>
              (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_sup_right hx))
          have hcomp : TensorProduct.map (L_raw.restrictScalars k).mkQ (L_raw.restrictScalars k).mkQ =
              TensorProduct.map q₂ q₂ ∘ₗ
                TensorProduct.map (I_Z.restrictScalars k).mkQ (I_Z.restrictScalars k).mkQ := by
            apply TensorProduct.ext'; intro x₁ x₂; rfl
          rw [hcomp, LinearMap.comp_apply,
            Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := I_Z.restrictScalars k) hb, map_zero]
        rw [hfa, hfb, add_zero]
      · rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
        rw [map_add]
        exact Submodule.add_mem_sup (Ideal.IsHopfIdeal.antipode_mem (R := k) ha)
          (Ideal.IsHopfIdeal.antipode_mem (R := k) hb)
    exact isHopfIdeal_radical (k := k) (A := A) L_raw
  have _ : _root_.IsReduced (A ⧸ L) := by
    rw [isReduced_iff]
    intro x ⟨r, hr⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hr
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have ha : a ∈ L_raw.radical.radical := ⟨r, hr⟩
    rwa [Ideal.radical_idem] at ha
  have _ : Algebra.FiniteType k (A ⧸ L) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k L) Ideal.Quotient.mk_surjective
  -- Every `k`-point of `(A ⧸ I_C0) ⧸ Kψ` kills `L`, so `L ≤ Kψ_pull.radical`, giving `algDim ((A ⧸ I_C0) ⧸ Kψ) ≤ algDim (A ⧸ L)`.
  let Kψ_pull : Ideal A := Kψ.comap (Ideal.Quotient.mk I_C0)
  have hL_le_Kψ : L ≤ Kψ_pull.radical := by
    have hL_raw_le : L_raw ≤ Kψ_pull.radical := by
      rw [sup_le_iff]
      constructor
      · intro a ha
        refine Ideal.le_radical ?_
        change Ideal.Quotient.mk I_C0 a ∈ Kψ
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact Kψ.zero_mem
      · intro a ha
        -- Check `Ideal.Quotient.mk I_C0 a` is nilpotent mod `Kψ` using Nullstellensatz on `(A ⧸ I_C0) ⧸ Kψ`.
        have _ : Algebra.FiniteType k ((A ⧸ I_C0) ⧸ Kψ) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Kψ) Ideal.Quotient.mk_surjective
        have hnil : IsNilpotent (Ideal.Quotient.mk Kψ (Ideal.Quotient.mk I_C0 a)) := by
          refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
          let g : WithConv (A →ₐ[k] k) := WithConv.toConv
            ((f.comp (Ideal.Quotient.mkₐ k Kψ)).comp (Ideal.Quotient.mkₐ k I_C0))
          have hg_one : WithConv.toConv (g.ofConv.comp incl.toAlgHom) = 1 := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro q
            let q₀ : Q_ring := q - algebraMap k Q_ring (Coalgebra.counit (R := k) q)
            have hq₀ : q₀ ∈ RingHom.ker (Bialgebra.counitAlgHom k Q_ring).toRingHom := by
              change Coalgebra.counit (R := k) (q - algebraMap k Q_ring (Coalgebra.counit (R := k) q)) = 0
              rw [map_sub, Bialgebra.counit_algebraMap, sub_self]
            have hmemK : ψ q₀ ∈ Kψ := Ideal.mem_map_of_mem ψ.toAlgHom.toRingHom hq₀
            have h0 : g.ofConv (incl q₀) = 0 := by
              change f (Ideal.Quotient.mk Kψ (ψ q₀)) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmemK, map_zero]
            have hsub : incl q₀ = incl q - algebraMap k A (Coalgebra.counit (R := k) q) := by
              dsimp only [q₀]; rw [map_sub]
              congr 1; exact AlgHom.commutes incl.toAlgHom _
            rw [hsub, map_sub, AlgHom.commutes] at h0
            exact sub_eq_zero.mp h0
          have hg_Z : KillsIdeal k A I_Z g := (hker_Z g).mp hg_one
          exact hg_Z a ha
        obtain ⟨n, hn⟩ := hnil
        rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
        exact ⟨n, hn⟩
    have hrad := Ideal.radical_mono hL_raw_le
    rwa [Ideal.radical_idem] at hrad
  have hdim_Kψ_le_L : algDim ((A ⧸ I_C0) ⧸ Kψ) ≤ algDim (A ⧸ L) := by
    let eK : (A ⧸ Kψ_pull) ≃+* ((A ⧸ I_C0) ⧸ Kψ) :=
      RingEquiv.ofBijective
        (Ideal.Quotient.lift Kψ_pull ((Ideal.Quotient.mk Kψ).comp (Ideal.Quotient.mk I_C0))
          (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
        intro x y h
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        apply Ideal.Quotient.eq.mpr
        change Ideal.Quotient.mk I_C0 (a - b) ∈ Kψ
        rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact h, by
        intro z
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨Ideal.Quotient.mk Kψ_pull a, rfl⟩⟩
    rw [← algDim_eq_of_ringEquiv eK, ← algDim_quotient_radical Kψ_pull]
    let Jbar : Ideal (A ⧸ L) := Ideal.map (Ideal.Quotient.mk L) Kψ_pull.radical
    let eQ : ((A ⧸ L) ⧸ Jbar) ≃+* (A ⧸ Kψ_pull.radical) :=
      RingEquiv.ofBijective
        (Ideal.Quotient.lift Jbar (Ideal.Quotient.lift L (Ideal.Quotient.mk Kψ_pull.radical)
          (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hL_le_Kψ ha))) (by
            intro x hx
            rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx
            obtain ⟨a, ha, rfl⟩ := hx
            exact Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
        intro x y h
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
        apply Ideal.Quotient.eq.mpr
        change Ideal.Quotient.mk L (a - b) ∈ Jbar
        exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp h), by
        intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact ⟨Ideal.Quotient.mk Jbar (Ideal.Quotient.mk L a), rfl⟩⟩
    have hJbar_ntop : Jbar ≠ ⊤ := by
      intro htop
      have h1 : (1 : A ⧸ L) ∈ Jbar := htop ▸ Submodule.mem_top
      have h0 : (1 : A ⧸ Kψ_pull.radical) = 0 := by
        have h1' := Ideal.Quotient.eq_zero_iff_mem.mpr h1
        have := congrArg eQ h1'
        simpa [eQ] using this
      -- `Kψ_pull.radical ≠ ⊤` because `1 ∈ G(k)` kills `Kψ_pull`.
      have h1_mem : (1 : A) ∈ Kψ_pull.radical := Ideal.Quotient.eq_zero_iff_mem.mp h0
      obtain ⟨n, hn⟩ := h1_mem
      rw [one_pow] at hn
      have h1_K : (1 : A ⧸ I_C0) ∈ Kψ := hn
      -- Evaluate at counit of `A ⧸ I_C0`: every element of `Kψ` has counit `0`.
      have hc0 : Coalgebra.counit (R := k) (1 : A ⧸ I_C0) = 0 := by
        have hle : Kψ ≤ RingHom.ker (Bialgebra.counitAlgHom k (A ⧸ I_C0)).toRingHom := by
          rw [Ideal.map_le_iff_le_comap]
          intro q hq
          change Coalgebra.counit (R := k) (ψ q) = 0
          exact (LinearMap.congr_fun ψ.counit_comp q).trans hq
        exact hle h1_K
      rw [Bialgebra.counit_one] at hc0
      exact one_ne_zero hc0
    have _ : Nontrivial (A ⧸ L) := ⟨⟨1, 0, fun h10 => by
      have hc := congrArg (Coalgebra.counit (R := k) (A := A ⧸ L)) h10
      rw [Bialgebra.counit_one, map_zero] at hc
      exact one_ne_zero hc⟩⟩
    rw [← algDim_eq_of_ringEquiv eQ]
    exact algDim_quotient_le (k := k) Jbar hJbar_ntop
  -- Tangent-space dimension count.
  have hfinA : Module.Finite k (PointDerivation k (A)) := inferInstance
  have hdimA_pd := algDim_eq_finrank_pointDerivation (k := k) (A := A)
  have hfinC : Module.Finite k (PointDerivation k (A ⧸ I_C)) := inferInstance
  have hdimC_pd := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ I_C)
  have hfinZ : Module.Finite k (PointDerivation k (A ⧸ I_Z)) := inferInstance
  have hdimZ_pd := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ I_Z)
  have hfinL : Module.Finite k (PointDerivation k (A ⧸ L)) := inferInstance
  have hdimL_pd := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ L)
  have _ : FiniteDimensional k (PointDerivation k A) := hfinA
  let UC : Submodule k (PointDerivation k A) := pointDerivationKill (k := k) I_C
  let UZ : Submodule k (PointDerivation k A) := pointDerivationKill (k := k) I_Z
  let UL : Submodule k (PointDerivation k A) := pointDerivationKill (k := k) L
  have hUL_le : UL ≤ UC ⊓ UZ := by
    intro D hD
    have hIC_le_L : I_C ≤ L := fun a ha => Ideal.le_radical (Ideal.mem_sup_left (by
      change Ideal.Quotient.mk I_C a ∈ p₀
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact p₀.zero_mem))
    have hIZ_le_L : I_Z ≤ L := fun a ha => Ideal.le_radical (Ideal.mem_sup_right ha)
    exact ⟨fun a ha => hD a (hIC_le_L ha), fun a ha => hD a (hIZ_le_L ha)⟩
  have hsup_top : UC ⊔ UZ = ⊤ :=
    pointDerivation_sup_diagCentraliser_eq_top I_Z hcomm_Z I_D eD
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq UC UZ
  rw [hsup_top, finrank_top] at hmod
  have hUC_eq : Module.finrank k UC = algDim (A ⧸ I_C) := by
    rw [← (pointDerivationQuotEquiv I_C).finrank_eq, hdimC_pd]
  have hUZ_eq : Module.finrank k UZ = algDim (A ⧸ I_Z) := by
    rw [← (pointDerivationQuotEquiv I_Z).finrank_eq, hdimZ_pd]
  have hUL_eq : Module.finrank k UL = algDim (A ⧸ L) := by
    rw [← (pointDerivationQuotEquiv L).finrank_eq, hdimL_pd]
  have hUL_le_inf : algDim (A ⧸ L) ≤ Module.finrank k (UC ⊓ UZ : Submodule k (PointDerivation k A)) := by
    rw [← hUL_eq]; exact Submodule.finrank_mono hUL_le
  have hdim_im_ge : algDim Q_ring ≤ algDim (Q_ring ⧸ RingHom.ker ψ.toAlgHom.toRingHom) := by
    omega
  have hker_ne_top : RingHom.ker ψ.toAlgHom.toRingHom ≠ ⊤ := by
    intro htop
    have h1 : (1 : Q_ring) ∈ RingHom.ker ψ.toAlgHom.toRingHom := htop ▸ Submodule.mem_top
    have h10 : (1 : A ⧸ I_C0) = 0 := by simp [RingHom.mem_ker] at h1
    exact one_ne_zero h10
  have hdim_im_le : algDim (Q_ring ⧸ RingHom.ker ψ.toAlgHom.toRingHom) ≤ algDim Q_ring :=
    algDim_quotient_le (k := k) (RingHom.ker ψ.toAlgHom.toRingHom) hker_ne_top
  have hker_bot : RingHom.ker ψ.toAlgHom.toRingHom = ⊥ :=
    eq_bot_of_algDim_quotient_eq (k := k) hker_ne_top (le_antisymm hdim_im_le hdim_im_ge)
  -- Since `ψ : Q_ring →ₐc[k] (A ⧸ I_C0)` is injective and `A ⧸ I_C0` is a domain, `(A ⧸ I_C0)(k) ↠ Q_ring(k)`.
  intro y
  have him := image_pointsSubgroup_eq_imageClosure_of_isDomain (k := k) (ofBialgHom ψ)
  have hcom : (comorph (ofBialgHom ψ)).toAlgHom.toRingHom = ψ.toAlgHom.toRingHom :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective (specMap_comorph (ofBialgHom ψ)))
  have hker_com_bot : RingHom.ker (comorph (ofBialgHom ψ)).toAlgHom.toRingHom = ⊥ := by
    rw [hcom]; exact hker_bot
  have hy_mem : affinePointsEquiv y ∈
      (ClosedSubgroupScheme.imageClosure (ofBialgHom ψ)).pointsSubgroup (baseSpec k) := by
    rw [ClosedSubgroupScheme.imageClosure, ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
    rw [hker_com_bot]
    intro q hq; rw [Ideal.mem_bot.mp hq, map_zero]
  rw [← him] at hy_mem
  obtain ⟨pt, hpt⟩ := hy_mem
  let x : WithConv ((A ⧸ I_C0) →ₐ[k] k) := affinePointsEquiv.symm pt
  let g : WithConv (A →ₐ[k] k) := WithConv.toConv (x.ofConv.comp mkC0.toAlgHom)
  refine ⟨g, fun a ha => by
    change x.ofConv (Ideal.Quotient.mk I_C0 a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero], ?_⟩
  apply affinePointsEquiv.injective
  rw [← hpt]
  ext1
  change Spec.map (CommRingCat.ofHom (x.ofConv.comp ψ.toAlgHom).toRingHom) = pt.left ≫ (ofBialgHom ψ).left
  rw [ofBialgHom_left]
  have hpt_eq : pt.left = Spec.map (CommRingCat.ofHom x.ofConv.toRingHom) :=
    (congrArg CommaMorphism.left (affinePointsEquiv.apply_symm_apply pt)).symm
  rw [hpt_eq]
  have hcomp : Spec.map (CommRingCat.ofHom (x.ofConv.comp ψ.toAlgHom).toRingHom) =
      Spec.map (CommRingCat.ofHom x.ofConv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom ψ.toAlgHom.toRingHom) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  exact hcomp

end DiagCentralizerSurjection

end GroupScheme

end AlgebraicGeometry
