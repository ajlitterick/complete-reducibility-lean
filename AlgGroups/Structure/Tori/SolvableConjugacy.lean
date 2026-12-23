/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Tori.TorusIdeal

/-!
# Structure and Maximal Tori of Connected Solvable Algebraic Groups

This file combines the structure theory of connected solvable affine algebraic groups `B = Spec A`
over an algebraically closed field `k = k̄` (Borel §10.6, Humphreys §19, Springer §6.3):

1. **Unipotent part `B_u` is connected normal and `B / B_u` is a split torus**
   (`isDomain_unipotentPartIdeal_of_solvable`,
   `isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable`).
2. **Characteristic-free surjection `C_B(D)° ↠ B / Z₀`**
   (`pointDerivation_sup_diagCentraliser_eq_top`,
   `surj_quotient_of_diagCentraliser_identityComponent`).
3. **Pullback connectedness & torus rank bounds** (`pullback_connected_of_connected_kernel`,
   `torus_rank_bound_and_bijection_of_solvable`, `noncomm_unipotent_quotient_reduction`).
4. **Existence of maximal tori containing any diagonalisable subgroup**
   (`exists_maximalTorus_contains_diag_of_solvable`,
   `exists_maximalTorus_mem_of_solvable_semisimple`,
   `exists_maximalTorus_le_of_solvable_torus`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Conjugacy of Maximal Tori in Connected Solvable Groups -/

section SolvableToriConjugacy

variable {k : Type u} [Field k] [IsAlgClosed k]

open scoped commutatorElement

/-- Over an algebraically closed field `k`, for any finite set `S : Finset ℤ` there exists a unit
`lam : kˣ` such that `(lam : k) ^ m ≠ 1` for every nonzero `m ∈ S`. -/
lemma exists_unit_avoiding_finset_zpow (S : Finset ℤ) :
    ∃ lam : kˣ, ∀ m ∈ S, m ≠ 0 → (lam : k) ^ m ≠ 1 := by
  classical
  let bad : Set k := {0} ∪ ⋃ m ∈ S.filter (· ≠ 0), {x : k | x ^ m.natAbs = 1}
  have hbad_fin : bad.Finite := by
    refine (Set.finite_singleton 0).union ?_
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun m hm => ?_
    have hm_ne : m ≠ 0 := (Finset.mem_filter.mp hm).2
    have hpos : 0 < m.natAbs := Int.natAbs_pos.mpr hm_ne
    let q : Polynomial k := Polynomial.X ^ m.natAbs - 1
    have hq_ne : q ≠ 0 := by
      intro h0
      have h1 : q.coeff m.natAbs = 0 := by rw [h0]; simp
      simp only [q, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_true,
        Polynomial.coeff_one, show m.natAbs ≠ 0 by omega, ite_false, sub_zero] at h1
      exact one_ne_zero h1
    refine (q.roots.toFinset.finite_toSet).subset fun x hx => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
    simp only [q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    exact sub_eq_zero.mpr hx
  obtain ⟨x, _, hx_not⟩ := (Set.infinite_univ (α := k)).exists_notMem_finite hbad_fin
  have hx0 : x ≠ 0 := fun h0 => hx_not (Or.inl h0)
  refine ⟨Units.mk0 x hx0, fun m hm hm0 => ?_⟩
  intro heq
  have hx_pow : x ^ m.natAbs = 1 := by
    rcases Int.natAbs_eq m with hpos | hneg
    · rw [hpos, zpow_natCast] at heq; exact heq
    · rw [hneg, zpow_neg, zpow_natCast, inv_eq_one] at heq; exact heq
  exact hx_not (Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hm, hm0⟩) hx_pow))

/-- **Bialgebra homomorphism criterion via `k`-points**: for reduced finite-type Hopf algebras `A, B`
over `k = k̄`, a `k`-algebra homomorphism `f : A →ₐ[k] B` whose induced pullback on `k`-points is a
group homomorphism (`1 ↦ 1` and `x * y ↦ x ∘ f * y ∘ f`) is automatically a `BialgHom A B`. -/
noncomputable def mkBialgHomOfKPointsIsMonHom {A B : Type u}
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    [CommRing B] [_root_.IsReduced B] [HopfAlgebra k B] [Algebra.FiniteType k B]
    (f : A →ₐ[k] B)
    (hone : WithConv.toConv ((1 : WithConv (B →ₐ[k] k)).ofConv.comp f) = 1)
    (hmul : ∀ x y : WithConv (B →ₐ[k] k),
      WithConv.toConv ((x * y).ofConv.comp f) =
        WithConv.toConv (x.ofConv.comp f) * WithConv.toConv (y.ofConv.comp f)) :
    A →ₐc[k] B :=
  { __ := f
    map_smul' := map_smul f
    counit_comp := by
      apply LinearMap.ext; intro a
      exact AlgHom.congr_fun (congrArg WithConv.ofConv hone) a
    map_comp_comul := by
      have _ : _root_.IsReduced (TensorProduct k B B) := isReduced_tensorProduct_of_isAlgClosed
      have _ : Algebra.FiniteType k (TensorProduct k B B) := algebraFiniteType_tensorProduct (k := k)
      apply LinearMap.ext; intro a
      simp only [LinearMap.comp_apply]
      apply sub_eq_zero.mp
      refine (isNilpotent_of_forall_algHom_eq_zero (k := k) fun h => ?_).eq_zero
      let x : WithConv (B →ₐ[k] k) := WithConv.toConv (h.comp (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := B) (B := B)))
      let y : WithConv (B →ₐ[k] k) := WithConv.toConv (h.comp (Algebra.TensorProduct.includeRight (R := k) (A := B) (B := B)))
      have hh_eq : h = (Algebra.TensorProduct.lmul' k (S := k)).comp (Algebra.TensorProduct.map x.ofConv y.ofConv) := by
        apply Algebra.TensorProduct.ext'
        intro b₁ b₂
        change h (b₁ ⊗ₜ[k] b₂) = h (b₁ ⊗ₜ[k] 1) * h (1 ⊗ₜ[k] b₂)
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [map_sub, sub_eq_zero]
      have hL : h ((TensorProduct.map f.toLinearMap f.toLinearMap) (Coalgebra.comul (R := k) a)) =
          (WithConv.toConv (x.ofConv.comp f) * WithConv.toConv (y.ofConv.comp f)).ofConv a := by
        rw [hh_eq]
        have hcomp : ((Algebra.TensorProduct.lmul' k (S := k)).comp (Algebra.TensorProduct.map x.ofConv y.ofConv)).toLinearMap ∘ₗ
            TensorProduct.map f.toLinearMap f.toLinearMap =
            (Algebra.TensorProduct.lmul' k (S := k)).toLinearMap ∘ₗ
              TensorProduct.map (x.ofConv.comp f).toLinearMap (y.ofConv.comp f).toLinearMap := by
          apply TensorProduct.ext'; intro a₁ a₂; rfl
        exact LinearMap.congr_fun hcomp (Coalgebra.comul (R := k) a)
      have hR : h (Coalgebra.comul (R := k) (f a)) = ((x * y).ofConv.comp f) a := by
        rw [hh_eq]; rfl
      change h ((TensorProduct.map f.toLinearMap f.toLinearMap) (Coalgebra.comul (R := k) a)) =
        h (Coalgebra.comul (R := k) (f a))
      rw [hL, hR]
      exact (AlgHom.congr_fun (congrArg WithConv.ofConv (hmul x y)) a).symm }

/-- **Surjectivity on `k`-points from injectivity on Lie algebras**: if `φ : A →ₐc[k] B` is a
bialgebra hom between finite-type Hopf domains of equal `algDim` whose induced differential
`PointDerivation k B → PointDerivation k A` is injective, then `φ` is injective and
`kPointsPullHom φ` is surjective. -/
lemma surjective_kPointsPullHom_of_injective_pointDerivation {A B : Type u}
    [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    [CommRing B] [IsDomain B] [HopfAlgebra k B] [Algebra.FiniteType k B]
    (φ : A →ₐc[k] B) (hdim : algDim A = algDim B)
    (hinj : ∀ D : PointDerivation k B, (∀ a : A, D (φ a) = 0) → D = 0) :
    Function.Surjective (kPointsPullHom (k := k) φ) := by
  let K : Ideal A := RingHom.ker φ.toAlgHom.toRingHom
  have _ : K.IsHopfIdeal k := isHopfIdeal_ker_bialgHom φ
  have _ : K.IsPrime := RingHom.ker_isPrime φ.toAlgHom.toRingHom
  have _ : IsDomain (A ⧸ K) := Ideal.Quotient.isDomain K
  have _ : Algebra.FiniteType k (A ⧸ K) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k K) Ideal.Quotient.mk_surjective
  -- Pullback of point derivations along `φ` lands in `pointDerivationKill K`.
  let dφ : PointDerivation k B →ₗ[k] pointDerivationKill (k := k) K :=
    { toFun := fun D =>
        ⟨{ toLinearMap := D.toLinearMap.comp φ.toLinearMap
           leibniz := fun a₁ a₂ => by
             change D (φ (a₁ * a₂)) = _
             rw [map_mul, D.apply_mul]
             have hε₁ := LinearMap.congr_fun φ.counit_comp a₁
             have hε₂ := LinearMap.congr_fun φ.counit_comp a₂
             change Coalgebra.counit (R := k) (φ a₁) = Coalgebra.counit (R := k) a₁ at hε₁
             change Coalgebra.counit (R := k) (φ a₂) = Coalgebra.counit (R := k) a₂ at hε₂
             rw [hε₁, hε₂]; rfl },
         fun a ha => by
           change D (φ a) = 0
           rw [show φ a = 0 from ha, map_zero]⟩
      map_add' := fun D₁ D₂ => by ext a; rfl
      map_smul' := fun r D => by ext a; rfl }
  have hdφ_inj : Function.Injective dφ := by
    rw [injective_iff_map_eq_zero]
    intro D hD
    exact hinj D fun a => congrArg (fun x : pointDerivationKill (k := k) K => x.1 a) hD
  have hfinB : Module.Finite k (PointDerivation k (B)) := inferInstance
  have hdimB := algDim_eq_finrank_pointDerivation (k := k) (A := B)
  have hfinAK : Module.Finite k (PointDerivation k (A ⧸ K)) := inferInstance
  have hdimAK := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ K)
  let eK := pointDerivationQuotEquiv (k := k) K
  have _ : Module.Finite k (pointDerivationKill (k := k) K) :=
    Module.Finite.equiv eK
  have hle : Module.finrank k (PointDerivation k B) ≤
      Module.finrank k (pointDerivationKill (k := k) K) :=
    LinearMap.finrank_le_finrank_of_injective hdφ_inj
  have hdim_le : algDim B ≤ algDim (A ⧸ K) := by
    rw [← hdimB, ← hdimAK, eK.finrank_eq]; exact hle
  have hK_bot : K = ⊥ := by
    by_contra hne
    have hlt := algDim_quotient_lt_of_ne_bot (k := k) hne (Ideal.IsPrime.ne_top inferInstance)
    omega
  have hφ_inj : Function.Injective φ := (RingHom.injective_iff_ker_eq_bot φ.toAlgHom.toRingHom).mpr hK_bot
  exact kPointsPullHom_surjective_of_injective φ hφ_inj

/-- Evaluation of a Laurent polynomial `GmHopf T` at a unit `lam : kˣ`, sending
`single n x ↦ (lam : k) ^ n • x`. -/
noncomputable def laurentEvalT (T : Type u) [CommRing T] [Algebra k T] (lam : kˣ) :
    GmHopf T →ₐ[k] T :=
  AddMonoidAlgebra.liftNCAlgHom (AlgHom.id k T)
    { toFun := fun m => algebraMap k T ((lam : k) ^ (Multiplicative.toAdd m))
      map_one' := by
        change algebraMap k T ((lam : k) ^ (0 : ℤ)) = 1
        rw [zpow_zero, map_one]
      map_mul' := fun m₁ m₂ => by
        change algebraMap k T ((lam : k) ^ (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂)) =
          algebraMap k T ((lam : k) ^ (Multiplicative.toAdd m₁)) *
          algebraMap k T ((lam : k) ^ (Multiplicative.toAdd m₂))
        rw [zpow_add₀ lam.ne_zero, map_mul] }
    (fun _ _ => Commute.all _ _)

omit [IsAlgClosed k] in
lemma laurentEvalT_single (T : Type u) [CommRing T] [Algebra k T] (lam : kˣ) (n : ℤ) (x : T) :
    laurentEvalT (k := k) T lam (AddMonoidAlgebra.single n x) = (lam : k) ^ n • x := by
  change AddMonoidAlgebra.liftNC (AlgHom.id k T).toLinearMap.toAddMonoidHom _ (AddMonoidAlgebra.single n x) = _
  rw [AddMonoidAlgebra.liftNC_single]
  change x * algebraMap k T ((lam : k) ^ n) = (lam : k) ^ n • x
  rw [Algebra.smul_def, mul_comm]

/-- Evaluating a cocharacter `c : 𝔾_m → Spec A` at a unit `lam : kˣ`, producing a `k`-point
`c(lam) ∈ G(k)`. -/
noncomputable def cocharEval {A : Type u} [CommRing A] [HopfAlgebra k A]
    (c : Cocharacter k (Spec[k] A)) (lam : kˣ) :
    WithConv (A →ₐ[k] k) :=
  WithConv.toConv ((laurentEvalT (k := k) k lam).comp (cocharAlg k c))

omit [IsAlgClosed k] in
lemma cocharEval_mul {A : Type u} [CommRing A] [HopfAlgebra k A]
    (c : Cocharacter k (Spec[k] A)) (lam₁ lam₂ : kˣ) :
    cocharEval (k := k) c (lam₁ * lam₂) = cocharEval (k := k) c lam₁ * cocharEval (k := k) c lam₂ := by
  have hev_mul : WithConv.toConv (laurentEvalT (k := k) k (lam₁ * lam₂)) =
      WithConv.toConv (laurentEvalT (k := k) k lam₁) * WithConv.toConv (laurentEvalT (k := k) k lam₂) := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single n r =>
      change laurentEvalT (k := k) k (lam₁ * lam₂) (AddMonoidAlgebra.single n r) =
        (Algebra.TensorProduct.lmul' k (S := k)) ((Algebra.TensorProduct.map
          (laurentEvalT (k := k) k lam₁) (laurentEvalT (k := k) k lam₂))
          (Coalgebra.comul (R := k) (AddMonoidAlgebra.single n r)))
      have hcom : Coalgebra.comul (R := k) (AddMonoidAlgebra.single n r) =
          r • (AddMonoidAlgebra.single n (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single n (1 : k)) := by
        have hsr : AddMonoidAlgebra.single n r = r • AddMonoidAlgebra.single n (1 : k) := by
          rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hsr, map_smul, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
          Algebra.TensorProduct.one_def, TensorProduct.map_tmul]; rfl
      rw [hcom, map_smul, map_smul, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.lmul'_apply_tmul, laurentEvalT_single, laurentEvalT_single,
        laurentEvalT_single]
      simp only [Units.val_mul, mul_zpow, smul_eq_mul, mul_one]
      ring
  have heq : ∀ l : kˣ, cocharEval (k := k) c l =
      kPointsPullHom (k := k) (cocharBialgHom c) (WithConv.toConv (laurentEvalT (k := k) k l)) := fun l => by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    change laurentEvalT (k := k) k l (cocharAlg k c a) = laurentEvalT (k := k) k l ((cocharBialgHom c) a)
    rw [← cocharBialgHom_toAlgHom c]; rfl
  rw [heq, heq, heq, hev_mul, map_mul]

omit [IsAlgClosed k] in
lemma cocharEval_one {A : Type u} [CommRing A] [HopfAlgebra k A]
    (c : Cocharacter k (Spec[k] A)) :
    cocharEval (k := k) c 1 = 1 := by
  have h := cocharEval_mul (k := k) c 1 1
  rw [one_mul] at h
  exact mul_left_cancel (by rw [← h, mul_one])

omit [IsAlgClosed k] in
lemma cocharEval_inv {A : Type u} [CommRing A] [HopfAlgebra k A]
    (c : Cocharacter k (Spec[k] A)) (lam : kˣ) :
    cocharEval (k := k) c lam⁻¹ = (cocharEval (k := k) c lam)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← cocharEval_mul, inv_mul_cancel, cocharEval_one]

/-- `cocharEval c lam` is always a semisimple `k`-point. -/
lemma isSemisimplePoint_cocharEval {A : Type u} [CommRing A] [HopfAlgebra k A]
    (c : Cocharacter k (Spec[k] A)) (lam : kˣ) :
    IsSemisimplePoint (cocharEval (k := k) c lam) := by
  -- Identify `GmHopf k ≃ₐc[k] DiagHopf k (DiagM 1)`.
  let eInt : ℤ ≃+ DiagM.{u} 1 :=
    { toFun := fun n => ULift.up (fun _ => n)
      invFun := fun v => v.down 0
      left_inv := fun _ => rfl
      right_inv := fun v => by apply ULift.ext; ext i; rw [Subsingleton.elim i 0]
      map_add' := fun _ _ => rfl }
  let fFwd : GmHopf k →ₐ[k] DiagHopf k (DiagM.{u} 1) :=
    AddMonoidAlgebra.mapDomainAlgHom k k eInt.toAddMonoidHom
  let fBwd : DiagHopf k (DiagM.{u} 1) →ₐ[k] GmHopf k :=
    AddMonoidAlgebra.mapDomainAlgHom k k eInt.symm.toAddMonoidHom
  let eGm_alg : GmHopf k ≃ₐ[k] DiagHopf k (DiagM.{u} 1) :=
    { __ := fFwd
      invFun := fBwd
      left_inv := fun f => by
        induction f using AddMonoidAlgebra.induction_linear with
        | zero => change fBwd (fFwd 0) = 0; simp
        | add f₁ f₂ h₁ h₂ =>
          change fBwd (fFwd (f₁ + f₂)) = f₁ + f₂
          rw [map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
        | single n r =>
          change fBwd (fFwd (AddMonoidAlgebra.single n r)) = AddMonoidAlgebra.single n r
          simp only [fFwd, fBwd, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
          exact congrArg (fun x => AddMonoidAlgebra.single x r) (eInt.symm_apply_apply n)
      right_inv := fun f => by
        induction f using AddMonoidAlgebra.induction_linear with
        | zero => change fFwd (fBwd 0) = 0; simp
        | add f₁ f₂ h₁ h₂ =>
          change fFwd (fBwd (f₁ + f₂)) = f₁ + f₂
          rw [map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
        | single v r =>
          change fFwd (fBwd (AddMonoidAlgebra.single v r)) = AddMonoidAlgebra.single v r
          simp only [fFwd, fBwd, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
          exact congrArg (fun x => AddMonoidAlgebra.single x r) (eInt.apply_symm_apply v) }
  let eGm : GmHopf k ≃ₐc[k] DiagHopf k (DiagM.{u} 1) :=
    { __ := eGm_alg
      map_smul' := map_smul eGm_alg
      counit_comp := by
        apply LinearMap.ext; intro f
        induction f using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add f₁ f₂ h₁ h₂ => simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | single n r =>
          have hsr : AddMonoidAlgebra.single n r = r • AddMonoidAlgebra.single n (1 : k) := by
            rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          have hsr' : eGm_alg (AddMonoidAlgebra.single n r) = r • AddMonoidAlgebra.single (eInt n) (1 : k) := by
            change fFwd (AddMonoidAlgebra.single n r) = _
            rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
              AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]; rfl
          change Coalgebra.counit (R := k) (eGm_alg (AddMonoidAlgebra.single n r)) =
            Coalgebra.counit (R := k) (AddMonoidAlgebra.single n r)
          rw [hsr', hsr, map_smul, map_smul, AddMonoidAlgebra.counit_single, AddMonoidAlgebra.counit_single]
      map_comp_comul := by
        apply LinearMap.ext; intro f
        induction f using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add f₁ f₂ h₁ h₂ => simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | single n r =>
          have hsr : AddMonoidAlgebra.single n r = r • AddMonoidAlgebra.single n (1 : k) := by
            rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          have h1 : eGm_alg (AddMonoidAlgebra.single n (1 : k)) = AddMonoidAlgebra.single (eInt n) (1 : k) := by
            change fFwd (AddMonoidAlgebra.single n (1 : k)) = _
            rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]; rfl
          simp only [LinearMap.comp_apply]
          change TensorProduct.map eGm_alg.toLinearMap eGm_alg.toLinearMap
            (Coalgebra.comul (R := k) (AddMonoidAlgebra.single n r)) =
            Coalgebra.comul (R := k) (eGm_alg (AddMonoidAlgebra.single n r))
          rw [hsr, map_smul, map_smul, map_smul, map_smul, AddMonoidAlgebra.comul_single,
            Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
            TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply, AlgEquiv.toLinearMap_apply, h1,
            AddMonoidAlgebra.comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
            TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply] }
  let evPt : WithConv (GmHopf k →ₐ[k] k) := WithConv.toConv (laurentEvalT (k := k) k lam)
  have hev_ss : IsSemisimplePoint evPt := by
    -- `evPt` pulls back from `DiagHopf k (DiagM 1)` via `eGm.symm`.
    let dPt : WithConv (DiagHopf k (DiagM.{u} 1) →ₐ[k] k) := kPointsPullHom (k := k) eGm.symm.toBialgHom evPt
    have hd_ss : IsSemisimplePoint dPt := by
      have _ : (⊥ : Ideal (DiagHopf k (DiagM.{u} 1))).IsHopfIdeal k := by
        convert isHopfIdeal_ker_bialgHom (BialgHom.id k (DiagHopf k (DiagM.{u} 1)))
        ext x; simp
      have hT : IsTorus k (Spec[k] (DiagHopf k (DiagM.{u} 1) ⧸ (⊥ : Ideal (DiagHopf k (DiagM.{u} 1))))) := by
        let eQ_alg : (DiagHopf k (DiagM.{u} 1) ⧸ (⊥ : Ideal _)) ≃ₐ[k] DiagHopf k (DiagM.{u} 1) :=
          AlgEquiv.ofCommutes (RingEquiv.quotientBot (DiagHopf k (DiagM.{u} 1))) (fun _ => rfl)
        let eQ : (DiagHopf k (DiagM.{u} 1) ⧸ (⊥ : Ideal _)) ≃ₐc[k] DiagHopf k (DiagM.{u} 1) :=
          { __ := eQ_alg
            map_smul' := map_smul eQ_alg
            counit_comp := by
              apply LinearMap.ext; intro x
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
              change Coalgebra.counit (R := k) a = Coalgebra.counit (R := k) (Ideal.Quotient.mk ⊥ a)
              rw [Bialgebra.Quotient.counit_mk]
            map_comp_comul := by
              apply LinearMap.ext; intro x
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
              simp only [LinearMap.comp_apply]
              change TensorProduct.map eQ_alg.toLinearMap eQ_alg.toLinearMap
                (Coalgebra.comul (R := k) (Ideal.Quotient.mk ⊥ a)) =
                Coalgebra.comul (R := k) a
              rw [Bialgebra.Quotient.comul_mk]
              have h2 : TensorProduct.map eQ_alg.toLinearMap eQ_alg.toLinearMap ∘ₗ
                  TensorProduct.map (Ideal.Quotient.mkₐ k (⊥ : Ideal _)).toLinearMap
                    (Ideal.Quotient.mkₐ k (⊥ : Ideal _)).toLinearMap = LinearMap.id := by
                apply TensorProduct.ext'; intro a₁ a₂; rfl
              exact LinearMap.congr_fun h2 (Coalgebra.comul (R := k) a) }
        exact (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM eQ)
      exact isSemisimplePoint_of_killsIdeal_isTorus (⊥ : Ideal _) hT fun _ ha => by
        rw [Ideal.mem_bot.mp ha, map_zero]
    have hback : kPointsPullHom (k := k) eGm.toBialgHom dPt = evPt := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro f
      change evPt.ofConv (eGm.symm (eGm f)) = evPt.ofConv f
      rw [eGm.symm_apply_apply]
    rw [← hback]
    exact isSemisimplePoint_kPointsPullHom eGm.toBialgHom hd_ss
  have heq : cocharEval (k := k) c lam = kPointsPullHom (k := k) (cocharBialgHom c) evPt := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    change laurentEvalT (k := k) k lam (cocharAlg k c a) = laurentEvalT (k := k) k lam ((cocharBialgHom c) a)
    rw [← cocharBialgHom_toAlgHom c]; rfl
  rw [heq]
  exact isSemisimplePoint_kPointsPullHom (cocharBialgHom c) hev_ss

omit [IsAlgClosed k] in
/-- `cocharEval c lam` lies in `L_G(c)(k) = leviSubgroup k k c`. -/
lemma mem_leviSubgroup_cocharEval {A : Type u} [CommRing A] [HopfAlgebra k A]
    (c : Cocharacter k (Spec[k] A)) (lam : kˣ) :
    cocharEval (k := k) c lam ∈ leviSubgroup k k c := by
  change orbitHom k k c (cocharEval (k := k) c lam) =
    convPost k A (laurentConst k k) (cocharEval (k := k) c lam)
  -- Pull both `cocharT k k c` and `convPost (laurentConst k k) (cocharEval c lam)` from `GmHopf k`.
  let pullG : WithConv (GmHopf k →ₐ[k] GmHopf k) →* WithConv (A →ₐ[k] GmHopf k) :=
    { toFun := fun g => WithConv.toConv (g.ofConv.comp (cocharBialgHom c).toAlgHom)
      map_one' := by
        apply WithConv.ext; apply AlgHom.ext; intro a
        change algebraMap k (GmHopf k) (Coalgebra.counit (R := k) ((cocharBialgHom c) a)) =
          algebraMap k (GmHopf k) (Coalgebra.counit (R := k) a)
        exact congrArg (algebraMap k (GmHopf k)) (LinearMap.congr_fun (cocharBialgHom c).counit_comp a)
      map_mul' := fun g₁ g₂ => by
        apply WithConv.ext; apply AlgHom.ext; intro a
        have h1 := LinearMap.congr_fun (cocharBialgHom c).map_comp_comul a
        simp only [LinearMap.comp_apply] at h1
        change TensorProduct.map (cocharBialgHom c).toLinearMap (cocharBialgHom c).toLinearMap
          (Coalgebra.comul (R := k) a) = Coalgebra.comul (R := k) ((cocharBialgHom c) a) at h1
        change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map g₁.ofConv g₂.ofConv)
          (Coalgebra.comul (R := k) ((cocharBialgHom c) a))) =
          (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map
            (g₁.ofConv.comp (cocharBialgHom c).toAlgHom)
            (g₂.ofConv.comp (cocharBialgHom c).toAlgHom)) (Coalgebra.comul (R := k) a))
        rw [← h1]
        have h2 : (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
            (TensorProduct.map g₁.ofConv.toLinearMap g₂.ofConv.toLinearMap ∘ₗ
              TensorProduct.map (cocharBialgHom c).toLinearMap (cocharBialgHom c).toLinearMap) =
            (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
              TensorProduct.map (g₁.ofConv.comp (cocharBialgHom c).toAlgHom).toLinearMap
                (g₂.ofConv.comp (cocharBialgHom c).toAlgHom).toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        exact LinearMap.congr_fun h2 (Coalgebra.comul (R := k) a) }
  let gId : WithConv (GmHopf k →ₐ[k] GmHopf k) := WithConv.toConv (AlgHom.id k (GmHopf k))
  let gEv : WithConv (GmHopf k →ₐ[k] GmHopf k) :=
    WithConv.toConv ((laurentConst k k).comp (laurentEvalT (k := k) k lam))
  have hcomm : gId * gEv = gEv * gId := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single n r =>
      have hcom : Coalgebra.comul (R := k) (AddMonoidAlgebra.single n r) =
          r • (AddMonoidAlgebra.single n (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single n (1 : k)) := by
        have hsr : AddMonoidAlgebra.single n r = r • AddMonoidAlgebra.single n (1 : k) := by
          rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hsr, map_smul, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
          Algebra.TensorProduct.one_def, TensorProduct.map_tmul]; rfl
      change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map gId.ofConv gEv.ofConv)
        (Coalgebra.comul (R := k) (AddMonoidAlgebra.single n r))) =
        (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map gEv.ofConv gId.ofConv)
        (Coalgebra.comul (R := k) (AddMonoidAlgebra.single n r)))
      rw [hcom, map_smul, map_smul, map_smul, map_smul, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
        Algebra.TensorProduct.lmul'_apply_tmul, mul_comm]
  have h1 : cocharT k k c = pullG gId := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    change laurentMap k (Algebra.ofId k k) (cocharAlg k c a) = (cocharBialgHom c) a
    rw [← cocharBialgHom_toAlgHom c]
    have hmap : laurentMap k (Algebra.ofId k k) = AlgHom.id k (GmHopf k) := by
      apply AlgHom.ext; intro f
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | single n r => exact AddMonoidAlgebra.mapAlgHom_single (Algebra.ofId k k) n r
    rw [hmap]; rfl
  have h2 : convPost k A (laurentConst k k) (cocharEval (k := k) c lam) = pullG gEv := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    rw [convPost_ofConv_apply]
    change laurentConst k k (laurentEvalT (k := k) k lam (cocharAlg k c a)) =
      laurentConst k k (laurentEvalT (k := k) k lam ((cocharBialgHom c) a))
    rw [← cocharBialgHom_toAlgHom c]; rfl
  change cocharT k k c * convPost k A (laurentConst k k) (cocharEval (k := k) c lam) * (cocharT k k c)⁻¹ = _
  rw [h1, h2, ← map_mul, hcomm, map_mul, mul_assoc, mul_inv_cancel, mul_one]

omit [IsAlgClosed k] in
/-- **Universal weight action of `cocharEval c lam` on `dynCoeff k c m a`**:
for any commutative `k`-algebra `T` and any `T`-point `g : WithConv (A →ₐ[k] T)`,
`(c(lam) · g · c(lam)⁻¹) (dynCoeff k c m a) = (lam : k) ^ m • g (dynCoeff k c m a)`. -/
lemma cocharEval_conj_dynCoeff {A T : Type u} [CommRing A] [HopfAlgebra k A]
    [CommRing T] [Algebra k T]
    (c : Cocharacter k (Spec[k] A)) (lam : kˣ) (m : ℤ) (a : A)
    (g : WithConv (A →ₐ[k] T)) :
    (convPost k A (Algebra.ofId k T) (cocharEval (k := k) c lam) * g *
      (convPost k A (Algebra.ofId k T) (cocharEval (k := k) c lam))⁻¹).ofConv (dynCoeff k c m a) =
      (lam : k) ^ m • g.ofConv (dynCoeff k c m a) := by
  let evT : GmHopf T →ₐ[k] T := laurentEvalT (k := k) T lam
  have h1 : convPost k A evT (cocharT k T c) =
      convPost k A (Algebra.ofId k T) (cocharEval (k := k) c lam) := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
    rw [convPost_ofConv_apply, convPost_ofConv_apply]
    change evT (laurentMap k (Algebra.ofId k T) (cocharAlg k c x)) =
      algebraMap k T (laurentEvalT (k := k) k lam (cocharAlg k c x))
    generalize cocharAlg k c x = f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single n r =>
      change evT (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k T) (AddMonoidAlgebra.single n r)) = _
      rw [AddMonoidAlgebra.mapAlgHom_single, laurentEvalT_single, laurentEvalT_single,
        smul_eq_mul, map_mul, Algebra.smul_def, Algebra.ofId_apply]
  have h2 : convPost k A evT (convPost k A (laurentConst k T) g) = g := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
    rw [convPost_ofConv_apply, convPost_ofConv_apply]
    change evT (AddMonoidAlgebra.single (0 : ℤ) (g.ofConv x)) = g.ofConv x
    rw [laurentEvalT_single, zpow_zero, one_smul]
  have horb_ev : convPost k A evT (orbitHom k T c g) =
      convPost k A (Algebra.ofId k T) (cocharEval (k := k) c lam) * g *
        (convPost k A (Algebra.ofId k T) (cocharEval (k := k) c lam))⁻¹ := by
    change convPost k A evT (cocharT k T c * convPost k A (laurentConst k T) g * (cocharT k T c)⁻¹) = _
    rw [map_mul, map_mul, map_inv, h1, h2]
  have horb_single : (orbitHom k T c g).ofConv (dynCoeff k c m a) =
      AddMonoidAlgebra.single m (g.ofConv (dynCoeff k c m a)) := by
    ext n
    rw [orbitHom_coeff, dynCoeff_comp, AddMonoidAlgebra.coeff_single]
    split_ifs with h
    · subst h; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm h)]
  rw [← horb_ev, convPost_ofConv_apply, horb_single, laurentEvalT_single]

/-- On a reduced finite-type Hopf algebra `A`, `conjAlgEquiv (cocharEval c lam)` scales
`dynCoeff k c m a` by `(lam : k) ^ m`. -/
lemma conjAlgEquiv_cocharEval_dynCoeff {A : Type u} [CommRing A] [_root_.IsReduced A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (c : Cocharacter k (Spec[k] A)) (lam : kˣ) (m : ℤ) (a : A) :
    conjAlgEquiv (cocharEval (k := k) c lam) (dynCoeff k c m a) =
      (lam : k) ^ m • dynCoeff k c m a := by
  apply sub_eq_zero.mp
  refine (isNilpotent_of_forall_algHom_eq_zero (k := k) fun h_alg => ?_).eq_zero
  let h : WithConv (A →ₐ[k] k) := WithConv.toConv h_alg
  rw [map_sub, map_smul, sub_eq_zero]
  have h1 := AlgHom.congr_fun (comp_conjAlgEquiv h (cocharEval (k := k) c lam)) (dynCoeff k c m a)
  change h.ofConv (conjAlgEquiv (cocharEval (k := k) c lam) (dynCoeff k c m a)) =
    (cocharEval (k := k) c lam * h * (cocharEval (k := k) c lam)⁻¹).ofConv (dynCoeff k c m a) at h1
  rw [h1]
  have h2 := cocharEval_conj_dynCoeff (k := k) (T := k) c lam m a h
  have hid : convPost k A (Algebra.ofId k k) (cocharEval (k := k) c lam) = cocharEval (k := k) c lam := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
    rw [convPost_ofConv_apply]; rfl
  rwa [hid] at h2

omit [IsAlgClosed k] in
/-- Relation between `cocharEval c.neg lam` and `(cocharEval c lam)⁻¹`. -/
lemma cocharEval_neg {A : Type u} [CommRing A] [HopfAlgebra k A]
    (c : Cocharacter k (Spec[k] A)) (lam : kˣ) :
    cocharEval (k := k) c.neg lam = (cocharEval (k := k) c lam)⁻¹ := by
  rw [← cocharEval_inv]
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  change laurentEvalT (k := k) k lam (cocharAlg k c.neg a) =
    laurentEvalT (k := k) k lam⁻¹ (cocharAlg k c a)
  rw [cocharAlg_neg, AlgHom.comp_apply]
  have hcomp : (laurentEvalT (k := k) k lam).comp (GmHopf.powAlgHom k (-1)) =
      laurentEvalT (k := k) k lam⁻¹ := by
    apply GmHopf.algHom_ext k
    simp only [AlgHom.comp_apply, GmHopf.powAlgHom_T_one]
    change laurentEvalT (k := k) k lam (AddMonoidAlgebra.single (-1 : ℤ) (1 : k)) =
      laurentEvalT (k := k) k lam⁻¹ (AddMonoidAlgebra.single (1 : ℤ) (1 : k))
    rw [laurentEvalT_single, laurentEvalT_single]
    simp [Units.val_inv_eq_inv_val]
  exact AlgHom.congr_fun hcomp (cocharAlg k c a)

/-- **Key commutator surjectivity on `U_B(c')`**: if `U = Spec (A ⧸ dynamicUnipotentIdeal k A c')`
is commutative and `lam' : kˣ` avoids the finitely many nonzero weight roots of unity of `c'`,
then `z ↦ c'(lam') * z * c'(lam')⁻¹ * z⁻¹` is surjective on `U(k)`. -/
private lemma commutator_map_surjective_dynamicUnipotent {A : Type u}
    [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (c' : Cocharacter k (Spec[k] A))
    (lam' : kˣ)
    (hlam' : ∀ (D : PointDerivation k A) (m : ℤ), m ≠ 0 →
      (lam' : k) ^ m = 1 → pdWeightProj c' m D = 0)
    (hU_comm : ∀ x y : WithConv ((A ⧸ dynamicUnipotentIdeal k A c') →ₐ[k] k), x * y = y * x) :
    let t := cocharEval (k := k) c' lam'
    ∀ u : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicUnipotentIdeal k A c') u →
      ∃ z : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicUnipotentIdeal k A c') z ∧
        t * z * t⁻¹ * z⁻¹ = u := by
  intro t
  let I_U := dynamicUnipotentIdeal k A c'
  let A_U := A ⧸ I_U
  have _ : IsDomain A_U := isDomain_dynamicUnipotent c'
  have _ : Algebra.FiniteType k A_U :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_U) Ideal.Quotient.mk_surjective
  -- `conjAlgEquiv t` preserves `I_U`.
  have hconj_IU : ∀ x ∈ I_U, conjAlgEquiv t x ∈ I_U := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ (⟨a, n, hn, rfl⟩ | ⟨a, rfl⟩)
      · rw [conjAlgEquiv_cocharEval_dynCoeff, Algebra.smul_def]
        exact I_U.mul_mem_left _ (Ideal.subset_span (Or.inl ⟨a, n, hn, rfl⟩))
      · rw [map_sub, conjAlgEquiv_cocharEval_dynCoeff, zpow_zero, one_smul, AlgEquiv.commutes]
        exact Ideal.subset_span (Or.inr ⟨a, rfl⟩)
    · rw [map_zero]; exact I_U.zero_mem
    · intro a b _ _ ha hb; rw [map_add]; exact I_U.add_mem ha hb
    · intro r a _ ha; rw [smul_eq_mul, map_mul]; exact I_U.mul_mem_left _ ha
  -- Descend `conjAlgEquiv t` to `conjU : A_U →ₐ[k] A_U`.
  let conjU : A_U →ₐ[k] A_U :=
    Ideal.Quotient.liftₐ I_U ((Ideal.Quotient.mkₐ k I_U).comp (conjAlgEquiv t).toAlgHom)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hconj_IU a ha))
  let emb : WithConv (A_U →ₐ[k] k) →* WithConv (A →ₐ[k] k) :=
    kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_U)
  have hemb_inj : Function.Injective emb := by
    intro x₁ x₂ h12
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact AlgHom.congr_fun (congrArg WithConv.ofConv h12) a
  have hconjU_emb : ∀ z : WithConv (A_U →ₐ[k] k),
      emb (WithConv.toConv (z.ofConv.comp conjU)) = t * emb z * t⁻¹ := fun z => by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    have h1 := AlgHom.congr_fun (comp_conjAlgEquiv (emb z) t) a
    exact h1
  -- Define `φ_alg : A_U →ₐ[k] A_U` inducing `z ↦ (z ∘ conjU) * z⁻¹`.
  let φ_alg : A_U →ₐ[k] A_U :=
    (WithConv.toConv conjU * (WithConv.toConv (AlgHom.id k A_U))⁻¹).ofConv
  have hφ_pt : ∀ z : WithConv (A_U →ₐ[k] k),
      WithConv.toConv (z.ofConv.comp φ_alg) = WithConv.toConv (z.ofConv.comp conjU) * z⁻¹ := fun z => by
    have h1 : WithConv.toConv (z.ofConv.comp φ_alg) =
        convPost k A_U z.ofConv (WithConv.toConv conjU * (WithConv.toConv (AlgHom.id k A_U))⁻¹) := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
      rw [convPost_ofConv_apply]; rfl
    rw [h1, map_mul, map_inv]
    congr 1
    · apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; rw [convPost_ofConv_apply]; rfl
    · congr 1; apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; rw [convPost_ofConv_apply]; rfl
  -- Upgrade `φ_alg` to `φ : A_U →ₐc[k] A_U` using `mkBialgHomOfKPointsIsMonHom`.
  let φ : A_U →ₐc[k] A_U :=
    mkBialgHomOfKPointsIsMonHom φ_alg
      (by
        apply hemb_inj
        rw [hφ_pt, map_mul, map_inv, hconjU_emb, map_one, mul_one, mul_inv_cancel, inv_one, mul_one])
      (fun x y => by
        have hconj_mul : WithConv.toConv ((x * y).ofConv.comp conjU) =
            WithConv.toConv (x.ofConv.comp conjU) * WithConv.toConv (y.ofConv.comp conjU) := by
          apply hemb_inj
          rw [map_mul, hconjU_emb, hconjU_emb, hconjU_emb, map_mul]; group
        rw [hφ_pt, hφ_pt, hφ_pt, hconj_mul, mul_inv_rev]
        -- Use commutativity of `U(k)`.
        have hc1 := hU_comm (WithConv.toConv (y.ofConv.comp conjU)) x⁻¹
        have hc2 := hU_comm y⁻¹ x⁻¹
        calc
          WithConv.toConv (x.ofConv.comp conjU) * WithConv.toConv (y.ofConv.comp conjU) * (y⁻¹ * x⁻¹)
              = WithConv.toConv (x.ofConv.comp conjU) * (WithConv.toConv (y.ofConv.comp conjU) * x⁻¹) * y⁻¹ := by
                rw [hc2]; group
          _ = WithConv.toConv (x.ofConv.comp conjU) * (x⁻¹ * WithConv.toConv (y.ofConv.comp conjU)) * y⁻¹ := by
                rw [hc1]
          _ = WithConv.toConv (x.ofConv.comp conjU) * x⁻¹ * (WithConv.toConv (y.ofConv.comp conjU) * y⁻¹) := by
                group)
  -- Show the differential of `φ` is injective.
  have hφ_surj : Function.Surjective (kPointsPullHom (k := k) φ) := by
    refine surjective_kPointsPullHom_of_injective_pointDerivation φ rfl fun D hD => ?_
    -- Pull `D.toDualAlgHom` back along `φ_alg`: since `D (φ x) = 0`, `D.toDualAlgHom ∘ φ_alg = 1`.
    have hD_dual1 : WithConv.toConv (D.toDualAlgHom.comp φ_alg) = 1 := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
      apply TrivSqZeroExt.ext
      · change TrivSqZeroExt.fst (D.toDualAlgHom (φ x)) = Coalgebra.counit (R := k) x
        rw [D.toDualAlgHom_fst]
        exact LinearMap.congr_fun φ.counit_comp x
      · change TrivSqZeroExt.snd (D.toDualAlgHom (φ x)) = 0
        rw [D.toDualAlgHom_snd]; exact hD x
    have hD_split : WithConv.toConv (D.toDualAlgHom.comp φ_alg) =
        WithConv.toConv (D.toDualAlgHom.comp conjU) * (WithConv.toConv D.toDualAlgHom)⁻¹ := by
      have h1 : WithConv.toConv (D.toDualAlgHom.comp φ_alg) =
          convPost k A_U D.toDualAlgHom (WithConv.toConv conjU * (WithConv.toConv (AlgHom.id k A_U))⁻¹) := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
        rw [convPost_ofConv_apply]; rfl
      rw [h1, map_mul, map_inv]
      congr 1
      · apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; rw [convPost_ofConv_apply]; rfl
      · congr 1; apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; rw [convPost_ofConv_apply]; rfl
    have hD_conj_eq : WithConv.toConv (D.toDualAlgHom.comp conjU) = WithConv.toConv D.toDualAlgHom :=
      mul_inv_eq_one.mp (hD_split.symm.trans hD_dual1)
    -- Pull `D` to `E : PointDerivation k A`.
    let E : PointDerivation k A :=
      { toLinearMap := D.toLinearMap.comp (Ideal.Quotient.mkₐ k I_U).toLinearMap
        leibniz := fun a₁ a₂ => by
          change D (Ideal.Quotient.mk I_U (a₁ * a₂)) = _
          rw [map_mul, D.apply_mul, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]; rfl }
    have hE_kill : E ∈ pointDerivationKill (k := k) I_U := fun a ha => by
      change D (Ideal.Quotient.mk I_U a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have hE_proj0 : ∀ m : ℤ, pdWeightProj c' m E = 0 := fun m => by
      by_cases hm0 : m ≤ 0
      · exact (mem_pointDerivationKill_dynamicUnipotent_iff c' E).mp hE_kill m hm0
      · have hm_ne : m ≠ 0 := by omega
        by_cases hlam1 : (lam' : k) ^ m = 1
        · exact hlam' E m hm_ne hlam1
        · ext a
          have hval := congrArg (fun f : A_U →ₐ[k] DualNumber k =>
            TrivSqZeroExt.snd (f (Ideal.Quotient.mk I_U (dynCoeff k c' m a))))
            (congrArg WithConv.ofConv hD_conj_eq)
          simp only [AlgHom.comp_apply, D.toDualAlgHom_snd] at hval
          have hconj_mk : conjU (Ideal.Quotient.mk I_U (dynCoeff k c' m a)) =
              (lam' : k) ^ m • Ideal.Quotient.mk I_U (dynCoeff k c' m a) := by
            change Ideal.Quotient.mk I_U (conjAlgEquiv t (dynCoeff k c' m a)) = _
            rw [conjAlgEquiv_cocharEval_dynCoeff]; rfl
          rw [hconj_mk, map_smul, smul_eq_mul] at hval
          have hsub : ((lam' : k) ^ m - 1) * pdWeightProj c' m E a = 0 := by
            rw [pdWeightProj_apply]; change ((lam' : k) ^ m - 1) * D (Ideal.Quotient.mk I_U (dynCoeff k c' m a)) = 0
            linear_combination hval
          exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hlam1)
    obtain ⟨S', hS'⟩ := exists_finset_pdWeightProj_eq_zero (k := k) (A := A) c'
    have hE0 : E = 0 := by
      rw [← pdWeightProj_sum c' hS' E]
      exact Finset.sum_eq_zero fun m _ => hE_proj0 m
    ext z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact congrArg (fun F : PointDerivation k A => F a) hE0
  -- Conclude surjectivity on `U(k)`.
  intro u hu
  let uU : WithConv (A_U →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_U u.ofConv hu)
  obtain ⟨zU, hzU⟩ := hφ_surj uU
  refine ⟨emb zU, fun a ha => ?_, ?_⟩
  · change zU.ofConv (Ideal.Quotient.mk I_U a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · have h1 : emb (kPointsPullHom (k := k) φ zU) = emb uU := congrArg emb hzU
    have huU : emb uU = u := by apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
    rw [huU] at h1
    have hL : emb (kPointsPullHom (k := k) φ zU) = t * emb zU * t⁻¹ * (emb zU)⁻¹ := by
      change emb (WithConv.toConv (zU.ofConv.comp φ_alg)) = _
      rw [hφ_pt, map_mul, map_inv, hconjU_emb]
    exact hL.symm.trans h1

/-- Every `k`-point of `U_B(c)` in a connected solvable group `B = Spec A` is unipotent, hence
`unipotentPartIdeal k A ≤ dynamicUnipotentIdeal k A c`. -/
private lemma unipotentPartIdeal_le_dynamicUnipotentIdeal_of_solvable {A : Type u}
    [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hsolv : Group.IsSolvable (WithConv (A →ₐ[k] k)))
    (c : Cocharacter k (Spec[k] A)) :
    unipotentPartIdeal k A ≤ dynamicUnipotentIdeal k A c := by
  let Iu := unipotentPartIdeal k A
  let I_U := dynamicUnipotentIdeal k A c
  have _ : IsDomain (A ⧸ I_U) := isDomain_dynamicUnipotent c
  have _ : Algebra.FiniteType k (A ⧸ I_U) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_U) Ideal.Quotient.mk_surjective
  obtain ⟨hIu_hopf, hIu_red, hIu_kills, _, _, _, _⟩ := unipotentPartIdeal_properties_of_solvable (k := k) (A := A) hsolv
  obtain ⟨_, AQ, _, _, _, _, inclQ, _, hAQ_split, _, _, hQ_ker, _⟩ :=
    isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable (k := k) (A := A) hsolv
  obtain ⟨rQ, ⟨eQ⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus ((isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hAQ_split)
  -- Every `k`-point `u` of `A ⧸ I_U` is unipotent (its image in the torus `Q` is `1`).
  have hall_unip : ∀ u : WithConv (A →ₐ[k] k), KillsIdeal k A I_U u → IsUnipotentPoint u := by
    intro u hu
    have hu_mem : u ∈ uniSubgroup k k c := (killsIdeal_unipotent_iff k u).mp hu
    obtain ⟨ψ, hψ_zero, hψ_poly⟩ := hu_mem
    -- Pull `ψ` and `orbitHom` to `AQ` (which is cocommutative since `AQ ≃ₐc[k] DiagHopf k (DiagM rQ)`).
    let pullGm : WithConv (A →ₐ[k] GmHopf k) →* WithConv (AQ →ₐ[k] GmHopf k) :=
      { toFun := fun g => WithConv.toConv (g.ofConv.comp inclQ.toAlgHom)
        map_one' := by
          apply WithConv.ext; apply AlgHom.ext; intro q
          change algebraMap k (GmHopf k) (Coalgebra.counit (R := k) (inclQ q)) =
            algebraMap k (GmHopf k) (Coalgebra.counit (R := k) q)
          exact congrArg (algebraMap k (GmHopf k)) (LinearMap.congr_fun inclQ.counit_comp q)
        map_mul' := fun g₁ g₂ => by
          apply WithConv.ext; apply AlgHom.ext; intro q
          have h1 := LinearMap.congr_fun inclQ.map_comp_comul q
          simp only [LinearMap.comp_apply] at h1
          change TensorProduct.map inclQ.toLinearMap inclQ.toLinearMap (Coalgebra.comul (R := k) q) =
            Coalgebra.comul (R := k) (inclQ q) at h1
          change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map g₁.ofConv g₂.ofConv)
            (Coalgebra.comul (R := k) (inclQ q))) =
            (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map
              (g₁.ofConv.comp inclQ.toAlgHom) (g₂.ofConv.comp inclQ.toAlgHom))
              (Coalgebra.comul (R := k) q))
          rw [← h1]
          have h2 : (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
              (TensorProduct.map g₁.ofConv.toLinearMap g₂.ofConv.toLinearMap ∘ₗ
                TensorProduct.map inclQ.toLinearMap inclQ.toLinearMap) =
              (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                TensorProduct.map (g₁.ofConv.comp inclQ.toAlgHom).toLinearMap
                  (g₂.ofConv.comp inclQ.toAlgHom).toLinearMap := by
            apply TensorProduct.ext'; intro x y; rfl
          exact LinearMap.congr_fun h2 (Coalgebra.comul (R := k) q) }
    have hAQ_comm : ∀ g₁ g₂ : WithConv (AQ →ₐ[k] GmHopf k), g₁ * g₂ = g₂ * g₁ := by
      intro g₁ g₂
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro q
      rw [← eQ.symm_apply_apply q]
      generalize eQ q = f
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | single v r =>
        have hcom_f : Coalgebra.comul (R := k) (AddMonoidAlgebra.single v r) =
            r • (AddMonoidAlgebra.single v (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single v (1 : k)) := by
          have hsr : AddMonoidAlgebra.single v r = r • AddMonoidAlgebra.single v (1 : k) := by
            rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hsr, map_smul, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
            Algebra.TensorProduct.one_def, TensorProduct.map_tmul]; rfl
        have hcom : Coalgebra.comul (R := k) (eQ.symm (AddMonoidAlgebra.single v r)) =
            r • (eQ.symm (AddMonoidAlgebra.single v (1 : k)) ⊗ₜ[k]
              eQ.symm (AddMonoidAlgebra.single v (1 : k))) := by
          have h1 := LinearMap.congr_fun eQ.symm.toBialgHom.map_comp_comul (AddMonoidAlgebra.single v r)
          simp only [LinearMap.comp_apply] at h1
          change TensorProduct.map eQ.symm.toBialgHom.toLinearMap eQ.symm.toBialgHom.toLinearMap
            (Coalgebra.comul (R := k) (AddMonoidAlgebra.single v r)) =
            Coalgebra.comul (R := k) (eQ.symm (AddMonoidAlgebra.single v r)) at h1
          rw [← h1, hcom_f, map_smul, TensorProduct.map_tmul]; rfl
        change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map g₁.ofConv g₂.ofConv)
          (Coalgebra.comul (R := k) (eQ.symm (AddMonoidAlgebra.single v r)))) =
          (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map g₂.ofConv g₁.ofConv)
          (Coalgebra.comul (R := k) (eQ.symm (AddMonoidAlgebra.single v r))))
        rw [hcom, map_smul, map_smul, map_smul, map_smul, Algebra.TensorProduct.map_tmul,
          Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
          Algebra.TensorProduct.lmul'_apply_tmul, mul_comm]
    have hconst : pullGm (convPost k A (polyT k k) ψ) =
        pullGm (convPost k A (laurentConst k k) u) := by
      rw [hψ_poly]
      change pullGm (cocharT k k c * convPost k A (laurentConst k k) u * (cocharT k k c)⁻¹) = _
      rw [map_mul, map_mul, map_inv, hAQ_comm (pullGm (cocharT k k c)), mul_assoc, mul_inv_cancel, mul_one]
    -- Therefore `(ψ.ofConv ∘ inclQ) q` is a constant polynomial equal to `u (inclQ q)`.
    have hq1 : kPointsPullHom (k := k) inclQ u = 1 := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro q
      have hp_eq := AlgHom.congr_fun (congrArg WithConv.ofConv hconst) q
      change (convPost k A (polyT k k) ψ).ofConv (inclQ q) =
        (convPost k A (laurentConst k k) u).ofConv (inclQ q) at hp_eq
      rw [convPost_ofConv_apply, convPost_ofConv_apply] at hp_eq
      change polyToLaurent k (ψ.ofConv (inclQ q)) = laurentConst k k (u.ofConv (inclQ q)) at hp_eq
      have hpoly_eq : ψ.ofConv (inclQ q) = Polynomial.C (u.ofConv (inclQ q)) := by
        ext n
        change (ψ.ofConv (inclQ q)).coeff n = (Polynomial.C (u.ofConv (inclQ q))).coeff n
        have hcoeff := congrArg (fun f : GmHopf k => f.coeff (n : ℤ)) hp_eq
        have hL : (polyToLaurent k (ψ.ofConv (inclQ q))).coeff (n : ℤ) = (ψ.ofConv (inclQ q)).coeff n := by
          generalize ψ.ofConv (inclQ q) = p
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ h₁ h₂ =>
            rw [map_add, AddMonoidAlgebra.coeff_add, add_apply, Polynomial.coeff_add, h₁, h₂]
          | monomial m a =>
            change (Polynomial.aeval (AddMonoidAlgebra.single (1 : ℤ) (1 : k))
              (Polynomial.monomial m a)).coeff (n : ℤ) = (Polynomial.monomial m a).coeff n
            rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
              AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one,
              AddMonoidAlgebra.single_mul_single, zero_add, mul_one, Polynomial.coeff_monomial,
              AddMonoidAlgebra.coeff_single]
            by_cases hmn : m = n
            · subst hmn; simp
            · simp [hmn]
        rw [hL, laurentConst_coeff] at hcoeff
        rw [hcoeff, Polynomial.coeff_C]
        split_ifs with h1 h2
        · rfl
        · omega
        · omega
        · rfl
      have h0 := AlgHom.congr_fun (congrArg WithConv.ofConv (MonoidHom.mem_ker.mp hψ_zero)) (inclQ q)
      rw [convPost_ofConv_apply] at h0
      change Polynomial.eval 0 (ψ.ofConv (inclQ q)) = Coalgebra.counit (R := k) (inclQ q) at h0
      rw [hpoly_eq, Polynomial.eval_C] at h0
      change u.ofConv (inclQ q) = Coalgebra.counit (R := k) q
      rw [h0]
      exact LinearMap.congr_fun inclQ.counit_comp q
    exact (hQ_ker u).mp hq1
  -- Since `A ⧸ I_U` is reduced, `Iu ≤ I_U`.
  intro a ha
  have hnil : IsNilpotent (Ideal.Quotient.mk I_U a) := by
    refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
    let u : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k I_U))
    have hu : KillsIdeal k A I_U u := fun x hx => by
      change f (Ideal.Quotient.mk I_U x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    exact (hIu_kills u).mpr (hall_unip u hu) a ha
  exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero

/-- Abstract surjectivity of the triple multiplication map `Spec B₁ × Spec B₂ × Spec B₃ → Spec Au`
for a commutative connected affine group `Spec Au` when `algDim B₁ + algDim B₂ + algDim B₃ = algDim Au`
and the sum of the three pushed-forward tangent spaces is direct (injective). -/
private lemma surj_triple_mul_comm {Au B₁ B₂ B₃ : Type u}
    [CommRing Au] [IsDomain Au] [HopfAlgebra k Au] [Algebra.FiniteType k Au]
    [CommRing B₁] [IsDomain B₁] [HopfAlgebra k B₁] [Algebra.FiniteType k B₁]
    [CommRing B₂] [IsDomain B₂] [HopfAlgebra k B₂] [Algebra.FiniteType k B₂]
    [CommRing B₃] [IsDomain B₃] [HopfAlgebra k B₃] [Algebra.FiniteType k B₃]
    (hAu_comm : ∀ x y : WithConv (Au →ₐ[k] k), x * y = y * x)
    (π₁ : Au →ₐc[k] B₁) (π₂ : Au →ₐc[k] B₂) (π₃ : Au →ₐc[k] B₃)
    (hdim : algDim B₁ + algDim B₂ + algDim B₃ = algDim Au)
    (hlie_inj : ∀ (E₁ : PointDerivation k B₁) (E₂ : PointDerivation k B₂) (E₃ : PointDerivation k B₃),
      (∀ x : Au, E₁ (π₁ x) + E₂ (π₂ x) + E₃ (π₃ x) = 0) → E₁ = 0 ∧ E₂ = 0 ∧ E₃ = 0) :
    ∀ w : WithConv (Au →ₐ[k] k),
      ∃ (x₁ : WithConv (B₁ →ₐ[k] k)) (x₂ : WithConv (B₂ →ₐ[k] k)) (x₃ : WithConv (B₃ →ₐ[k] k)),
        w = kPointsPullHom (k := k) π₁ x₁ * kPointsPullHom (k := k) π₂ x₂ * kPointsPullHom (k := k) π₃ x₃ := by
  have _ : Algebra.FiniteType k (TensorProduct k B₁ B₂) := algebraFiniteType_tensorProduct (k := k)
  have _ : Algebra.FiniteType k (TensorProduct k (TensorProduct k B₁ B₂) B₃) :=
    algebraFiniteType_tensorProduct (k := k)
  have _ : IsDomain (TensorProduct k B₁ B₂) := isDomain_tensorProduct_of_isAlgClosed
  have _ : IsDomain (TensorProduct k (TensorProduct k B₁ B₂) B₃) :=
    isDomain_tensorProduct_of_isAlgClosed
  have hdimC : algDim Au = algDim (TensorProduct k (TensorProduct k B₁ B₂) B₃) := by
    rw [algDim_tensorProduct (k := k), algDim_tensorProduct (k := k), hdim]
  -- Helper: `includeLeft` and `includeRight` are `BialgHom`s.
  let incL : ∀ {X Y : Type u} [CommRing X] [HopfAlgebra k X] [CommRing Y] [HopfAlgebra k Y],
      X →ₐc[k] TensorProduct k X Y := fun {X Y} _ _ _ _ =>
    { __ := Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := X) (B := Y)
      map_smul' := map_smul (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := X) (B := Y))
      counit_comp := by
        apply LinearMap.ext; intro x
        change Coalgebra.counit (R := k) (x ⊗ₜ[k] (1 : Y)) = Coalgebra.counit (R := k) x
        simp [Bialgebra.counit_one]
      map_comp_comul := by
        apply LinearMap.ext; intro x
        simp only [LinearMap.comp_apply]
        change TensorProduct.map (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := X) (B := Y)).toLinearMap
            (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := X) (B := Y)).toLinearMap
            (Coalgebra.comul (R := k) x) =
          Coalgebra.comul (R := k) (x ⊗ₜ[k] (1 : Y))
        rw [TensorProduct.comul_def, LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.map_tmul,
          Bialgebra.comul_one, Algebra.TensorProduct.one_def]
        generalize Coalgebra.comul (R := k) x = z
        induction z using TensorProduct.inductionOn with
        | tmul x₁ x₂ =>
          simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
            Algebra.TensorProduct.includeLeft_apply]
          rfl
        | add z₁ z₂ h₁ h₂ =>
          rw [map_add, TensorProduct.add_tmul, map_add, h₁, h₂] }
  let incR : ∀ {X Y : Type u} [CommRing X] [HopfAlgebra k X] [CommRing Y] [HopfAlgebra k Y],
      Y →ₐc[k] TensorProduct k X Y := fun {X Y} _ _ _ _ =>
    { __ := Algebra.TensorProduct.includeRight (R := k) (A := X) (B := Y)
      map_smul' := map_smul (Algebra.TensorProduct.includeRight (R := k) (A := X) (B := Y))
      counit_comp := by
        apply LinearMap.ext; intro y
        change Coalgebra.counit (R := k) ((1 : X) ⊗ₜ[k] y) = Coalgebra.counit (R := k) y
        simp [Bialgebra.counit_one]
      map_comp_comul := by
        apply LinearMap.ext; intro y
        simp only [LinearMap.comp_apply]
        change TensorProduct.map (Algebra.TensorProduct.includeRight (R := k) (A := X) (B := Y)).toLinearMap
            (Algebra.TensorProduct.includeRight (R := k) (A := X) (B := Y)).toLinearMap
            (Coalgebra.comul (R := k) y) =
          Coalgebra.comul (R := k) ((1 : X) ⊗ₜ[k] y)
        rw [TensorProduct.comul_def, LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.map_tmul,
          Bialgebra.comul_one, Algebra.TensorProduct.one_def]
        generalize Coalgebra.comul (R := k) y = z
        induction z using TensorProduct.inductionOn with
        | tmul y₁ y₂ =>
          simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
            Algebra.TensorProduct.includeRight_apply]
          rfl
        | add z₁ z₂ h₁ h₂ =>
          rw [map_add, TensorProduct.tmul_add, map_add, h₁, h₂] }
  let ι₁ : B₁ →ₐc[k] TensorProduct k (TensorProduct k B₁ B₂) B₃ :=
    (incL (X := TensorProduct k B₁ B₂) (Y := B₃)).comp (incL (X := B₁) (Y := B₂))
  let ι₂ : B₂ →ₐc[k] TensorProduct k (TensorProduct k B₁ B₂) B₃ :=
    (incL (X := TensorProduct k B₁ B₂) (Y := B₃)).comp (incR (X := B₁) (Y := B₂))
  let ι₃ : B₃ →ₐc[k] TensorProduct k (TensorProduct k B₁ B₂) B₃ :=
    incR (X := TensorProduct k B₁ B₂) (Y := B₃)
  let f₁ : Au →ₐc[k] TensorProduct k (TensorProduct k B₁ B₂) B₃ := ι₁.comp π₁
  let f₂ : Au →ₐc[k] TensorProduct k (TensorProduct k B₁ B₂) B₃ := ι₂.comp π₂
  let f₃ : Au →ₐc[k] TensorProduct k (TensorProduct k B₁ B₂) B₃ := ι₃.comp π₃
  let g₁ : WithConv (Au →ₐ[k] TensorProduct k (TensorProduct k B₁ B₂) B₃) := WithConv.toConv f₁.toAlgHom
  let g₂ : WithConv (Au →ₐ[k] TensorProduct k (TensorProduct k B₁ B₂) B₃) := WithConv.toConv f₂.toAlgHom
  let g₃ : WithConv (Au →ₐ[k] TensorProduct k (TensorProduct k B₁ B₂) B₃) := WithConv.toConv f₃.toAlgHom
  let φ_alg : Au →ₐ[k] TensorProduct k (TensorProduct k B₁ B₂) B₃ := (g₁ * g₂ * g₃).ofConv
  have hφ_eval : ∀ x : WithConv (TensorProduct k (TensorProduct k B₁ B₂) B₃ →ₐ[k] k),
      WithConv.toConv (x.ofConv.comp φ_alg) =
        kPointsPullHom (k := k) f₁ x * kPointsPullHom (k := k) f₂ x * kPointsPullHom (k := k) f₃ x := fun x => by
    have h1 : WithConv.toConv (x.ofConv.comp φ_alg) = convPost k Au x.ofConv (g₁ * g₂ * g₃) := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro z; rw [convPost_ofConv_apply]; rfl
    rw [h1, map_mul, map_mul]
    congr 1
    · congr 1
      · apply WithConv.ofConv_injective; apply AlgHom.ext; intro z; rw [convPost_ofConv_apply]; rfl
      · apply WithConv.ofConv_injective; apply AlgHom.ext; intro z; rw [convPost_ofConv_apply]; rfl
    · apply WithConv.ofConv_injective; apply AlgHom.ext; intro z; rw [convPost_ofConv_apply]; rfl
  let φ : Au →ₐc[k] TensorProduct k (TensorProduct k B₁ B₂) B₃ :=
    mkBialgHomOfKPointsIsMonHom φ_alg
      (by rw [hφ_eval, map_one, map_one, map_one, one_mul, one_mul])
      (fun x y => by
        rw [hφ_eval, hφ_eval, hφ_eval, map_mul, map_mul, map_mul]
        generalize kPointsPullHom (k := k) f₁ x = a₁
        generalize kPointsPullHom (k := k) f₁ y = b₁
        generalize kPointsPullHom (k := k) f₂ x = a₂
        generalize kPointsPullHom (k := k) f₂ y = b₂
        generalize kPointsPullHom (k := k) f₃ x = a₃
        generalize kPointsPullHom (k := k) f₃ y = b₃
        calc
          a₁ * b₁ * (a₂ * b₂) * (a₃ * b₃)
              = a₁ * (b₁ * a₂) * b₂ * a₃ * b₃ := by group
          _ = a₁ * (a₂ * b₁) * b₂ * a₃ * b₃ := by rw [hAu_comm b₁ a₂]
          _ = a₁ * a₂ * (b₁ * b₂ * a₃) * b₃ := by group
          _ = a₁ * a₂ * (a₃ * (b₁ * b₂)) * b₃ := by rw [hAu_comm (b₁ * b₂) a₃]
          _ = a₁ * a₂ * a₃ * (b₁ * b₂ * b₃) := by group)
  have hφ_surj : Function.Surjective (kPointsPullHom (k := k) φ) := by
    refine surjective_kPointsPullHom_of_injective_pointDerivation φ hdimC fun D hD => ?_
    let D₁ : PointDerivation k B₁ :=
      { toLinearMap := D.toLinearMap.comp ι₁.toLinearMap
        leibniz := fun a₁ a₂ => by
          change D (ι₁ (a₁ * a₂)) = _
          rw [map_mul, D.apply_mul]
          have hε₁ := LinearMap.congr_fun ι₁.counit_comp a₁
          have hε₂ := LinearMap.congr_fun ι₁.counit_comp a₂
          change Coalgebra.counit (R := k) (ι₁ a₁) = Coalgebra.counit (R := k) a₁ at hε₁
          change Coalgebra.counit (R := k) (ι₁ a₂) = Coalgebra.counit (R := k) a₂ at hε₂
          rw [hε₁, hε₂]; rfl }
    let D₂ : PointDerivation k B₂ :=
      { toLinearMap := D.toLinearMap.comp ι₂.toLinearMap
        leibniz := fun a₁ a₂ => by
          change D (ι₂ (a₁ * a₂)) = _
          rw [map_mul, D.apply_mul]
          have hε₁ := LinearMap.congr_fun ι₂.counit_comp a₁
          have hε₂ := LinearMap.congr_fun ι₂.counit_comp a₂
          change Coalgebra.counit (R := k) (ι₂ a₁) = Coalgebra.counit (R := k) a₁ at hε₁
          change Coalgebra.counit (R := k) (ι₂ a₂) = Coalgebra.counit (R := k) a₂ at hε₂
          rw [hε₁, hε₂]; rfl }
    let D₃ : PointDerivation k B₃ :=
      { toLinearMap := D.toLinearMap.comp ι₃.toLinearMap
        leibniz := fun a₁ a₂ => by
          change D (ι₃ (a₁ * a₂)) = _
          rw [map_mul, D.apply_mul]
          have hε₁ := LinearMap.congr_fun ι₃.counit_comp a₁
          have hε₂ := LinearMap.congr_fun ι₃.counit_comp a₂
          change Coalgebra.counit (R := k) (ι₃ a₁) = Coalgebra.counit (R := k) a₁ at hε₁
          change Coalgebra.counit (R := k) (ι₃ a₂) = Coalgebra.counit (R := k) a₂ at hε₂
          rw [hε₁, hε₂]; rfl }
    let E₁ : PointDerivation k Au :=
      { toLinearMap := D₁.toLinearMap.comp π₁.toLinearMap
        leibniz := fun a₁ a₂ => by
          change D₁ (π₁ (a₁ * a₂)) = _
          rw [map_mul, D₁.apply_mul]
          have hε₁ := LinearMap.congr_fun π₁.counit_comp a₁
          have hε₂ := LinearMap.congr_fun π₁.counit_comp a₂
          change Coalgebra.counit (R := k) (π₁ a₁) = Coalgebra.counit (R := k) a₁ at hε₁
          change Coalgebra.counit (R := k) (π₁ a₂) = Coalgebra.counit (R := k) a₂ at hε₂
          rw [hε₁, hε₂]; rfl }
    let E₂ : PointDerivation k Au :=
      { toLinearMap := D₂.toLinearMap.comp π₂.toLinearMap
        leibniz := fun a₁ a₂ => by
          change D₂ (π₂ (a₁ * a₂)) = _
          rw [map_mul, D₂.apply_mul]
          have hε₁ := LinearMap.congr_fun π₂.counit_comp a₁
          have hε₂ := LinearMap.congr_fun π₂.counit_comp a₂
          change Coalgebra.counit (R := k) (π₂ a₁) = Coalgebra.counit (R := k) a₁ at hε₁
          change Coalgebra.counit (R := k) (π₂ a₂) = Coalgebra.counit (R := k) a₂ at hε₂
          rw [hε₁, hε₂]; rfl }
    let E₃ : PointDerivation k Au :=
      { toLinearMap := D₃.toLinearMap.comp π₃.toLinearMap
        leibniz := fun a₁ a₂ => by
          change D₃ (π₃ (a₁ * a₂)) = _
          rw [map_mul, D₃.apply_mul]
          have hε₁ := LinearMap.congr_fun π₃.counit_comp a₁
          have hε₂ := LinearMap.congr_fun π₃.counit_comp a₂
          change Coalgebra.counit (R := k) (π₃ a₁) = Coalgebra.counit (R := k) a₁ at hε₁
          change Coalgebra.counit (R := k) (π₃ a₂) = Coalgebra.counit (R := k) a₂ at hε₂
          rw [hε₁, hε₂]; rfl }
    have hdual : WithConv.toConv (D.toDualAlgHom.comp φ_alg) =
        WithConv.toConv E₁.toDualAlgHom * WithConv.toConv E₂.toDualAlgHom * WithConv.toConv E₃.toDualAlgHom := by
      have h1 : WithConv.toConv (D.toDualAlgHom.comp φ_alg) = convPost k Au D.toDualAlgHom (g₁ * g₂ * g₃) := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rw [convPost_ofConv_apply]; rfl
      rw [h1, map_mul, map_mul]
      congr 1
      · congr 1
        · apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
          rw [convPost_ofConv_apply]; apply TrivSqZeroExt.ext
          · simp only [g₁, D.toDualAlgHom_fst, PointDerivation.toDualAlgHom_fst]
            exact LinearMap.congr_fun f₁.counit_comp a
          · simp only [g₁, D.toDualAlgHom_snd, PointDerivation.toDualAlgHom_snd]; rfl
        · apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
          rw [convPost_ofConv_apply]; apply TrivSqZeroExt.ext
          · simp only [g₂, D.toDualAlgHom_fst, PointDerivation.toDualAlgHom_fst]
            exact LinearMap.congr_fun f₂.counit_comp a
          · simp only [g₂, D.toDualAlgHom_snd, PointDerivation.toDualAlgHom_snd]; rfl
      · apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
        rw [convPost_ofConv_apply]; apply TrivSqZeroExt.ext
        · simp only [g₃, D.toDualAlgHom_fst, PointDerivation.toDualAlgHom_fst]
          exact LinearMap.congr_fun f₃.counit_comp a
        · simp only [g₃, D.toDualAlgHom_snd, PointDerivation.toDualAlgHom_snd]; rfl
    rw [← PointDerivation.toDualAlgHom_add, ← PointDerivation.toDualAlgHom_add] at hdual
    have hsum0 : ∀ a : Au, D₁ (π₁ a) + D₂ (π₂ a) + D₃ (π₃ a) = 0 := fun a => by
      have h := congrArg (fun f : Au →ₐ[k] DualNumber k => TrivSqZeroExt.snd (f a))
        (congrArg WithConv.ofConv hdual)
      simp only [AlgHom.comp_apply, D.toDualAlgHom_snd, PointDerivation.toDualAlgHom_snd] at h
      exact h.symm.trans (hD a)
    obtain ⟨hD₁0, hD₂0, hD₃0⟩ := hlie_inj D₁ D₂ D₃ hsum0
    ext z
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => rw [map_add, h₁, h₂]; simp
    | tmul w₁₂ w₃ =>
      have hD3 : D ((1 : TensorProduct k B₁ B₂) ⊗ₜ[k] w₃) = 0 :=
        congrArg (fun F : PointDerivation k B₃ => F w₃) hD₃0
      have hD12 : D (w₁₂ ⊗ₜ[k] (1 : B₃)) = 0 := by
        induction w₁₂ using TensorProduct.inductionOn with
        | add u₁ u₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, h₁, h₂, add_zero]
        | tmul w₁ w₂ =>
          have hsp2 : (w₁ ⊗ₜ[k] w₂) ⊗ₜ[k] (1 : B₃) =
              ((w₁ ⊗ₜ[k] (1 : B₂)) ⊗ₜ[k] (1 : B₃)) * (((1 : B₁) ⊗ₜ[k] w₂) ⊗ₜ[k] (1 : B₃)) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
              mul_one, one_mul, mul_one]
          rw [hsp2, D.apply_mul]
          have hD1 : D ((w₁ ⊗ₜ[k] (1 : B₂)) ⊗ₜ[k] (1 : B₃)) = 0 :=
            congrArg (fun F : PointDerivation k B₁ => F w₁) hD₁0
          have hD2 : D (((1 : B₁) ⊗ₜ[k] w₂) ⊗ₜ[k] (1 : B₃)) = 0 :=
            congrArg (fun F : PointDerivation k B₂ => F w₂) hD₂0
          rw [hD1, hD2, zero_mul, mul_zero, add_zero]
      have hsplit : w₁₂ ⊗ₜ[k] w₃ = (w₁₂ ⊗ₜ[k] (1 : B₃)) * ((1 : TensorProduct k B₁ B₂) ⊗ₜ[k] w₃) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hsplit, D.apply_mul, hD12, hD3, zero_mul, mul_zero, add_zero]; rfl
  intro w
  obtain ⟨x, hx⟩ := hφ_surj w
  refine ⟨kPointsPullHom (k := k) ι₁ x, kPointsPullHom (k := k) ι₂ x, kPointsPullHom (k := k) ι₃ x, ?_⟩
  rw [← hx]
  exact hφ_eval x

/-- **Triangular decomposition of commutative `B_u`**: when `B = Spec A` is connected solvable with
commutative unipotent part `B_u`, and `c : 𝔾_m → B` is a cocharacter whose dynamic Levi
`L_B(c) = C_B(T₁)` contains a maximal torus `T₁`, every `w ∈ B_u(k)` factors as
`w = u⁻ * z₀ * u⁺` with `u⁻ ∈ U_B(-c)(k)`, `z₀ ∈ L_B(c)(k) ∩ B_u(k)`, `u⁺ ∈ U_B(c)(k)`. -/
private lemma unipotent_decomp_of_comm_unipotent {A : Type u}
    [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hsolv : Group.IsSolvable (WithConv (A →ₐ[k] k)))
    (hU_comm : ∀ x y : WithConv (A →ₐ[k] k), IsUnipotentPoint x → IsUnipotentPoint y → x * y = y * x)
    (c : Cocharacter k (Spec[k] A))
    (I₁ : Ideal A) [I₁.IsHopfIdeal k] [IsDomain (A ⧸ I₁)]
    (hT₁ : IsTorus k (Spec[k] (A ⧸ I₁)))
    (hdim₁ : algDim (A ⧸ I₁) = algDim A - algDim (A ⧸ unipotentPartIdeal k A))
    (hIL_le_I₁ : dynamicLeviIdeal k A c ≤ I₁) :
    ∀ w : WithConv (A →ₐ[k] k), IsUnipotentPoint w →
      ∃ u_m z₀ u_p : WithConv (A →ₐ[k] k),
        KillsIdeal k A (dynamicUnipotentIdeal k A c.neg) u_m ∧
        KillsIdeal k A (dynamicLeviIdeal k A c) z₀ ∧ IsUnipotentPoint z₀ ∧
        KillsIdeal k A (dynamicUnipotentIdeal k A c) u_p ∧
        w = u_m * z₀ * u_p := by
  let Iu := unipotentPartIdeal k A
  have ⟨hIu_hopf, hIu_red, hIu_kills, _, _, _, _⟩ := unipotentPartIdeal_properties_of_solvable (k := k) (A := A) hsolv
  have _ : IsDomain (A ⧸ Iu) := isDomain_unipotentPartIdeal_of_solvable (k := k) (A := A) hsolv
  have _ : Algebra.FiniteType k (A ⧸ Iu) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Iu) Ideal.Quotient.mk_surjective
  let I_Um := dynamicUnipotentIdeal k A c.neg
  let I_L := dynamicLeviIdeal k A c
  let I_Up := dynamicUnipotentIdeal k A c
  have _ : IsDomain (A ⧸ I_Um) := isDomain_dynamicUnipotent c.neg
  have _ : IsDomain (A ⧸ I_L) := isDomain_dynamicLevi c
  have _ : IsDomain (A ⧸ I_Up) := isDomain_dynamicUnipotent c
  have _ : Algebra.FiniteType k (A ⧸ I_Um) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Um) Ideal.Quotient.mk_surjective
  have _ : Algebra.FiniteType k (A ⧸ I_L) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_L) Ideal.Quotient.mk_surjective
  have _ : Algebra.FiniteType k (A ⧸ I_Up) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Up) Ideal.Quotient.mk_surjective
  -- `L_B(c)` is connected solvable; define its unipotent part `I_Lu`.
  have hL_solv : Group.IsSolvable (WithConv ((A ⧸ I_L) →ₐ[k] k)) := by
    let embL := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_L)
    have hinj : Function.Injective embL := by
      intro x y hxy; apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact AlgHom.congr_fun (congrArg WithConv.ofConv hxy) a
    exact Group.isSolvable_of_isSolvable_injective hinj
  have ⟨hLu_hopf, _, hLu_kills, _, _, _, _⟩ :=
    unipotentPartIdeal_properties_of_solvable (k := k) (A := A ⧸ I_L) hL_solv
  have _ : IsDomain ((A ⧸ I_L) ⧸ unipotentPartIdeal k (A ⧸ I_L)) :=
    isDomain_unipotentPartIdeal_of_solvable (k := k) (A := A ⧸ I_L) hL_solv
  let J_Lu := unipotentPartIdeal k (A ⧸ I_L)
  let I_Lu : Ideal A := J_Lu.comap (Ideal.Quotient.mk I_L)
  let eLu_alg : (A ⧸ I_Lu) ≃ₐ[k] ((A ⧸ I_L) ⧸ J_Lu) :=
    AlgEquiv.ofBijective
      (Ideal.Quotient.liftₐ I_Lu ((Ideal.Quotient.mkₐ k J_Lu).comp (Ideal.Quotient.mkₐ k I_L))
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
      intro x y h
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      apply Ideal.Quotient.eq.mpr
      change Ideal.Quotient.mk I_L (a - b) ∈ J_Lu
      rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact h, by
      intro z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk I_Lu a, rfl⟩⟩
  have _ : I_Lu.IsHopfIdeal k := by
    refine { counit_eq_zero := fun a ha => ?_, map_mkQ_comul_eq_zero := fun a ha => ?_, antipode_mem := fun a ha => ?_ }
    · have h1 := Submodule.IsCoideal.counit_eq_zero (I := J_Lu.restrictScalars k) ha
      rwa [Bialgebra.Quotient.counit_mk] at h1
    · have h1 := Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := J_Lu.restrictScalars k) ha
      change TensorProduct.map (Ideal.Quotient.mkₐ k J_Lu).toLinearMap (Ideal.Quotient.mkₐ k J_Lu).toLinearMap
        (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_L a)) = 0 at h1
      rw [Bialgebra.Quotient.comul_mk] at h1
      change TensorProduct.map (Ideal.Quotient.mkₐ k I_Lu).toLinearMap (Ideal.Quotient.mkₐ k I_Lu).toLinearMap
        (Coalgebra.comul (R := k) a) = 0
      apply (TensorProduct.congr eLu_alg.toLinearEquiv eLu_alg.toLinearEquiv).injective
      rw [map_zero]
      have hcomp2 : TensorProduct.map eLu_alg.toLinearMap eLu_alg.toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k I_Lu).toLinearMap (Ideal.Quotient.mkₐ k I_Lu).toLinearMap =
          TensorProduct.map (Ideal.Quotient.mkₐ k J_Lu).toLinearMap (Ideal.Quotient.mkₐ k J_Lu).toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k I_L).toLinearMap (Ideal.Quotient.mkₐ k I_L).toLinearMap := by
        apply TensorProduct.ext'; intro x y; rfl
      change (TensorProduct.map eLu_alg.toLinearMap eLu_alg.toLinearMap ∘ₗ
        TensorProduct.map (Ideal.Quotient.mkₐ k I_Lu).toLinearMap (Ideal.Quotient.mkₐ k I_Lu).toLinearMap)
        (Coalgebra.comul (R := k) a) = 0
      rw [hcomp2, LinearMap.comp_apply]; exact h1
    · change Ideal.Quotient.mk I_L (HopfAlgebra.antipode k a) ∈ J_Lu
      rw [← HopfAlgebra.Quotient.antipode_mk]
      exact Ideal.IsHopfIdeal.antipode_mem (R := k) ha
  have _ : IsDomain (A ⧸ I_Lu) :=
    Function.Injective.isDomain eLu_alg.toRingEquiv.toRingHom eLu_alg.injective
  have _ : Algebra.FiniteType k (A ⧸ I_Lu) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Lu) Ideal.Quotient.mk_surjective
  have hIL_le_ILu : I_L ≤ I_Lu := fun a ha => by
    change Ideal.Quotient.mk I_L a ∈ J_Lu
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact J_Lu.zero_mem
  have hIu_le_Um : Iu ≤ I_Um := unipotentPartIdeal_le_dynamicUnipotentIdeal_of_solvable hsolv c.neg
  have hIu_le_Up : Iu ≤ I_Up := unipotentPartIdeal_le_dynamicUnipotentIdeal_of_solvable hsolv c
  have hIu_le_Lu : Iu ≤ I_Lu := by
    intro a ha
    have hnil : IsNilpotent (Ideal.Quotient.mk I_Lu a) := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
      let gLu : WithConv ((A ⧸ I_Lu) →ₐ[k] k) := WithConv.toConv f
      let gL : WithConv ((A ⧸ I_L) →ₐ[k] k) := WithConv.toConv ((f.comp eLu_alg.symm.toAlgHom).comp (Ideal.Quotient.mkₐ k J_Lu))
      have hgL_unip : IsUnipotentPoint gL := (hLu_kills gL).mp fun z hz => by
        change f (eLu_alg.symm (Ideal.Quotient.mk J_Lu z)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero, map_zero]
      let mkL := Bialgebra.Quotient.mkBialgHom (R := k) I_L
      have hg_unip := isUnipotentPoint_kPointsPullHom mkL hgL_unip
      have hg_eq : (kPointsPullHom (k := k) mkL gL).ofConv a = f (Ideal.Quotient.mk I_Lu a) := by
        change f (eLu_alg.symm (eLu_alg (Ideal.Quotient.mk I_Lu a))) = _
        rw [eLu_alg.symm_apply_apply]
      rw [← hg_eq]
      exact (hIu_kills (kPointsPullHom (k := k) mkL gL)).mpr hg_unip a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
  -- Compute `algDim (A ⧸ I_Lu) = algDim (A ⧸ I_L) - (algDim A - algDim (A ⧸ Iu))`.
  have hdim_Lu : algDim (A ⧸ I_L) - algDim (A ⧸ I_Lu) = algDim A - algDim (A ⧸ Iu) := by
    -- Lower bound: `T₁ ≤ L_B(c)` gives `algDim T₁ ≤ algDim L - algDim L_u`.
    let J₁ : Ideal (A ⧸ I_L) := I₁.map (Ideal.Quotient.mk I_L)
    let eJ₁_alg : ((A ⧸ I_L) ⧸ J₁) ≃ₐ[k] (A ⧸ I₁) :=
      AlgEquiv.ofBijective
        (Ideal.Quotient.liftₐ J₁ (Ideal.Quotient.liftₐ I_L (Ideal.Quotient.mkₐ k I₁)
          (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hIL_le_I₁ ha))) (by
          intro y hy
          rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
          obtain ⟨a, ha, rfl⟩ := hy
          exact Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
        intro x y h
        obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x'
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y'
        apply Ideal.Quotient.eq.mpr
        rw [← map_sub]
        exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp h), by
        intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact ⟨Ideal.Quotient.mk J₁ (Ideal.Quotient.mk I_L a), rfl⟩⟩
    have _ : J₁.IsHopfIdeal k := by
      refine { counit_eq_zero := fun y hy => ?_, map_mkQ_comul_eq_zero := fun y hy => ?_, antipode_mem := fun y hy => ?_ }
      · change y ∈ Ideal.map (Ideal.Quotient.mk I_L) I₁ at hy
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        rw [Bialgebra.Quotient.counit_mk]; exact Submodule.IsCoideal.counit_eq_zero (I := I₁.restrictScalars k) ha
      · change y ∈ Ideal.map (Ideal.Quotient.mk I_L) I₁ at hy
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        change TensorProduct.map (Ideal.Quotient.mkₐ k J₁).toLinearMap (Ideal.Quotient.mkₐ k J₁).toLinearMap
          (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_L a)) = 0
        rw [Bialgebra.Quotient.comul_mk]
        apply (TensorProduct.congr eJ₁_alg.toLinearEquiv eJ₁_alg.toLinearEquiv).injective
        rw [map_zero]
        have hcomp : TensorProduct.map eJ₁_alg.toLinearMap eJ₁_alg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k J₁).toLinearMap (Ideal.Quotient.mkₐ k J₁).toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I_L).toLinearMap (Ideal.Quotient.mkₐ k I_L).toLinearMap =
            TensorProduct.map (Ideal.Quotient.mkₐ k I₁).toLinearMap (Ideal.Quotient.mkₐ k I₁).toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        change (TensorProduct.map eJ₁_alg.toLinearMap eJ₁_alg.toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k J₁).toLinearMap (Ideal.Quotient.mkₐ k J₁).toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k I_L).toLinearMap (Ideal.Quotient.mkₐ k I_L).toLinearMap)
          (Coalgebra.comul (R := k) a) = 0
        rw [hcomp]
        exact Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := I₁.restrictScalars k) ha
      · rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        rw [HopfAlgebra.Quotient.antipode_mk]
        exact Ideal.mem_map_of_mem _ (Ideal.IsHopfIdeal.antipode_mem (R := k) ha)
    have _ : IsDomain ((A ⧸ I_L) ⧸ J₁) :=
      Function.Injective.isDomain eJ₁_alg.toRingEquiv.toRingHom eJ₁_alg.injective
    let eJ₁_bialg : ((A ⧸ I_L) ⧸ J₁) ≃ₐc[k] (A ⧸ I₁) :=
      { __ := eJ₁_alg
        map_smul' := map_smul eJ₁_alg
        counit_comp := by
          apply LinearMap.ext; intro z
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
          change Coalgebra.counit (R := k) (Ideal.Quotient.mk I₁ a) =
            Coalgebra.counit (R := k) (Ideal.Quotient.mk J₁ (Ideal.Quotient.mk I_L a))
          rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
        map_comp_comul := by
          apply LinearMap.ext; intro z
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
          simp only [LinearMap.comp_apply]
          change TensorProduct.map eJ₁_alg.toLinearMap eJ₁_alg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk J₁ (Ideal.Quotient.mk I_L a))) =
            Coalgebra.comul (R := k) (Ideal.Quotient.mk I₁ a)
          rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
          have hcomp : TensorProduct.map eJ₁_alg.toLinearMap eJ₁_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k J₁).toLinearMap (Ideal.Quotient.mkₐ k J₁).toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_L).toLinearMap (Ideal.Quotient.mkₐ k I_L).toLinearMap =
              TensorProduct.map (Ideal.Quotient.mkₐ k I₁).toLinearMap (Ideal.Quotient.mkₐ k I₁).toLinearMap := by
            apply TensorProduct.ext'; intro x y; rfl
          exact LinearMap.congr_fun hcomp (Coalgebra.comul (R := k) a) }
    obtain ⟨r₁, ⟨e₁⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT₁
    have hJ₁_torus : IsTorus k (Spec[k] ((A ⧸ I_L) ⧸ J₁)) :=
      (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eJ₁_bialg.trans e₁))
    have hle1 : algDim (A ⧸ I₁) ≤ algDim (A ⧸ I_L) - algDim (A ⧸ I_Lu) := by
      obtain ⟨_, QL, _, _, _, _, inclQL, _, _, _, _, hQL_ker, hQL_dim⟩ :=
        isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable (k := k) (A := A ⧸ I_L) hL_solv
      have h := (torus_rank_bound_and_bijection_of_solvable inclQL hQL_ker J₁ hJ₁_torus).1
      rw [algDim_eq_of_ringEquiv eJ₁_alg.toRingEquiv] at h
      rw [algDim_eq_of_ringEquiv eLu_alg.toRingEquiv]
      dsimp only [J_Lu]
      omega
    -- Upper bound: a maximal torus of `L_B(c)` is also a torus of `B`.
    obtain ⟨J_T, _, _, hJT_split, _, hJT_dim⟩ :=
      exists_maximalTorus_le_of_solvable_torus hL_solv J₁ hJ₁_torus
    let I_T : Ideal A := J_T.comap (Ideal.Quotient.mk I_L)
    let eT_alg : (A ⧸ I_T) ≃ₐ[k] ((A ⧸ I_L) ⧸ J_T) :=
      AlgEquiv.ofBijective
        (Ideal.Quotient.liftₐ I_T ((Ideal.Quotient.mkₐ k J_T).comp (Ideal.Quotient.mkₐ k I_L))
          (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
        intro x y h
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        apply Ideal.Quotient.eq.mpr
        change Ideal.Quotient.mk I_L (a - b) ∈ J_T
        rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact h, by
        intro z
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨Ideal.Quotient.mk I_T a, rfl⟩⟩
    have _ : I_T.IsHopfIdeal k := by
      refine { counit_eq_zero := fun a ha => ?_, map_mkQ_comul_eq_zero := fun a ha => ?_, antipode_mem := fun a ha => ?_ }
      · have h1 := Submodule.IsCoideal.counit_eq_zero (I := J_T.restrictScalars k) ha
        rwa [Bialgebra.Quotient.counit_mk] at h1
      · have h1 := Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := J_T.restrictScalars k) ha
        change TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap
          (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_L a)) = 0 at h1
        rw [Bialgebra.Quotient.comul_mk] at h1
        change TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap
          (Coalgebra.comul (R := k) a) = 0
        apply (TensorProduct.congr eT_alg.toLinearEquiv eT_alg.toLinearEquiv).injective
        rw [map_zero]
        have hcomp2 : TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap =
            TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I_L).toLinearMap (Ideal.Quotient.mkₐ k I_L).toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        change (TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap)
          (Coalgebra.comul (R := k) a) = 0
        rw [hcomp2, LinearMap.comp_apply]; exact h1
      · change Ideal.Quotient.mk I_L (HopfAlgebra.antipode k a) ∈ J_T
        rw [← HopfAlgebra.Quotient.antipode_mk]
        exact Ideal.IsHopfIdeal.antipode_mem (R := k) ha
    have _ : IsDomain (A ⧸ I_T) :=
      Function.Injective.isDomain eT_alg.toRingEquiv.toRingHom eT_alg.injective
    let eT_bialg : (A ⧸ I_T) ≃ₐc[k] ((A ⧸ I_L) ⧸ J_T) :=
      { __ := eT_alg
        map_smul' := map_smul eT_alg
        counit_comp := by
          apply LinearMap.ext; intro z
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          change Coalgebra.counit (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_L a)) =
            Coalgebra.counit (R := k) (Ideal.Quotient.mk I_T a)
          rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
        map_comp_comul := by
          apply LinearMap.ext; intro z
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          simp only [LinearMap.comp_apply]
          change TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_T a)) =
            Coalgebra.comul (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_L a))
          rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
          have hcomp2 : TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap =
              TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_L).toLinearMap (Ideal.Quotient.mkₐ k I_L).toLinearMap := by
            apply TensorProduct.ext'; intro x y; rfl
          exact LinearMap.congr_fun hcomp2 (Coalgebra.comul (R := k) a) }
    obtain ⟨rT, ⟨eT_diag⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus
      ((isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hJT_split)
    have hIT_torus : IsTorus k (Spec[k] (A ⧸ I_T)) :=
      (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eT_bialg.trans eT_diag))
    have hle2 : algDim (A ⧸ I_L) - algDim (A ⧸ I_Lu) ≤ algDim A - algDim (A ⧸ Iu) := by
      obtain ⟨_, QA, _, _, _, _, inclQA, _, _, _, _, hQA_ker, hQA_dim⟩ :=
        isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable (k := k) (A := A) hsolv
      have h := (torus_rank_bound_and_bijection_of_solvable inclQA hQA_ker I_T hIT_torus).1
      rw [algDim_eq_of_ringEquiv eT_alg.toRingEquiv, hJT_dim,
        ← algDim_eq_of_ringEquiv eLu_alg.toRingEquiv] at h
      dsimp only [Iu]
      omega
    dsimp only [Iu] at hle1 hle2 hdim₁ ⊢
    omega
  -- Exact dimension sum `algDim U_B(-c) + algDim L_u + algDim U_B(c) = algDim B_u`.
  have hdim_u_sum : algDim (A ⧸ I_Um) + algDim (A ⧸ I_Lu) + algDim (A ⧸ I_Up) = algDim (A ⧸ Iu) := by
    have hall := algDim_dynamicUnipotent_neg_add_levi_add_pos (k := k) (A := A) c
    have hLu_le : algDim (A ⧸ I_Lu) ≤ algDim (A ⧸ I_L) := by
      rw [algDim_eq_of_ringEquiv eLu_alg.toRingEquiv]
      by_cases h0 : J_Lu = ⊥
      · rw [h0]; exact le_of_eq (algDim_eq_of_ringEquiv (RingEquiv.quotientBot (A ⧸ I_L)))
      · exact le_of_lt (algDim_quotient_lt_of_ne_bot (k := k) h0
          ((Ideal.Quotient.isDomain_iff_prime J_Lu).mp inferInstance).ne_top)
    have hIu_le : algDim (A ⧸ Iu) ≤ algDim A := by
      by_cases h0 : Iu = ⊥
      · rw [h0]; exact le_of_eq (algDim_eq_of_ringEquiv (RingEquiv.quotientBot A))
      · exact le_of_lt (algDim_quotient_lt_of_ne_bot (k := k) h0
          ((Ideal.Quotient.isDomain_iff_prime Iu).mp inferInstance).ne_top)
    dsimp only [I_Um, I_L, I_Up, Iu] at hall hdim_Lu hLu_le hIu_le ⊢
    omega
  -- Apply `surj_triple_mul_comm` to `A ⧸ Iu → (A ⧸ I_Um) ⊗ (A ⧸ I_Lu) ⊗ (A ⧸ I_Up)`.
  let mkQuot : ∀ (J : Ideal A) [J.IsHopfIdeal k] (hle : Iu ≤ J), (A ⧸ Iu) →ₐc[k] (A ⧸ J) := fun J _ hle =>
    let f : (A ⧸ Iu) →ₐ[k] (A ⧸ J) := Ideal.Quotient.liftₐ Iu (Ideal.Quotient.mkₐ k J)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha))
    { __ := f
      map_smul' := map_smul f
      counit_comp := by
        apply LinearMap.ext; intro x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Coalgebra.counit (R := k) (Ideal.Quotient.mk J a) = Coalgebra.counit (R := k) (Ideal.Quotient.mk Iu a)
        rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
      map_comp_comul := by
        apply LinearMap.ext; intro x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        simp only [LinearMap.comp_apply]
        change TensorProduct.map f.toLinearMap f.toLinearMap
          (Coalgebra.comul (R := k) (Ideal.Quotient.mk Iu a)) =
          Coalgebra.comul (R := k) (Ideal.Quotient.mk J a)
        rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
        have h2 : TensorProduct.map f.toLinearMap f.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k Iu).toLinearMap (Ideal.Quotient.mkₐ k Iu).toLinearMap =
            TensorProduct.map (Ideal.Quotient.mkₐ k J).toLinearMap (Ideal.Quotient.mkₐ k J).toLinearMap := by
          apply TensorProduct.ext'; intro a₁ a₂; rfl
        exact LinearMap.congr_fun h2 (Coalgebra.comul (R := k) a) }
  have hAu_comm : ∀ x y : WithConv ((A ⧸ Iu) →ₐ[k] k), x * y = y * x := by
    intro x y
    let emb := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom Iu)
    have hinj : Function.Injective emb := by
      intro p q hpq; apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact AlgHom.congr_fun (congrArg WithConv.ofConv hpq) a
    apply hinj; rw [map_mul, map_mul]
    refine hU_comm (emb x) (emb y) ((hIu_kills _).mp fun a ha => ?_) ((hIu_kills _).mp fun a ha => ?_)
    · change x.ofConv (Ideal.Quotient.mk Iu a) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    · change y.ofConv (Ideal.Quotient.mk Iu a) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  let π_Um := mkQuot I_Um hIu_le_Um
  let π_Lu := mkQuot I_Lu hIu_le_Lu
  let π_Up := mkQuot I_Up hIu_le_Up
  have hsurj := surj_triple_mul_comm hAu_comm π_Um π_Lu π_Up hdim_u_sum fun D₁ D₂ D₃ hsum => by
    let E₁ : PointDerivation k A :=
      { toLinearMap := D₁.toLinearMap.comp (Ideal.Quotient.mkₐ k I_Um).toLinearMap
        leibniz := fun a₁ a₂ => by
          change D₁ (Ideal.Quotient.mk I_Um (a₁ * a₂)) = _
          rw [map_mul, D₁.apply_mul, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]; rfl }
    let E₂ : PointDerivation k A :=
      { toLinearMap := D₂.toLinearMap.comp (Ideal.Quotient.mkₐ k I_Lu).toLinearMap
        leibniz := fun a₁ a₂ => by
          change D₂ (Ideal.Quotient.mk I_Lu (a₁ * a₂)) = _
          rw [map_mul, D₂.apply_mul, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]; rfl }
    let E₃ : PointDerivation k A :=
      { toLinearMap := D₃.toLinearMap.comp (Ideal.Quotient.mkₐ k I_Up).toLinearMap
        leibniz := fun a₁ a₂ => by
          change D₃ (Ideal.Quotient.mk I_Up (a₁ * a₂)) = _
          rw [map_mul, D₃.apply_mul, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]; rfl }
    have hsum0 : E₁ + E₂ + E₃ = 0 := by ext a; exact hsum (Ideal.Quotient.mk Iu a)
    have hE₁_kill : E₁ ∈ pointDerivationKill (k := k) I_Um := fun a ha => by
      change D₁ (Ideal.Quotient.mk I_Um a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have hE₂_kill : E₂ ∈ pointDerivationKill (k := k) I_L := fun a ha => by
      change D₂ (Ideal.Quotient.mk I_Lu a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hIL_le_ILu ha), map_zero]
    have hE₃_kill : E₃ ∈ pointDerivationKill (k := k) I_Up := fun a ha => by
      change D₃ (Ideal.Quotient.mk I_Up a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    obtain ⟨S, hS⟩ := exists_finset_pdWeightProj_eq_zero (k := k) (A := A) c
    have hE₁_0 : E₁ = 0 := by
      rw [← pdWeightProj_sum c hS E₁]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : 0 ≤ m
      · exact (mem_pointDerivationKill_dynamicUnipotent_neg_iff c E₁).mp hE₁_kill m hm
      · have h0 := congrArg (pdWeightProj c m) hsum0
        rw [map_add, map_add, map_zero,
          (mem_pointDerivationKill_dynamicLevi_iff c E₂).mp hE₂_kill m (by omega),
          (mem_pointDerivationKill_dynamicUnipotent_iff c E₃).mp hE₃_kill m (by omega),
          add_zero, add_zero] at h0
        exact h0
    have hE₂_0 : E₂ = 0 := by
      rw [← pdWeightProj_sum c hS E₂]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : m ≠ 0
      · exact (mem_pointDerivationKill_dynamicLevi_iff c E₂).mp hE₂_kill m hm
      · push Not at hm; subst hm
        have h0 := congrArg (pdWeightProj c 0) hsum0
        rw [map_add, map_add, map_zero,
          (mem_pointDerivationKill_dynamicUnipotent_neg_iff c E₁).mp hE₁_kill 0 le_rfl,
          (mem_pointDerivationKill_dynamicUnipotent_iff c E₃).mp hE₃_kill 0 le_rfl,
          zero_add, add_zero] at h0
        exact h0
    have hE₃_0 : E₃ = 0 := by rw [hE₁_0, hE₂_0, zero_add, zero_add] at hsum0; exact hsum0
    refine ⟨?_, ?_, ?_⟩
    · ext z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact congrArg (fun F : PointDerivation k A => F a) hE₁_0
    · ext z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact congrArg (fun F : PointDerivation k A => F a) hE₂_0
    · ext z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact congrArg (fun F : PointDerivation k A => F a) hE₃_0
  -- Extract the factorisation for any `w ∈ B_u(k)`.
  intro w hw
  let wU : WithConv ((A ⧸ Iu) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ Iu w.ofConv ((hIu_kills w).mpr hw))
  obtain ⟨x₁, x₂, x₃, hx⟩ := hsurj wU
  let u_m : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_Um) x₁
  let z₀ : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_Lu) x₂
  let u_p : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_Up) x₃
  refine ⟨u_m, z₀, u_p, fun a ha => ?_, fun a ha => ?_, ?_, fun a ha => ?_, ?_⟩
  · change x₁.ofConv (Ideal.Quotient.mk I_Um a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · change x₂.ofConv (Ideal.Quotient.mk I_Lu a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hIL_le_ILu ha), map_zero]
  · exact (hIu_kills z₀).mp fun a ha => by
      change x₂.ofConv (Ideal.Quotient.mk I_Lu a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hIu_le_Lu ha), map_zero]
  · change x₃.ofConv (Ideal.Quotient.mk I_Up a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · let emb := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom Iu)
    have h1 := congrArg emb hx
    rw [map_mul, map_mul] at h1
    have hw_eq : emb wU = w := by apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
    rw [hw_eq] at h1
    exact h1

/-- Conjugation `conjAlgEquiv g : A ≃ₐ[k] A` upgraded to a bialgebra automorphism `A ≃ₐc[k] A`
for any reduced finite-type Hopf algebra `A` over `k = k̄`. -/
noncomputable def conjBialgEquiv {A : Type u} [CommRing A] [_root_.IsReduced A]
    [HopfAlgebra k A] [Algebra.FiniteType k A] (g : WithConv (A →ₐ[k] k)) :
    A ≃ₐc[k] A :=
  let φ : A →ₐc[k] A :=
    mkBialgHomOfKPointsIsMonHom (conjAlgEquiv g).toAlgHom
      (by
        apply WithConv.ofConv_injective
        have h := comp_conjAlgEquiv (1 : WithConv (A →ₐ[k] k)) g
        rw [mul_one, mul_inv_cancel] at h; exact h)
      (fun x y => by
        apply WithConv.ofConv_injective
        rw [comp_conjAlgEquiv, comp_conjAlgEquiv, comp_conjAlgEquiv]
        exact congrArg WithConv.ofConv (by group : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹)))
  { __ := φ
    invFun := (conjAlgEquiv g).symm
    left_inv := (conjAlgEquiv g).left_inv
    right_inv := (conjAlgEquiv g).right_inv }

/-- Pushing a torus `T = Spec (A ⧸ I_T)` forward along a quotient `incl : Abar →ₐc[k] A` whose
kernel consists of unipotent elements produces a torus `T̄ = Spec (Abar ⧸ I_T.comap incl)` of the
EXACT same dimension `algDim (Abar ⧸ Ibar) = algDim (A ⧸ I_T)`. -/
private lemma push_torus_of_unipotent_ker {A Abar : Type u}
    [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    [CommRing Abar] [IsDomain Abar] [HopfAlgebra k Abar] [Algebra.FiniteType k Abar]
    (incl : Abar →ₐc[k] A)
    (hker_unip : ∀ g : WithConv (A →ₐ[k] k), kPointsPullHom (k := k) incl g = 1 → IsUnipotentPoint g)
    (I_T : Ideal A) [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)]
    (hT : IsTorus k (Spec[k] (A ⧸ I_T))) :
    let Ibar : Ideal Abar := I_T.comap incl.toAlgHom.toRingHom
    ∃ (_ : Ibar.IsHopfIdeal k),
      IsDomain (Abar ⧸ Ibar) ∧
      IsTorus k (Spec[k] (Abar ⧸ Ibar)) ∧
      algDim (Abar ⧸ Ibar) = algDim (A ⧸ I_T) := by
  classical
  intro Ibar
  have hIbar_ker : Ibar = RingHom.ker ((Bialgebra.Quotient.mkBialgHom I_T).comp incl).toAlgHom.toRingHom := by
    ext b; change incl b ∈ I_T ↔ Ideal.Quotient.mk I_T (incl b) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  have hIbar_hopf : Ibar.IsHopfIdeal k := by
    rw [hIbar_ker]; exact isHopfIdeal_ker_bialgHom ((Bialgebra.Quotient.mkBialgHom I_T).comp incl)
  have hIbar_prime : Ibar.IsPrime := by
    rw [hIbar_ker]; exact RingHom.ker_isPrime _
  have hIbar_dom : IsDomain (Abar ⧸ Ibar) := Ideal.Quotient.isDomain Ibar
  have _ : Algebra.FiniteType k (Abar ⧸ Ibar) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Ibar) Ideal.Quotient.mk_surjective
  have _ : Algebra.FiniteType k (A ⧸ I_T) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_T) Ideal.Quotient.mk_surjective
  -- Every `k`-point of `A ⧸ I_T` is semisimple, and `T(k)` is commutative.
  obtain ⟨rT, ⟨eT⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT
  have hT_ss : ∀ t : WithConv (A →ₐ[k] k), KillsIdeal k A I_T t → IsSemisimplePoint t :=
    fun t ht => isSemisimplePoint_of_killsIdeal_isTorus I_T hT ht
  have hT_comm : ∀ t₁ t₂ : WithConv (A →ₐ[k] k), KillsIdeal k A I_T t₁ → KillsIdeal k A I_T t₂ →
      t₁ * t₂ = t₂ * t₁ := by
    intro t₁ t₂ h₁ h₂
    let x₁ : WithConv ((A ⧸ I_T) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_T t₁.ofConv h₁)
    let x₂ : WithConv ((A ⧸ I_T) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_T t₂.ofConv h₂)
    have hcomm_x : x₁ * x₂ = x₂ * x₁ := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
      rw [← eT.symm_apply_apply z]
      generalize eT z = f
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add f₁ f₂ ha hb => simp only [map_add, ha, hb]
      | single v r =>
        have hcom_f : Coalgebra.comul (R := k) (AddMonoidAlgebra.single v r) =
            r • (AddMonoidAlgebra.single v (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single v (1 : k)) := by
          have hsr : AddMonoidAlgebra.single v r = r • AddMonoidAlgebra.single v (1 : k) := by
            rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hsr, map_smul, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
            Algebra.TensorProduct.one_def, TensorProduct.map_tmul]; rfl
        have hcom : Coalgebra.comul (R := k) (eT.symm (AddMonoidAlgebra.single v r)) =
            r • (eT.symm (AddMonoidAlgebra.single v (1 : k)) ⊗ₜ[k]
              eT.symm (AddMonoidAlgebra.single v (1 : k))) := by
          have h1 := LinearMap.congr_fun eT.symm.toBialgHom.map_comp_comul (AddMonoidAlgebra.single v r)
          simp only [LinearMap.comp_apply] at h1
          change TensorProduct.map eT.symm.toBialgHom.toLinearMap eT.symm.toBialgHom.toLinearMap
            (Coalgebra.comul (R := k) (AddMonoidAlgebra.single v r)) =
            Coalgebra.comul (R := k) (eT.symm (AddMonoidAlgebra.single v r)) at h1
          rw [← h1, hcom_f, map_smul, TensorProduct.map_tmul]; rfl
        change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x₁.ofConv x₂.ofConv)
          (Coalgebra.comul (R := k) (eT.symm (AddMonoidAlgebra.single v r)))) =
          (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x₂.ofConv x₁.ofConv)
          (Coalgebra.comul (R := k) (eT.symm (AddMonoidAlgebra.single v r))))
        rw [hcom, map_smul, map_smul, map_smul, map_smul, Algebra.TensorProduct.map_tmul,
          Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
          Algebra.TensorProduct.lmul'_apply_tmul, mul_comm]
    have hemb : ∀ x : WithConv ((A ⧸ I_T) →ₐ[k] k),
        kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_T) x =
          WithConv.toConv (x.ofConv.comp (Ideal.Quotient.mkₐ k I_T)) := fun _ => rfl
    have h12 : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_T) (x₁ * x₂) =
        kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_T) (x₂ * x₁) :=
      congrArg _ hcomm_x
    rw [map_mul, map_mul] at h12
    have hx₁ : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_T) x₁ = t₁ := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
    have hx₂ : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_T) x₂ = t₂ := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
    rwa [hx₁, hx₂] at h12
  -- Show `Ibar = vanishingIdeal k Abar (Subgroup.closure ST)` where `ST = π(T(k))`.
  let ST : Set (WithConv (Abar →ₐ[k] k)) :=
    { y | ∃ t : WithConv (A →ₐ[k] k), KillsIdeal k A I_T t ∧ kPointsPullHom (k := k) incl t = y }
  have hST_comm : ∀ y₁ ∈ ST, ∀ y₂ ∈ ST, y₁ * y₂ = y₂ * y₁ := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    rw [← map_mul, ← map_mul, hT_comm t₁ t₂ ht₁ ht₂]
  have hST_ss : ∀ y ∈ ST, IsSemisimplePoint y := by
    rintro _ ⟨t, ht, rfl⟩
    exact isSemisimplePoint_kPointsPullHom incl (hT_ss t ht)
  have ⟨_, _, ⟨M, _, _, ⟨eM⟩⟩, hST_kills, _, _⟩ :=
    exists_diagHopf_of_comm_semisimple_set (k := k) (A := Abar) ST hST_comm hST_ss
  have hIbar_eq : Ibar = vanishingIdeal k Abar (Subgroup.closure ST) := by
    apply le_antisymm
    · intro b hb g hg
      have hsub : Subgroup.closure ST ≤
          { carrier := { y | KillsIdeal k Abar Ibar y }
            one_mem' := fun x hx => by
              change Coalgebra.counit (R := k) x = 0
              exact Submodule.IsCoideal.counit_eq_zero (I := Ibar.restrictScalars k) hx
            mul_mem' := fun {y₁ y₂} hy₁ hy₂ => killsIdeal_mul_of_isHopfIdeal Ibar hy₁ hy₂
            inv_mem' := fun {y} hy x hx => by
              change y.ofConv (HopfAlgebra.antipode k x) = 0
              exact hy _ (Ideal.IsHopfIdeal.antipode_mem (R := k) hx) } := by
        rw [Subgroup.closure_le]
        rintro _ ⟨t, ht, rfl⟩ x hx
        exact ht (incl x) hx
      exact hsub hg b hb
    · intro b hb
      -- `incl b` vanishes at every `k`-point of `A ⧸ I_T`, hence `incl b ∈ I_T` since `A ⧸ I_T` is reduced.
      have hnil : IsNilpotent (Ideal.Quotient.mk I_T (incl b)) := by
        refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
        let t : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k I_T))
        have ht : KillsIdeal k A I_T t := fun x hx => by
          change f (Ideal.Quotient.mk I_T x) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
        have hmem : kPointsPullHom (k := k) incl t ∈ Subgroup.closure ST :=
          Subgroup.subset_closure ⟨t, ht, rfl⟩
        exact hb _ hmem
      change incl b ∈ I_T
      exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
  -- Upgrade `Abar ⧸ Ibar ≃ₐc[k] DiagHopf k M` + `IsDomain` to `IsTorus`.
  have hIbar_torus : IsTorus k (Spec[k] (Abar ⧸ Ibar)) := by
    let eEq_alg : (Abar ⧸ Ibar) ≃ₐ[k] (Abar ⧸ vanishingIdeal k Abar (Subgroup.closure ST)) :=
      Ideal.quotientEquivAlgOfEq k hIbar_eq
    let eEq : (Abar ⧸ Ibar) ≃ₐc[k] (Abar ⧸ vanishingIdeal k Abar (Subgroup.closure ST)) :=
      { __ := eEq_alg
        map_smul' := map_smul eEq_alg
        counit_comp := by
          apply LinearMap.ext; intro x; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Coalgebra.counit (R := k) (eEq_alg (Ideal.Quotient.mk Ibar b)) =
            Coalgebra.counit (R := k) (Ideal.Quotient.mk Ibar b)
          rw [Ideal.quotientEquivAlgOfEq_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
        map_comp_comul := by
          apply LinearMap.ext; intro x; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
          simp only [LinearMap.comp_apply]
          change TensorProduct.map eEq_alg.toLinearMap eEq_alg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk Ibar b)) =
            Coalgebra.comul (R := k) (Ideal.Quotient.mk _ b)
          rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
          have h3 : TensorProduct.map eEq_alg.toLinearMap eEq_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k Ibar).toLinearMap (Ideal.Quotient.mkₐ k Ibar).toLinearMap =
              TensorProduct.map (Ideal.Quotient.mkₐ k _).toLinearMap (Ideal.Quotient.mkₐ k _).toLinearMap := by
            apply TensorProduct.ext'; intro a₁ a₂; rfl
          exact LinearMap.congr_fun h3 (Coalgebra.comul (R := k) b) }
    let eAM : (Abar ⧸ Ibar) ≃ₐc[k] DiagHopf k M := eEq.trans eM
    have _ : IsDomain (DiagHopf k M) :=
      Function.Injective.isDomain eAM.symm.toAlgEquiv.toRingEquiv.toRingHom eAM.symm.injective
    have _ : Module.IsTorsionFree ℤ M := isTorsionFree_of_isDomain_diagHopf (k := k)
    have _ : Module.Finite ℤ M := Module.Finite.iff_addGroup_fg.mpr inferInstance
    have _ : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
    let bM := Module.Free.chooseBasis ℤ M
    have _ : Finite (Module.Free.ChooseBasisIndex ℤ M) := Module.Finite.finite_basis bM
    let _ : Fintype (Module.Free.ChooseBasisIndex ℤ M) := Fintype.ofFinite _
    let r := Fintype.card (Module.Free.ChooseBasisIndex ℤ M)
    let eIdx : Module.Free.ChooseBasisIndex ℤ M ≃ Fin r := Fintype.equivFin _
    let eM_r : M ≃+ DiagM.{u} r := (bM.reindex eIdx).equivFun.toAddEquiv.trans AddEquiv.ulift.symm
    exact (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr
      (isSplitTorus_of_bialgEquiv_diagM (eAM.trans (diagEquivBialgEquiv k eM_r)))
  -- Compute `algDim (Abar ⧸ Ibar) = algDim (A ⧸ I_T)` via `algDim_eq_algDim_ker_add_algDim_image`.
  have hdim_eq : algDim (Abar ⧸ Ibar) = algDim (A ⧸ I_T) := by
    let ψ_alg : (Abar ⧸ Ibar) →ₐ[k] (A ⧸ I_T) :=
      Ideal.Quotient.liftₐ Ibar ((Ideal.Quotient.mkₐ k I_T).comp incl.toAlgHom)
        (fun b hb => Ideal.Quotient.eq_zero_iff_mem.mpr hb)
    have hψ_inj : Function.Injective ψ_alg := by
      intro x y h
      obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective y
      apply Ideal.Quotient.eq.mpr
      change incl (b₁ - b₂) ∈ I_T
      rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact h
    let ψ : (Abar ⧸ Ibar) →ₐc[k] (A ⧸ I_T) :=
      { __ := ψ_alg
        map_smul' := map_smul ψ_alg
        counit_comp := by
          apply LinearMap.ext; intro x; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Coalgebra.counit (R := k) (Ideal.Quotient.mk I_T (incl b)) =
            Coalgebra.counit (R := k) (Ideal.Quotient.mk Ibar b)
          rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
          exact LinearMap.congr_fun incl.counit_comp b
        map_comp_comul := by
          apply LinearMap.ext; intro x; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
          simp only [LinearMap.comp_apply]
          change TensorProduct.map ψ_alg.toLinearMap ψ_alg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk Ibar b)) =
            Coalgebra.comul (R := k) (Ideal.Quotient.mk I_T (incl b))
          rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
          have h1 := LinearMap.congr_fun incl.map_comp_comul b
          simp only [LinearMap.comp_apply] at h1
          change TensorProduct.map incl.toLinearMap incl.toLinearMap (Coalgebra.comul (R := k) b) =
            Coalgebra.comul (R := k) (incl b) at h1
          rw [← h1]
          have h2 : TensorProduct.map ψ_alg.toLinearMap ψ_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k Ibar).toLinearMap (Ideal.Quotient.mkₐ k Ibar).toLinearMap =
              TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap ∘ₗ
              TensorProduct.map incl.toLinearMap incl.toLinearMap := by
            apply TensorProduct.ext'; intro b₁ b₂; rfl
          exact LinearMap.congr_fun h2 (Coalgebra.comul (R := k) b) }
    have hdim_form := algDim_eq_algDim_ker_add_algDim_image (k := k) ψ
    have hker_ψ : RingHom.ker ψ.toAlgHom.toRingHom = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot ψ.toAlgHom.toRingHom).mp hψ_inj
    dsimp only at hdim_form
    rw [hker_ψ, algDim_eq_of_ringEquiv (RingEquiv.quotientBot (Abar ⧸ Ibar))] at hdim_form
    -- Show `algDim ((A ⧸ I_T) ⧸ IK) = 0` because the kernel has only `1` as a `k`-point.
    let IK : Ideal (A ⧸ I_T) :=
      Ideal.map ψ.toAlgHom.toRingHom (RingHom.ker (Bialgebra.counitAlgHom k (Abar ⧸ Ibar)).toRingHom)
    have hIK_rad0 : algDim ((A ⧸ I_T) ⧸ IK.radical) = 0 := by
      have hIK_ne_top : IK.radical ≠ ⊤ := by
        intro htop
        have h1 : (1 : A ⧸ I_T) ∈ IK.radical := htop ▸ Submodule.mem_top
        obtain ⟨n, hn⟩ := h1
        rw [one_pow] at hn
        have hle : IK ≤ RingHom.ker (Bialgebra.counitAlgHom k (A ⧸ I_T)).toRingHom := by
          rw [Ideal.map_le_iff_le_comap]
          intro y hy
          have hε := LinearMap.congr_fun ψ.counit_comp y
          change Coalgebra.counit (R := k) (ψ y) = Coalgebra.counit (R := k) y at hε
          change Coalgebra.counit (R := k) (ψ y) = 0
          rw [hε]; exact hy
        have h0 : Coalgebra.counit (R := k) (1 : A ⧸ I_T) = 0 := hle hn
        rw [Bialgebra.counit_one] at h0; exact one_ne_zero h0
      have _ : Nontrivial ((A ⧸ I_T) ⧸ IK.radical) := Ideal.Quotient.nontrivial_iff.mpr hIK_ne_top
      have _ : Algebra.FiniteType k ((A ⧸ I_T) ⧸ IK.radical) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k IK.radical) Ideal.Quotient.mk_surjective
      have _ : _root_.IsReduced ((A ⧸ I_T) ⧸ IK.radical) := by
        rw [isReduced_iff]; intro x ⟨m, hm⟩
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hm
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.radical_isRadical IK ⟨m, hm⟩)
      rw [algDim_eq_zero_iff_finite_algHom (k := k)]
      refine @Finite.of_subsingleton _ ⟨fun f₁ f₂ => ?_⟩
      have h1_eq : ∀ f : ((A ⧸ I_T) ⧸ IK.radical) →ₐ[k] k,
          f.comp (Ideal.Quotient.mkₐ k IK.radical) = Bialgebra.counitAlgHom k (A ⧸ I_T) := fun f => by
        let x : WithConv ((A ⧸ I_T) →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k IK.radical))
        have hx_kill : KillsIdeal k (A ⧸ I_T) IK x := fun z hz => by
          change f (Ideal.Quotient.mk IK.radical z) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical hz), map_zero]
        have hx_ker : kPointsPullHom (k := k) ψ x = 1 := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro y
          have hmem : ψ y - algebraMap k (A ⧸ I_T) (Coalgebra.counit (R := k) y) ∈ IK := by
            have hy : y - algebraMap k (Abar ⧸ Ibar) (Coalgebra.counit (R := k) y) ∈
                RingHom.ker (Bialgebra.counitAlgHom k (Abar ⧸ Ibar)).toRingHom := by
              simp [RingHom.mem_ker, Bialgebra.counit_algebraMap]
            have hmap := Ideal.mem_map_of_mem ψ.toAlgHom.toRingHom hy
            rw [map_sub] at hmap
            change ψ.toAlgHom y - ψ.toAlgHom (algebraMap k (Abar ⧸ Ibar) (Coalgebra.counit (R := k) y)) ∈ IK at hmap
            rwa [AlgHom.commutes] at hmap
          have h0 := hx_kill _ hmem
          change x.ofConv (ψ y - algebraMap k (A ⧸ I_T) (Coalgebra.counit (R := k) y)) = 0 at h0
          rw [map_sub, AlgHom.commutes, sub_eq_zero] at h0
          exact h0
        let t : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_T) x
        have ht_T : KillsIdeal k A I_T t := fun a ha => by
          change x.ofConv (Ideal.Quotient.mk I_T a) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
        have ht_ker : kPointsPullHom (k := k) incl t = 1 := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
          have h := AlgHom.congr_fun (congrArg WithConv.ofConv hx_ker) (Ideal.Quotient.mk Ibar b)
          change x.ofConv (Ideal.Quotient.mk I_T (incl b)) = Coalgebra.counit (R := k) (Ideal.Quotient.mk Ibar b) at h
          rw [Bialgebra.Quotient.counit_mk] at h
          exact h
        have ht_ss : IsSemisimplePoint t := hT_ss t ht_T
        have ht_u : IsUnipotentPoint t := hker_unip t ht_ker
        have ht1 : t = 1 := by
          have huniq := jordan_unique ht_ss isUnipotentPoint_one (Commute.one_right _) (mul_one _).symm
          rw [← ht_u] at huniq
          exact huniq.2.symm
        apply AlgHom.ext; intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        have h := AlgHom.congr_fun (congrArg WithConv.ofConv ht1) a
        change x.ofConv (Ideal.Quotient.mk I_T a) = Coalgebra.counit (R := k) a at h
        change x.ofConv (Ideal.Quotient.mk I_T a) = Coalgebra.counit (R := k) (Ideal.Quotient.mk I_T a)
        rw [Bialgebra.Quotient.counit_mk]; exact h
      apply Ideal.Quotient.algHom_ext
      exact (h1_eq f₁).trans (h1_eq f₂).symm
    have hIK_dim : algDim ((A ⧸ I_T) ⧸ IK) = 0 := by
      rw [← algDim_quotient_radical IK]; exact hIK_rad0
    change algDim ((A ⧸ I_T) ⧸ IK) + algDim (Abar ⧸ Ibar) = algDim (A ⧸ I_T) at hdim_form
    omega
  exact ⟨hIbar_hopf, hIbar_dom, hIbar_torus, hdim_eq⟩

/-- **Conjugacy of maximal tori in connected solvable algebraic groups by `B_u(k)`**
(Borel §10.6(4), Humphreys §19.2, Springer §6.3.5, completely characteristic-free):
any two maximal tori `T₁ = Spec (A ⧸ I₁)` and `T₂ = Spec (A ⧸ I₂)` of a connected solvable
affine algebraic group `B = Spec A` over `k = k̄` are conjugate by a unipotent element `u ∈ B_u(k)`
(`Ideal.comap (conjAlgEquiv u).toRingHom I₂ = I₁`, i.e., `u * T₂(k) * u⁻¹ = T₁(k)`). -/
theorem maximalTori_conjugate_in_solvable {A : Type u}
    [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hsolv : Group.IsSolvable (WithConv (A →ₐ[k] k)))
    (I₁ : Ideal A) [I₁.IsHopfIdeal k] [IsDomain (A ⧸ I₁)]
    (hT₁ : IsTorus k (Spec[k] (A ⧸ I₁)))
    (hdim₁ : algDim (A ⧸ I₁) = algDim A - algDim (A ⧸ unipotentPartIdeal k A))
    (I₂ : Ideal A) [I₂.IsHopfIdeal k] [IsDomain (A ⧸ I₂)]
    (hT₂ : IsTorus k (Spec[k] (A ⧸ I₂)))
    (hdim₂ : algDim (A ⧸ I₂) = algDim A - algDim (A ⧸ unipotentPartIdeal k A)) :
    ∃ u : WithConv (A →ₐ[k] k), IsUnipotentPoint u ∧
      Ideal.comap (conjAlgEquiv u).toRingHom I₂ = I₁ := by
  classical
  -- Strong induction on `n = algDim A`.
  suffices h : ∀ (n : ℕ) (A : Type u) [CommRing A] [IsDomain A] [HopfAlgebra k A]
      [Algebra.FiniteType k A], algDim A = n → Group.IsSolvable (WithConv (A →ₐ[k] k)) →
      ∀ (I₁ : Ideal A) [I₁.IsHopfIdeal k] [IsDomain (A ⧸ I₁)],
        IsTorus k (Spec[k] (A ⧸ I₁)) →
        algDim (A ⧸ I₁) = algDim A - algDim (A ⧸ unipotentPartIdeal k A) →
      ∀ (I₂ : Ideal A) [I₂.IsHopfIdeal k] [IsDomain (A ⧸ I₂)],
        IsTorus k (Spec[k] (A ⧸ I₂)) →
        algDim (A ⧸ I₂) = algDim A - algDim (A ⧸ unipotentPartIdeal k A) →
      ∃ u : WithConv (A →ₐ[k] k), IsUnipotentPoint u ∧
        Ideal.comap (conjAlgEquiv u).toRingHom I₂ = I₁ by
    exact h (algDim A) A rfl hsolv I₁ hT₁ hdim₁ I₂ hT₂ hdim₂
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A _ _ _ _ hdimA hsolv I₁ _ _ hT₁ hdim₁ I₂ _ _ hT₂ hdim₂
    have ih' : ∀ (B : Type u) [CommRing B] [IsDomain B] [HopfAlgebra k B] [Algebra.FiniteType k B],
        algDim B < algDim A → Group.IsSolvable (WithConv (B →ₐ[k] k)) →
        ∀ (J₁ : Ideal B) [J₁.IsHopfIdeal k] [IsDomain (B ⧸ J₁)],
          IsTorus k (Spec[k] (B ⧸ J₁)) →
          algDim (B ⧸ J₁) = algDim B - algDim (B ⧸ unipotentPartIdeal k B) →
        ∀ (J₂ : Ideal B) [J₂.IsHopfIdeal k] [IsDomain (B ⧸ J₂)],
          IsTorus k (Spec[k] (B ⧸ J₂)) →
          algDim (B ⧸ J₂) = algDim B - algDim (B ⧸ unipotentPartIdeal k B) →
        ∃ u : WithConv (B →ₐ[k] k), IsUnipotentPoint u ∧
          Ideal.comap (conjAlgEquiv u).toRingHom J₂ = J₁ :=
      fun B _ _ _ _ hlt => ih (algDim B) (hdimA ▸ hlt) B rfl
    have ⟨hIu_hopf, hIu_red, hIu_kills, hIu_mul, hIu_inv, hIu_conj, _⟩ :=
      unipotentPartIdeal_properties_of_solvable (k := k) (A := A) hsolv
    -- Helper: two reduced Hopf ideals with the same `k`-points are equal.
    have heq_of_same_pts : ∀ (J₁ J₂ : Ideal A) [IsDomain (A ⧸ J₁)] [IsDomain (A ⧸ J₂)],
        (∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A J₁ g ↔ KillsIdeal k A J₂ g) → J₁ = J₂ := by
      intro J₁ J₂ _ _ hiff
      have _ : Algebra.FiniteType k (A ⧸ J₁) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J₁) Ideal.Quotient.mk_surjective
      have _ : Algebra.FiniteType k (A ⧸ J₂) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J₂) Ideal.Quotient.mk_surjective
      apply le_antisymm
      · intro a ha
        have hnil : IsNilpotent (Ideal.Quotient.mk J₂ a) := by
          refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
          let g : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k J₂))
          have hg2 : KillsIdeal k A J₂ g := fun x hx => by
            change f (Ideal.Quotient.mk J₂ x) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
          exact ((hiff g).mpr hg2) a ha
        exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
      · intro a ha
        have hnil : IsNilpotent (Ideal.Quotient.mk J₁ a) := by
          refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
          let g : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k J₁))
          have hg1 : KillsIdeal k A J₁ g := fun x hx => by
            change f (Ideal.Quotient.mk J₁ x) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
          exact ((hiff g).mp hg1) a ha
        exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
    -- Helper: conjugating a torus ideal `J` by `z` gives a torus ideal `J' = J.comap (conjAlgEquiv z)`
    -- cutting out `z * T(k) * z⁻¹`.
    have hconj_torus : ∀ (z : WithConv (A →ₐ[k] k)) (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
        IsTorus k (Spec[k] (A ⧸ J)) →
        let J' := Ideal.comap (conjAlgEquiv z).toRingHom J
        ∃ (_ : J'.IsHopfIdeal k), IsDomain (A ⧸ J') ∧
        IsTorus k (Spec[k] (A ⧸ J')) ∧
        algDim (A ⧸ J') = algDim (A ⧸ J) ∧
        (∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A J' g ↔ KillsIdeal k A J (z⁻¹ * g * z)) := by
      intro z J _ _ hTJ J'
      have hJ'_ker : J' = RingHom.ker ((Bialgebra.Quotient.mkBialgHom J).comp (conjBialgEquiv z).toBialgHom).toAlgHom.toRingHom := by
        ext a; change conjAlgEquiv z a ∈ J ↔ Ideal.Quotient.mk J (conjAlgEquiv z a) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.symm
      have hJ'_hopf : J'.IsHopfIdeal k := by
        rw [hJ'_ker]; exact isHopfIdeal_ker_bialgHom _
      let eJ_alg : (A ⧸ J') ≃ₐ[k] (A ⧸ J) :=
        AlgEquiv.ofBijective
          (Ideal.Quotient.liftₐ J' ((Ideal.Quotient.mkₐ k J).comp (conjAlgEquiv z).toAlgHom)
            (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
          intro x y h
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
          apply Ideal.Quotient.eq.mpr
          change conjAlgEquiv z (a - b) ∈ J
          rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact h, by
          intro y
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
          refine ⟨Ideal.Quotient.mk J' ((conjAlgEquiv z).symm a), ?_⟩
          change Ideal.Quotient.mk J (conjAlgEquiv z ((conjAlgEquiv z).symm a)) = _
          rw [AlgEquiv.apply_symm_apply]⟩
      have hJ'_dom : IsDomain (A ⧸ J') :=
        Function.Injective.isDomain eJ_alg.toRingEquiv.toRingHom eJ_alg.injective
      let eJ_bialg : (A ⧸ J') ≃ₐc[k] (A ⧸ J) :=
        { __ := eJ_alg
          map_smul' := map_smul eJ_alg
          counit_comp := by
            apply LinearMap.ext; intro x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            change Coalgebra.counit (R := k) (Ideal.Quotient.mk J (conjAlgEquiv z a)) =
              Coalgebra.counit (R := k) (Ideal.Quotient.mk J' a)
            rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
            exact AlgHom.congr_fun (counit_comp_conjAlgEquiv (k := k) (A := A) z) a
          map_comp_comul := by
            apply LinearMap.ext; intro x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            simp only [LinearMap.comp_apply]
            change TensorProduct.map eJ_alg.toLinearMap eJ_alg.toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk J' a)) =
              Coalgebra.comul (R := k) (Ideal.Quotient.mk J (conjAlgEquiv z a))
            rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
            have h1 := LinearMap.congr_fun (conjBialgEquiv z).toBialgHom.map_comp_comul a
            simp only [LinearMap.comp_apply] at h1
            change TensorProduct.map (conjAlgEquiv z).toLinearMap (conjAlgEquiv z).toLinearMap
              (Coalgebra.comul (R := k) a) = Coalgebra.comul (R := k) (conjAlgEquiv z a) at h1
            rw [← h1]
            have h2 : TensorProduct.map eJ_alg.toLinearMap eJ_alg.toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k J').toLinearMap (Ideal.Quotient.mkₐ k J').toLinearMap =
                TensorProduct.map (Ideal.Quotient.mkₐ k J).toLinearMap (Ideal.Quotient.mkₐ k J).toLinearMap ∘ₗ
                TensorProduct.map (conjAlgEquiv z).toLinearMap (conjAlgEquiv z).toLinearMap := by
              apply TensorProduct.ext'; intro a₁ a₂; rfl
            exact LinearMap.congr_fun h2 (Coalgebra.comul (R := k) a) }
      obtain ⟨rJ, ⟨eJ_diag⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hTJ
      have hJ'_torus : IsTorus k (Spec[k] (A ⧸ J')) :=
        (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eJ_bialg.trans eJ_diag))
      refine ⟨hJ'_hopf, hJ'_dom, hJ'_torus, algDim_eq_of_ringEquiv eJ_alg.toRingEquiv, fun g => ?_⟩
      constructor
      · intro hg a ha
        have h1 := AlgHom.congr_fun (comp_conjAlgEquiv_symm g z) a
        change g.ofConv ((conjAlgEquiv z).symm a) = (z⁻¹ * g * z).ofConv a at h1
        rw [← h1]
        exact hg ((conjAlgEquiv z).symm a) (by
          change conjAlgEquiv z ((conjAlgEquiv z).symm a) ∈ J
          rwa [AlgEquiv.apply_symm_apply])
      · intro hg b hb
        have h1 := AlgHom.congr_fun (comp_conjAlgEquiv_symm g z) (conjAlgEquiv z b)
        change g.ofConv ((conjAlgEquiv z).symm (conjAlgEquiv z b)) =
          (z⁻¹ * g * z).ofConv (conjAlgEquiv z b) at h1
        rw [AlgEquiv.symm_apply_apply] at h1
        rw [h1]; exact hg (conjAlgEquiv z b) hb
    -- Helper: descending two maximal tori `J₁, J₂` into a smaller connected subgroup `H = Spec (A ⧸ I_H)`
    -- and applying IH there.
    have hdescend_ih : ∀ (I_H : Ideal A) [I_H.IsHopfIdeal k] [IsDomain (A ⧸ I_H)],
        algDim (A ⧸ I_H) < algDim A →
        I_H ≤ I₁ →
        ∀ (I₂' : Ideal A) [I₂'.IsHopfIdeal k] [IsDomain (A ⧸ I₂')],
          IsTorus k (Spec[k] (A ⧸ I₂')) →
          algDim (A ⧸ I₂') = algDim A - algDim (A ⧸ unipotentPartIdeal k A) →
          I_H ≤ I₂' →
          ∃ v : WithConv (A →ₐ[k] k), IsUnipotentPoint v ∧
            Ideal.comap (conjAlgEquiv v).toRingHom I₂' = I₁ := by
      intro I_H _ _ hH_lt hIH_le_1 I₂' _ _ hT₂' hdim₂' hIH_le_2
      have _ : Algebra.FiniteType k (A ⧸ I_H) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_H) Ideal.Quotient.mk_surjective
      let embH := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H)
      have hembH_inj : Function.Injective embH := fun x y hxy => by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact AlgHom.congr_fun (congrArg WithConv.ofConv hxy) a
      have hH_solv : Group.IsSolvable (WithConv ((A ⧸ I_H) →ₐ[k] k)) :=
        Group.isSolvable_of_isSolvable_injective hembH_inj
      -- Push `I₁` and `I₂'` to `A ⧸ I_H` via `Ideal.map (Ideal.Quotient.mk I_H)`.
      have hpush_H : ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
          IsTorus k (Spec[k] (A ⧸ J)) → I_H ≤ J →
          let Jbar : Ideal (A ⧸ I_H) := J.map (Ideal.Quotient.mk I_H)
          ∃ (_ : Jbar.IsHopfIdeal k), IsDomain ((A ⧸ I_H) ⧸ Jbar) ∧
          IsTorus k (Spec[k] ((A ⧸ I_H) ⧸ Jbar)) ∧
          algDim ((A ⧸ I_H) ⧸ Jbar) = algDim (A ⧸ J) ∧
          Jbar.comap (Ideal.Quotient.mk I_H) = J := by
        intro J _ _ hTJ hle Jbar
        let eJ_alg : ((A ⧸ I_H) ⧸ Jbar) ≃ₐ[k] (A ⧸ J) :=
          AlgEquiv.ofBijective
            (Ideal.Quotient.liftₐ Jbar (Ideal.Quotient.liftₐ I_H (Ideal.Quotient.mkₐ k J)
              (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha))) (by
              intro y hy
              rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
              obtain ⟨a, ha, rfl⟩ := hy
              exact Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
            intro x y h
            obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
            obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x'
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y'
            apply Ideal.Quotient.eq.mpr; rw [← map_sub]
            exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp h), by
            intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            exact ⟨Ideal.Quotient.mk Jbar (Ideal.Quotient.mk I_H a), rfl⟩⟩
        have hJbar_hopf : Jbar.IsHopfIdeal k := by
          refine { counit_eq_zero := fun y hy => ?_, map_mkQ_comul_eq_zero := fun y hy => ?_, antipode_mem := fun y hy => ?_ }
          · change y ∈ Ideal.map (Ideal.Quotient.mk I_H) J at hy
            rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
            obtain ⟨a, ha, rfl⟩ := hy
            rw [Bialgebra.Quotient.counit_mk]; exact Submodule.IsCoideal.counit_eq_zero (I := J.restrictScalars k) ha
          · change y ∈ Ideal.map (Ideal.Quotient.mk I_H) J at hy
            rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
            obtain ⟨a, ha, rfl⟩ := hy
            change TensorProduct.map (Ideal.Quotient.mkₐ k Jbar).toLinearMap (Ideal.Quotient.mkₐ k Jbar).toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_H a)) = 0
            rw [Bialgebra.Quotient.comul_mk]
            apply (TensorProduct.congr eJ_alg.toLinearEquiv eJ_alg.toLinearEquiv).injective
            rw [map_zero]
            have hcomp : TensorProduct.map eJ_alg.toLinearMap eJ_alg.toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k Jbar).toLinearMap (Ideal.Quotient.mkₐ k Jbar).toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k I_H).toLinearMap (Ideal.Quotient.mkₐ k I_H).toLinearMap =
                TensorProduct.map (Ideal.Quotient.mkₐ k J).toLinearMap (Ideal.Quotient.mkₐ k J).toLinearMap := by
              apply TensorProduct.ext'; intro x y; rfl
            change (TensorProduct.map eJ_alg.toLinearMap eJ_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k Jbar).toLinearMap (Ideal.Quotient.mkₐ k Jbar).toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_H).toLinearMap (Ideal.Quotient.mkₐ k I_H).toLinearMap)
              (Coalgebra.comul (R := k) a) = 0
            rw [hcomp]
            exact Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := J.restrictScalars k) ha
          · rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
            obtain ⟨a, ha, rfl⟩ := hy
            rw [HopfAlgebra.Quotient.antipode_mk]
            exact Ideal.mem_map_of_mem _ (Ideal.IsHopfIdeal.antipode_mem (R := k) ha)
        have hJbar_dom : IsDomain ((A ⧸ I_H) ⧸ Jbar) :=
          Function.Injective.isDomain eJ_alg.toRingEquiv.toRingHom eJ_alg.injective
        let eJ_bialg : ((A ⧸ I_H) ⧸ Jbar) ≃ₐc[k] (A ⧸ J) :=
          { __ := eJ_alg
            map_smul' := map_smul eJ_alg
            counit_comp := by
              apply LinearMap.ext; intro z
              obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
              change Coalgebra.counit (R := k) (Ideal.Quotient.mk J a) =
                Coalgebra.counit (R := k) (Ideal.Quotient.mk Jbar (Ideal.Quotient.mk I_H a))
              rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
            map_comp_comul := by
              apply LinearMap.ext; intro z
              obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
              simp only [LinearMap.comp_apply]
              change TensorProduct.map eJ_alg.toLinearMap eJ_alg.toLinearMap
                (Coalgebra.comul (R := k) (Ideal.Quotient.mk Jbar (Ideal.Quotient.mk I_H a))) =
                Coalgebra.comul (R := k) (Ideal.Quotient.mk J a)
              rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
              have hcomp : TensorProduct.map eJ_alg.toLinearMap eJ_alg.toLinearMap ∘ₗ
                  TensorProduct.map (Ideal.Quotient.mkₐ k Jbar).toLinearMap (Ideal.Quotient.mkₐ k Jbar).toLinearMap ∘ₗ
                  TensorProduct.map (Ideal.Quotient.mkₐ k I_H).toLinearMap (Ideal.Quotient.mkₐ k I_H).toLinearMap =
                  TensorProduct.map (Ideal.Quotient.mkₐ k J).toLinearMap (Ideal.Quotient.mkₐ k J).toLinearMap := by
                apply TensorProduct.ext'; intro x y; rfl
              exact LinearMap.congr_fun hcomp (Coalgebra.comul (R := k) a) }
        obtain ⟨rJ, ⟨eJ_diag⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hTJ
        have hJbar_torus : IsTorus k (Spec[k] ((A ⧸ I_H) ⧸ Jbar)) :=
          (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eJ_bialg.trans eJ_diag))
        refine ⟨hJbar_hopf, hJbar_dom, hJbar_torus, algDim_eq_of_ringEquiv eJ_alg.toRingEquiv, ?_⟩
        ext a
        dsimp only [Jbar]
        rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
        constructor
        · rintro ⟨b, hb, hab⟩
          have hsub : b - a ∈ I_H := Ideal.Quotient.eq.mp hab
          have := J.sub_mem hb (hle hsub); simpa using this
        · intro ha; exact ⟨a, ha, rfl⟩
      have ⟨hJ1_hopf, hJ1_dom, hJ1_torus, hJ1_dim, hJ1_comap⟩ := hpush_H I₁ hT₁ hIH_le_1
      have ⟨hJ2_hopf, hJ2_dom, hJ2_torus, hJ2_dim, hJ2_comap⟩ := hpush_H I₂' hT₂' hIH_le_2
      let J₁ : Ideal (A ⧸ I_H) := I₁.map (Ideal.Quotient.mk I_H)
      let J₂ : Ideal (A ⧸ I_H) := I₂'.map (Ideal.Quotient.mk I_H)
      -- Show `algDim (A ⧸ I_H) - algDim H_u = algDim A - algDim B_u`.
      have hH_rank : algDim (A ⧸ I_H) - algDim ((A ⧸ I_H) ⧸ unipotentPartIdeal k (A ⧸ I_H)) =
          algDim A - algDim (A ⧸ unipotentPartIdeal k A) := by
        have hle1 : algDim A - algDim (A ⧸ unipotentPartIdeal k A) ≤
            algDim (A ⧸ I_H) - algDim ((A ⧸ I_H) ⧸ unipotentPartIdeal k (A ⧸ I_H)) := by
          obtain ⟨_, QH, _, _, _, _, inclQH, _, _, _, _, hQH_ker, hQH_dim⟩ :=
            isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable (k := k) (A := A ⧸ I_H) hH_solv
          have h := (torus_rank_bound_and_bijection_of_solvable inclQH hQH_ker J₁ hJ1_torus).1
          rw [hJ1_dim, hdim₁] at h
          omega
        obtain ⟨J_T, _, _, hJT_split, _, hJT_dim⟩ :=
          exists_maximalTorus_le_of_solvable_torus hH_solv J₁ hJ1_torus
        let I_T : Ideal A := J_T.comap (Ideal.Quotient.mk I_H)
        let eT_alg : (A ⧸ I_T) ≃ₐ[k] ((A ⧸ I_H) ⧸ J_T) :=
          AlgEquiv.ofBijective
            (Ideal.Quotient.liftₐ I_T ((Ideal.Quotient.mkₐ k J_T).comp (Ideal.Quotient.mkₐ k I_H))
              (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
            intro x y h
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
            apply Ideal.Quotient.eq.mpr
            change Ideal.Quotient.mk I_H (a - b) ∈ J_T
            rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact h, by
            intro z; obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
            exact ⟨Ideal.Quotient.mk I_T a, rfl⟩⟩
        have _ : I_T.IsHopfIdeal k := by
          refine { counit_eq_zero := fun a ha => ?_, map_mkQ_comul_eq_zero := fun a ha => ?_, antipode_mem := fun a ha => ?_ }
          · have h1 := Submodule.IsCoideal.counit_eq_zero (I := J_T.restrictScalars k) ha
            rwa [Bialgebra.Quotient.counit_mk] at h1
          · have h1 := Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := J_T.restrictScalars k) ha
            change TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_H a)) = 0 at h1
            rw [Bialgebra.Quotient.comul_mk] at h1
            change TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap
              (Coalgebra.comul (R := k) a) = 0
            apply (TensorProduct.congr eT_alg.toLinearEquiv eT_alg.toLinearEquiv).injective
            rw [map_zero]
            have hcomp2 : TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap =
                TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k I_H).toLinearMap (Ideal.Quotient.mkₐ k I_H).toLinearMap := by
              apply TensorProduct.ext'; intro x y; rfl
            change (TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap)
              (Coalgebra.comul (R := k) a) = 0
            rw [hcomp2, LinearMap.comp_apply]; exact h1
          · change Ideal.Quotient.mk I_H (HopfAlgebra.antipode k a) ∈ J_T
            rw [← HopfAlgebra.Quotient.antipode_mk]
            exact Ideal.IsHopfIdeal.antipode_mem (R := k) ha
        have _ : IsDomain (A ⧸ I_T) :=
          Function.Injective.isDomain eT_alg.toRingEquiv.toRingHom eT_alg.injective
        let eT_bialg : (A ⧸ I_T) ≃ₐc[k] ((A ⧸ I_H) ⧸ J_T) :=
          { __ := eT_alg
            map_smul' := map_smul eT_alg
            counit_comp := by
              apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
              change Coalgebra.counit (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_H a)) =
                Coalgebra.counit (R := k) (Ideal.Quotient.mk I_T a)
              rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
            map_comp_comul := by
              apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
              simp only [LinearMap.comp_apply]
              change TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap
                (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_T a)) =
                Coalgebra.comul (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_H a))
              rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
              have hcomp2 : TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap ∘ₗ
                  TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap =
                  TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap ∘ₗ
                  TensorProduct.map (Ideal.Quotient.mkₐ k I_H).toLinearMap (Ideal.Quotient.mkₐ k I_H).toLinearMap := by
                apply TensorProduct.ext'; intro x y; rfl
              exact LinearMap.congr_fun hcomp2 (Coalgebra.comul (R := k) a) }
        obtain ⟨rT, ⟨eT_diag⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus
          ((isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hJT_split)
        have hIT_torus : IsTorus k (Spec[k] (A ⧸ I_T)) :=
          (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eT_bialg.trans eT_diag))
        have hle2 : algDim (A ⧸ I_H) - algDim ((A ⧸ I_H) ⧸ unipotentPartIdeal k (A ⧸ I_H)) ≤
            algDim A - algDim (A ⧸ unipotentPartIdeal k A) := by
          obtain ⟨_, QA, _, _, _, _, inclQA, _, _, _, _, hQA_ker, hQA_dim⟩ :=
            isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable (k := k) (A := A) hsolv
          have h := (torus_rank_bound_and_bijection_of_solvable inclQA hQA_ker I_T hIT_torus).1
          rw [algDim_eq_of_ringEquiv eT_alg.toRingEquiv, hJT_dim] at h; omega
        omega
      obtain ⟨vH, hvH_unip, hvH_conj⟩ :=
        ih' (A ⧸ I_H) hH_lt hH_solv J₁ hJ1_torus (hJ1_dim.trans (hdim₁.trans hH_rank.symm))
          J₂ hJ2_torus (hJ2_dim.trans (hdim₂'.trans hH_rank.symm))
      let mkH := Bialgebra.Quotient.mkBialgHom (R := k) I_H
      have hv_unip := isUnipotentPoint_kPointsPullHom mkH hvH_unip
      let v : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) mkH vH
      have ⟨_, hI2c_dom, _, _, hI2c_kills⟩ := hconj_torus v I₂' hT₂'
      refine ⟨v, hv_unip, heq_of_same_pts (Ideal.comap (conjAlgEquiv v).toRingHom I₂') I₁ fun g => ?_⟩
      rw [hI2c_kills]
      -- Check `KillsIdeal k A I₂' (v⁻¹ * g * v) ↔ KillsIdeal k A I₁ g`.
      have hvH_kills : ∀ x : WithConv ((A ⧸ I_H) →ₐ[k] k),
          KillsIdeal k (A ⧸ I_H) J₂ (vH⁻¹ * x * vH) ↔ KillsIdeal k (A ⧸ I_H) J₁ x := fun x => by
        rw [← hvH_conj]
        constructor
        · intro hx y hy
          have h1 := AlgHom.congr_fun (comp_conjAlgEquiv_symm x vH) (conjAlgEquiv vH y)
          change x.ofConv ((conjAlgEquiv vH).symm (conjAlgEquiv vH y)) =
            (vH⁻¹ * x * vH).ofConv (conjAlgEquiv vH y) at h1
          rw [AlgEquiv.symm_apply_apply] at h1
          rw [h1]; exact hx _ hy
        · intro hx y hy
          have h1 := AlgHom.congr_fun (comp_conjAlgEquiv_symm x vH) y
          change x.ofConv ((conjAlgEquiv vH).symm y) = (vH⁻¹ * x * vH).ofConv y at h1
          rw [← h1]
          exact hx _ (by change conjAlgEquiv vH ((conjAlgEquiv vH).symm y) ∈ J₂; rwa [AlgEquiv.apply_symm_apply])
      constructor
      · intro hg
        have hgH : KillsIdeal k A I_H g := by
          have hvH_mem : KillsIdeal k A I_H v := fun a ha => by
            change vH.ofConv (Ideal.Quotient.mk I_H a) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
          have hvgi : KillsIdeal k A I_H (v⁻¹ * g * v) := fun a ha => hg a (hIH_le_2 ha)
          have hmul1 : KillsIdeal k A I_H (v * (v⁻¹ * g * v) * v⁻¹) := by
            have hv_inv : KillsIdeal k A I_H v⁻¹ := fun a ha => by
              change v.ofConv (HopfAlgebra.antipode k a) = 0
              exact hvH_mem _ (Ideal.IsHopfIdeal.antipode_mem (R := k) ha)
            exact killsIdeal_mul_of_isHopfIdeal I_H (killsIdeal_mul_of_isHopfIdeal I_H hvH_mem hvgi) hv_inv
          have hsimp : v * (v⁻¹ * g * v) * v⁻¹ = g := by group
          rwa [hsimp] at hmul1
        let gH : WithConv ((A ⧸ I_H) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_H g.ofConv hgH)
        have h1 : KillsIdeal k (A ⧸ I_H) J₂ (vH⁻¹ * gH * vH) := fun y hy => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
          have h2 := AlgHom.congr_fun (congrArg WithConv.ofConv (by
            rw [map_mul, map_mul, map_inv] :
            embH (vH⁻¹ * gH * vH) = v⁻¹ * embH gH * v)) a
          have hgH_emb : embH gH = g := by apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; rfl
          rw [hgH_emb] at h2
          change (embH (vH⁻¹ * gH * vH)).ofConv a = 0
          rw [h2]; exact hg a (hJ2_comap ▸ hy)
        have h2 := (hvH_kills gH).mp h1
        intro a ha
        exact h2 (Ideal.Quotient.mk I_H a) (Ideal.mem_map_of_mem _ ha)
      · intro hg
        have hgH : KillsIdeal k A I_H g := fun a ha => hg a (hIH_le_1 ha)
        let gH : WithConv ((A ⧸ I_H) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_H g.ofConv hgH)
        have h1 : KillsIdeal k (A ⧸ I_H) J₁ gH := fun y hy => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
          exact hg a (hJ1_comap ▸ hy)
        have h2 := (hvH_kills gH).mpr h1
        intro a ha
        have h3 := AlgHom.congr_fun (congrArg WithConv.ofConv (by
          rw [map_mul, map_mul, map_inv] :
          embH (vH⁻¹ * gH * vH) = v⁻¹ * embH gH * v)) a
        have hgH_emb : embH gH = g := by apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; rfl
        rw [hgH_emb] at h3
        rw [← h3]
        exact h2 (Ideal.Quotient.mk I_H a) (Ideal.mem_map_of_mem _ ha)
    -- Split into Case 0 (`B` commutative), Case 1 (`B_u` non-commutative), Case 2 (`B_u` commutative, `B` non-commutative).
    by_cases hcomm : ∀ g h : WithConv (A →ₐ[k] k), g * h = h * g
    · -- **Case 0: `B(k)` is commutative — `T₁ = T₂` directly!**
      obtain ⟨_, AQ, _, _, _, _, inclQ, _, _, _, _, hQ_ker, hQ_dim⟩ :=
        isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable (k := k) (A := A) hsolv
      have hbij₁ := (torus_rank_bound_and_bijection_of_solvable inclQ hQ_ker I₁ hT₁).2 (by omega)
      have hbij₂ := (torus_rank_bound_and_bijection_of_solvable inclQ hQ_ker I₂ hT₂).2 (by omega)
      refine ⟨1, isUnipotentPoint_one, ?_⟩
      have h1_id : conjAlgEquiv (1 : WithConv (A →ₐ[k] k)) = AlgEquiv.refl := by
        ext a
        change leftTransAlgHom 1 (rightTransAlgHom (1 : WithConv (A →ₐ[k] k))⁻¹ a) = a
        rw [inv_one, rightTransAlgHom_one, leftTransAlgHom_one]; rfl
      have hcomap1 : Ideal.comap (conjAlgEquiv (1 : WithConv (A →ₐ[k] k))).toRingHom I₂ = I₂ := by
        ext a; simp [h1_id]
      rw [hcomap1]
      refine heq_of_same_pts I₂ I₁ fun g => ?_
      constructor
      · intro hg2
        obtain ⟨t₁, ⟨ht₁, hqt⟩, _⟩ := hbij₁.1 (kPointsPullHom (k := k) inclQ g)
        have hdiff_u : IsUnipotentPoint (t₁⁻¹ * g) :=
          (hQ_ker _).mp (by
            change kPointsPullHom (k := k) inclQ (t₁⁻¹ * g) = 1
            rw [map_mul, map_inv, hqt, inv_mul_cancel])
        have hdiff_ss : IsSemisimplePoint (t₁⁻¹ * g) :=
          isSemisimplePoint_mul_of_commute
            (isSemisimplePoint_inv (isSemisimplePoint_of_killsIdeal_isTorus I₁ hT₁ ht₁))
            (isSemisimplePoint_of_killsIdeal_isTorus I₂ hT₂ hg2) (hcomm _ _)
        have huniq := jordan_unique hdiff_ss isUnipotentPoint_one (Commute.one_right _) (mul_one _).symm
        rw [← hdiff_u] at huniq
        have h1 : g = t₁ := (inv_mul_eq_one.mp huniq.2.symm).symm
        rwa [h1]
      · intro hg1
        obtain ⟨t₂, ⟨ht₂, hqt⟩, _⟩ := hbij₂.1 (kPointsPullHom (k := k) inclQ g)
        have hdiff_u : IsUnipotentPoint (t₂⁻¹ * g) :=
          (hQ_ker _).mp (by
            change kPointsPullHom (k := k) inclQ (t₂⁻¹ * g) = 1
            rw [map_mul, map_inv, hqt, inv_mul_cancel])
        have hdiff_ss : IsSemisimplePoint (t₂⁻¹ * g) :=
          isSemisimplePoint_mul_of_commute
            (isSemisimplePoint_inv (isSemisimplePoint_of_killsIdeal_isTorus I₂ hT₂ ht₂))
            (isSemisimplePoint_of_killsIdeal_isTorus I₁ hT₁ hg1) (hcomm _ _)
        have huniq := jordan_unique hdiff_ss isUnipotentPoint_one (Commute.one_right _) (mul_one _).symm
        rw [← hdiff_u] at huniq
        have h1 : g = t₂ := (inv_mul_eq_one.mp huniq.2.symm).symm
        rwa [h1]
    · by_cases hBu_comm : ∃ u₁ u₂ : WithConv (A →ₐ[k] k),
          IsUnipotentPoint u₁ ∧ IsUnipotentPoint u₂ ∧ u₁ * u₂ ≠ u₂ * u₁
      · -- **Case 1: `B_u` is non-commutative — quotient by `Z₀ = [B_u, B_u]`!**
        obtain ⟨I_Z0, _, _, Abar, _, _, _, _, incl, hincl_inj, hπ_surj, hπ_ker, hAbar_solv,
          hZ0_unip, hZ0_pos, hZ0_lt_Iu, hAbar_lt, hdim_sum, hrank_eq⟩ :=
          noncomm_unipotent_quotient_reduction hsolv
            (fun h => let ⟨u₁, u₂, hu₁, hu₂, hne⟩ := hBu_comm; hne (h u₁ u₂ hu₁ hu₂))
        have hker_unip : ∀ g, kPointsPullHom (k := k) incl g = 1 → IsUnipotentPoint g :=
          fun g hg => hZ0_unip g ((hπ_ker g).mp hg)
        have ⟨hIb1_hopf, hIb1_dom, hIb1_torus, hIb1_dim⟩ :=
          push_torus_of_unipotent_ker incl hker_unip I₁ hT₁
        have ⟨hIb2_hopf, hIb2_dom, hIb2_torus, hIb2_dim⟩ :=
          push_torus_of_unipotent_ker incl hker_unip I₂ hT₂
        let Ibar₁ : Ideal Abar := I₁.comap incl.toAlgHom.toRingHom
        let Ibar₂ : Ideal Abar := I₂.comap incl.toAlgHom.toRingHom
        -- Apply IH in `Abar` to conjugate `Ibar₂` to `Ibar₁` by `ubar ∈ B̄_u(k)`.
        obtain ⟨ubar, hubar_unip, hubar_conj⟩ :=
          ih' Abar hAbar_lt hAbar_solv Ibar₁ hIb1_torus
            (hIb1_dim.trans (hdim₁.trans hrank_eq.symm)) Ibar₂ hIb2_torus
            (hIb2_dim.trans (hdim₂.trans hrank_eq.symm))
        -- Lift `ubar` to `u₀ ∈ B_u(k)`.
        obtain ⟨u₀, hu₀_eq⟩ := hπ_surj ubar
        have hu₀_unip : IsUnipotentPoint u₀ := by
          have hs_ker : kPointsPullHom (k := k) incl (jordanSemisimple u₀) = 1 := by
            have h1 := (jordan_map_bialgHom incl u₀).1
            change jordanSemisimple (kPointsPullHom (k := k) incl u₀) =
              kPointsPullHom (k := k) incl (jordanSemisimple u₀) at h1
            rw [← h1, hu₀_eq]
            have huniq := jordan_unique isSemisimplePoint_one hubar_unip (Commute.one_left _) (one_mul _).symm
            exact huniq.1.symm
          have hs_u : IsUnipotentPoint (jordanSemisimple u₀) := hker_unip _ hs_ker
          have huniq := jordan_unique (isSemisimplePoint_jordanSemisimple u₀) isUnipotentPoint_one
            (Commute.one_right _) (mul_one _).symm
          rw [← hs_u] at huniq
          have hs1 : jordanSemisimple u₀ = 1 := huniq.2.symm
          have hu_eq : u₀ = jordanUnipotent u₀ := by
            have hmul := jordan_mul u₀
            rw [hs1, one_mul] at hmul; exact hmul
          rw [hu_eq]; exact isUnipotentPoint_jordanUnipotent u₀
        -- Conjugate `I₂` by `u₀`: `I₂' = I₂.comap (conjAlgEquiv u₀)`.
        have ⟨hI2'_hopf, hI2'_dom, hI2'_torus, hI2'_dim, hI2'_kills⟩ := hconj_torus u₀ I₂ hT₂
        let I₂' : Ideal A := Ideal.comap (conjAlgEquiv u₀).toRingHom I₂
        -- Pull back `Ibar₁` to `H = π⁻¹(T̄₁) ≤ B`.
        have ⟨hIH_hopf, hIH_dom, hIH_kills, hIH_dim⟩ :=
          pullback_connected_of_connected_kernel incl hπ_surj I_Z0 hπ_ker Ibar₁
        let I_H : Ideal A := (Ideal.map incl.toAlgHom.toRingHom Ibar₁).radical
        have hH_lt : algDim (A ⧸ I_H) < algDim A := by
          rw [hIH_dim, hIb1_dim, hdim₁]
          have hIu_le : algDim (A ⧸ unipotentPartIdeal k A) ≤ algDim A := by
            have ⟨_, Q, _, _, _, _, _, _, _, _, _, _, hdimQ⟩ :=
              isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable (k := k) (A := A) hsolv
            omega
          omega
        -- Both `I₁` and `I₂'` contain `I_H`.
        have hIH_le_1 : I_H ≤ I₁ := by
          have hraw : Ideal.map incl.toAlgHom.toRingHom Ibar₁ ≤ I₁ :=
            Ideal.map_le_iff_le_comap.mpr le_rfl
          have hrad := Ideal.radical_mono hraw
          rwa [((Ideal.Quotient.isDomain_iff_prime I₁).mp inferInstance).radical] at hrad
        have hIH_le_2' : I_H ≤ I₂' := by
          intro a ha
          have _ : Algebra.FiniteType k (A ⧸ I₂') :=
            Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I₂') Ideal.Quotient.mk_surjective
          have hnil : IsNilpotent (Ideal.Quotient.mk I₂' a) := by
            refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
            let g : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k I₂'))
            have hg2' : KillsIdeal k A I₂' g := fun x hx => by
              change f (Ideal.Quotient.mk I₂' x) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
            have hg2 : KillsIdeal k A I₂ (u₀⁻¹ * g * u₀) := (hI2'_kills g).mp hg2'
            have hgb2 : KillsIdeal k Abar Ibar₂ (ubar⁻¹ * kPointsPullHom (k := k) incl g * ubar) := fun b hb => by
              rw [← hu₀_eq, ← map_inv, ← map_mul, ← map_mul]
              exact hg2 (incl b) hb
            have hgb1 : KillsIdeal k Abar Ibar₁ (kPointsPullHom (k := k) incl g) := fun b hb => by
              rw [← hubar_conj] at hb
              have h1 := AlgHom.congr_fun (comp_conjAlgEquiv_symm (kPointsPullHom (k := k) incl g) ubar) (conjAlgEquiv ubar b)
              change (kPointsPullHom (k := k) incl g).ofConv ((conjAlgEquiv ubar).symm (conjAlgEquiv ubar b)) =
                (ubar⁻¹ * kPointsPullHom (k := k) incl g * ubar).ofConv (conjAlgEquiv ubar b) at h1
              rw [AlgEquiv.symm_apply_apply] at h1
              rw [h1]; exact hgb2 (conjAlgEquiv ubar b) hb
            exact ((hIH_kills g).mpr hgb1) a ha
          exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
        obtain ⟨v, hv_unip, hv_conj⟩ :=
          hdescend_ih I_H hH_lt hIH_le_1 I₂' hI2'_torus (hI2'_dim.trans hdim₂) hIH_le_2'
        refine ⟨v * u₀, hIu_mul v u₀ hv_unip hu₀_unip, ?_⟩
        have ⟨_, hI2vu_dom, _, _, hI2vu_kills⟩ := hconj_torus (v * u₀) I₂ hT₂
        refine heq_of_same_pts (Ideal.comap (conjAlgEquiv (v * u₀)).toRingHom I₂) I₁ fun g => ?_
        rw [hI2vu_kills]
        have h1 : KillsIdeal k A I₂' (v⁻¹ * g * v) ↔ KillsIdeal k A I₁ g := by
          rw [← hv_conj]
          constructor
          · intro hg a ha
            have h2 := AlgHom.congr_fun (comp_conjAlgEquiv_symm g v) (conjAlgEquiv v a)
            change g.ofConv ((conjAlgEquiv v).symm (conjAlgEquiv v a)) = (v⁻¹ * g * v).ofConv (conjAlgEquiv v a) at h2
            rw [AlgEquiv.symm_apply_apply] at h2; rw [h2]; exact hg _ ha
          · intro hg a ha
            have h2 := AlgHom.congr_fun (comp_conjAlgEquiv_symm g v) a
            change g.ofConv ((conjAlgEquiv v).symm a) = (v⁻¹ * g * v).ofConv a at h2
            rw [← h2]; exact hg _ (by change conjAlgEquiv v ((conjAlgEquiv v).symm a) ∈ I₂'; rwa [AlgEquiv.apply_symm_apply])
        rw [← h1, hI2'_kills]
        have heq_g : (v * u₀)⁻¹ * g * (v * u₀) = u₀⁻¹ * (v⁻¹ * g * v) * u₀ := by group
        rw [heq_g]
      · -- **Case 2: `B_u` is commutative, `B` is non-commutative!**
        have hU_comm : ∀ x y : WithConv (A →ₐ[k] k), IsUnipotentPoint x → IsUnipotentPoint y → x * y = y * x := by
          intro x y hx hy; by_contra hne; exact hBu_comm ⟨x, y, hx, hy, hne⟩
        obtain ⟨_, AQ, _, _, _, _, inclQ, _, _, _, _, hQ_ker, hQ_dim⟩ :=
          isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable (k := k) (A := A) hsolv
        have hbij₁ := (torus_rank_bound_and_bijection_of_solvable inclQ hQ_ker I₁ hT₁).2 (by omega)
        have hbij₂ := (torus_rank_bound_and_bijection_of_solvable inclQ hQ_ker I₂ hT₂).2 (by omega)
        -- Step 2.1: `T₁` is not central in `B` (else `B(k) = T₁(k) · B_u(k)` is commutative).
        have hCT1_ne_bot : centraliserIdeal k A I₁ ≠ ⊥ := by
          intro hbot
          apply hcomm
          intro g₁ g₂
          obtain ⟨t₁, ⟨ht₁, hq₁⟩, _⟩ := hbij₁.1 (kPointsPullHom (k := k) inclQ g₁)
          obtain ⟨t₂, ⟨ht₂, hq₂⟩, _⟩ := hbij₁.1 (kPointsPullHom (k := k) inclQ g₂)
          let w₁ := t₁⁻¹ * g₁
          let w₂ := t₂⁻¹ * g₂
          have hw₁ : IsUnipotentPoint w₁ := (hQ_ker _).mp (by
            change kPointsPullHom (k := k) inclQ (t₁⁻¹ * g₁) = 1
            rw [map_mul, map_inv, hq₁, inv_mul_cancel])
          have hw₂ : IsUnipotentPoint w₂ := (hQ_ker _).mp (by
            change kPointsPullHom (k := k) inclQ (t₂⁻¹ * g₂) = 1
            rw [map_mul, map_inv, hq₂, inv_mul_cancel])
          have hg₁ : g₁ = t₁ * w₁ := (mul_inv_cancel_left t₁ g₁).symm
          have hg₂ : g₂ = t₂ * w₂ := (mul_inv_cancel_left t₂ g₂).symm
          have hcent : ∀ (x t : WithConv (A →ₐ[k] k)), KillsIdeal k A I₁ t → x * t = t * x := by
            intro x t ht
            have hx_kill : KillsIdeal k A (centraliserIdeal k A I₁) x := by
              rw [hbot]; intro a ha; rw [Ideal.mem_bot.mp ha, map_zero]
            have h1 := ((killsIdeal_centraliserIdeal_iff k A I₁ x).mp hx_kill) k (AlgHom.id k k) t ht
            have hid : WithConv.toConv ((AlgHom.id k k).comp x.ofConv) = x := by
              apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
            rw [hid] at h1
            exact eq_mul_of_mul_inv_eq h1
          rw [hg₁, hg₂]
          calc
            t₁ * w₁ * (t₂ * w₂) = t₁ * (w₁ * t₂) * w₂ := by group
            _ = t₁ * (t₂ * w₁) * w₂ := by rw [hcent w₁ t₂ ht₂]
            _ = (t₁ * t₂) * (w₁ * w₂) := by group
            _ = (t₂ * t₁) * (w₂ * w₁) := by rw [hcent t₁ t₂ ht₂, hU_comm w₁ w₂ hw₁ hw₂]
            _ = t₂ * (t₁ * w₂) * w₁ := by group
            _ = t₂ * (w₂ * t₁) * w₁ := by rw [← hcent w₂ t₁ ht₁]
            _ = t₂ * w₂ * (t₁ * w₁) := by group
        -- Step 2.2: Choose cocharacter `c : 𝔾_m → B` with `dynamicLeviIdeal k A c = centraliserIdeal k A I₁`.
        obtain ⟨c, hc_eq⟩ := exists_cochar_centraliser_isTorus_eq_dynamicLevi I₁ hT₁
        have hIL_ne_bot : dynamicLeviIdeal k A c ≠ ⊥ := hc_eq ▸ hCT1_ne_bot
        have hIL_ne_top : dynamicLeviIdeal k A c ≠ ⊤ :=
          ((Ideal.Quotient.isDomain_iff_prime (dynamicLeviIdeal k A c)).mp (isDomain_dynamicLevi c)).ne_top
        have hIL_lt : algDim (A ⧸ dynamicLeviIdeal k A c) < algDim A :=
          algDim_quotient_lt_of_ne_bot (k := k) hIL_ne_bot hIL_ne_top
        -- `T₁` is cocommutative (hence commutative on all `T'`-points), so `dynamicLeviIdeal k A c ≤ I₁`.
        have hT₁_commT : ∀ {T' : Type u} [CommRing T'] [Algebra k T']
            (x y : WithConv (A →ₐ[k] T')), KillsIdeal k A I₁ x → KillsIdeal k A I₁ y → x * y = y * x := by
          obtain ⟨r₁, ⟨e₁⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT₁
          intro T' _ _ t₁ t₂ h₁ h₂
          let x₁ : WithConv ((A ⧸ I₁) →ₐ[k] T') := WithConv.toConv (Ideal.Quotient.liftₐ I₁ t₁.ofConv h₁)
          let x₂ : WithConv ((A ⧸ I₁) →ₐ[k] T') := WithConv.toConv (Ideal.Quotient.liftₐ I₁ t₂.ofConv h₂)
          have hcomm_x : x₁ * x₂ = x₂ * x₁ := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
            rw [← e₁.symm_apply_apply z]; generalize e₁ z = f
            induction f using AddMonoidAlgebra.induction_linear with
            | zero => simp
            | add f₁ f₂ ha hb => simp only [map_add, ha, hb]
            | single v r =>
              have hcom_f : Coalgebra.comul (R := k) (AddMonoidAlgebra.single v r) =
                  r • (AddMonoidAlgebra.single v (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single v (1 : k)) := by
                have hsr : AddMonoidAlgebra.single v r = r • AddMonoidAlgebra.single v (1 : k) := by
                  rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
                rw [hsr, map_smul, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
                  Algebra.TensorProduct.one_def, TensorProduct.map_tmul]; rfl
              have hcom : Coalgebra.comul (R := k) (e₁.symm (AddMonoidAlgebra.single v r)) =
                  r • (e₁.symm (AddMonoidAlgebra.single v (1 : k)) ⊗ₜ[k]
                    e₁.symm (AddMonoidAlgebra.single v (1 : k))) := by
                have h1 := LinearMap.congr_fun e₁.symm.toBialgHom.map_comp_comul (AddMonoidAlgebra.single v r)
                simp only [LinearMap.comp_apply] at h1
                change TensorProduct.map e₁.symm.toBialgHom.toLinearMap e₁.symm.toBialgHom.toLinearMap
                  (Coalgebra.comul (R := k) (AddMonoidAlgebra.single v r)) =
                  Coalgebra.comul (R := k) (e₁.symm (AddMonoidAlgebra.single v r)) at h1
                rw [← h1, hcom_f, map_smul, TensorProduct.map_tmul]; rfl
              change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x₁.ofConv x₂.ofConv)
                (Coalgebra.comul (R := k) (e₁.symm (AddMonoidAlgebra.single v r)))) =
                (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x₂.ofConv x₁.ofConv)
                (Coalgebra.comul (R := k) (e₁.symm (AddMonoidAlgebra.single v r))))
              rw [hcom, map_smul, map_smul, map_smul, map_smul, Algebra.TensorProduct.map_tmul,
                Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
                Algebra.TensorProduct.lmul'_apply_tmul, mul_comm]
          let pull1 : WithConv ((A ⧸ I₁) →ₐ[k] T') →* WithConv (A →ₐ[k] T') :=
            { toFun := fun g => WithConv.toConv (g.ofConv.comp (Ideal.Quotient.mkₐ k I₁))
              map_one' := by
                apply WithConv.ext; apply AlgHom.ext; intro a
                change algebraMap k T' (Coalgebra.counit (R := k) (Ideal.Quotient.mk I₁ a)) =
                  algebraMap k T' (Coalgebra.counit (R := k) a)
                rw [Bialgebra.Quotient.counit_mk]
              map_mul' := fun g₁ g₂ => by
                apply WithConv.ext; apply AlgHom.ext; intro a
                change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map g₁.ofConv g₂.ofConv)
                  (Coalgebra.comul (R := k) (Ideal.Quotient.mk I₁ a))) =
                  (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map
                    (g₁.ofConv.comp (Ideal.Quotient.mkₐ k I₁)) (g₂.ofConv.comp (Ideal.Quotient.mkₐ k I₁)))
                    (Coalgebra.comul (R := k) a))
                rw [Bialgebra.Quotient.comul_mk]
                have h2 : (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                    (TensorProduct.map g₁.ofConv.toLinearMap g₂.ofConv.toLinearMap ∘ₗ
                      TensorProduct.map (Ideal.Quotient.mkₐ k I₁).toLinearMap (Ideal.Quotient.mkₐ k I₁).toLinearMap) =
                    (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                      TensorProduct.map (g₁.ofConv.comp (Ideal.Quotient.mkₐ k I₁)).toLinearMap
                        (g₂.ofConv.comp (Ideal.Quotient.mkₐ k I₁)).toLinearMap := by
                  apply TensorProduct.ext'; intro a₁ a₂; rfl
                exact LinearMap.congr_fun h2 (Coalgebra.comul (R := k) a) }
          have h12 := congrArg pull1 hcomm_x
          rw [map_mul, map_mul] at h12
          have hx₁ : pull1 x₁ = t₁ := by apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
          have hx₂ : pull1 x₂ = t₂ := by apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
          rwa [hx₁, hx₂] at h12
        have hT₁_comm : ∀ x y : WithConv (A →ₐ[k] k), KillsIdeal k A I₁ x → KillsIdeal k A I₁ y → x * y = y * x :=
          fun x y hx hy => hT₁_commT x y hx hy
        have hIL_le_I₁ : dynamicLeviIdeal k A c ≤ I₁ := by
          rw [← hc_eq]
          intro a ha
          have _ : Algebra.FiniteType k (A ⧸ I₁) :=
            Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I₁) Ideal.Quotient.mk_surjective
          have hnil : IsNilpotent (Ideal.Quotient.mk I₁ a) := by
            refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
            let t : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k I₁))
            have ht : KillsIdeal k A I₁ t := fun x hx => by
              change f (Ideal.Quotient.mk I₁ x) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
            have hkill_C : KillsIdeal k A (centraliserIdeal k A I₁) t :=
              (killsIdeal_centraliserIdeal_iff k A I₁ t).mpr fun T' _ _ ψ h hh => by
                have ht' : KillsIdeal k A I₁ (WithConv.toConv (ψ.comp t.ofConv)) := fun x hx => by
                  change ψ (t.ofConv x) = 0; rw [ht x hx, map_zero]
                rw [hT₁_commT _ h ht' hh, mul_inv_cancel_right]
            exact hkill_C a ha
          exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
        -- Step 2.3: Choose `lam : kˣ` avoiding the finitely many nonzero `c`-weights, set `t₁ := c(lam)`.
        obtain ⟨S, hS⟩ := exists_finset_pdWeightProj_eq_zero (k := k) (A := A) c
        obtain ⟨lam, hlam⟩ := exists_unit_avoiding_finset_zpow (k := k) S
        let t₁ : WithConv (A →ₐ[k] k) := cocharEval (k := k) c lam
        have ht₁_ss : IsSemisimplePoint t₁ := isSemisimplePoint_cocharEval c lam
        have ht₁_levi : KillsIdeal k A (dynamicLeviIdeal k A c) t₁ :=
          (killsIdeal_levi_iff k t₁).mpr (mem_leviSubgroup_cocharEval c lam)
        -- Show `t₁ ∈ T₁(k)`.
        have ht₁_T₁ : KillsIdeal k A I₁ t₁ := by
          obtain ⟨s, ⟨hs, hqs⟩, _⟩ := hbij₁.1 (kPointsPullHom (k := k) inclQ t₁)
          have hcomm_st : s * t₁ = t₁ * s := by
            have hkill_C : KillsIdeal k A (centraliserIdeal k A I₁) t₁ := hc_eq.symm ▸ ht₁_levi
            have h1 := ((killsIdeal_centraliserIdeal_iff k A I₁ t₁).mp hkill_C) k (AlgHom.id k k) s hs
            have hid : WithConv.toConv ((AlgHom.id k k).comp t₁.ofConv) = t₁ := by
              apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; rfl
            rw [hid] at h1
            exact (eq_mul_of_mul_inv_eq h1).symm
          have hdiff_u : IsUnipotentPoint (s⁻¹ * t₁) :=
            (hQ_ker _).mp (by
              change kPointsPullHom (k := k) inclQ (s⁻¹ * t₁) = 1
              rw [map_mul, map_inv, hqs, inv_mul_cancel])
          have hdiff_ss : IsSemisimplePoint (s⁻¹ * t₁) :=
            isSemisimplePoint_mul_of_commute
              (isSemisimplePoint_inv (isSemisimplePoint_of_killsIdeal_isTorus I₁ hT₁ hs)) ht₁_ss
              (by
                change s⁻¹ * t₁ = t₁ * s⁻¹
                calc
                  s⁻¹ * t₁ = s⁻¹ * (t₁ * s) * s⁻¹ := by group
                  _ = s⁻¹ * (s * t₁) * s⁻¹ := by rw [← hcomm_st]
                  _ = t₁ * s⁻¹ := by group)
          have huniq := jordan_unique hdiff_ss isUnipotentPoint_one (Commute.one_right _) (mul_one _).symm
          rw [← hdiff_u] at huniq
          have heq : t₁ = s := (inv_mul_eq_one.mp huniq.2.symm).symm
          rwa [heq]
        -- Step 2.4: Lift `π_Q(t₁)` to `t₂ ∈ T₂(k)`, factor `w⁻¹ = u⁻ * z₀⁻¹ * u⁺`, and conjugate `t₂` to `t₁`.
        obtain ⟨t₂, ⟨ht₂_T₂, hqt⟩, _⟩ := hbij₂.1 (kPointsPullHom (k := k) inclQ t₁)
        let w : WithConv (A →ₐ[k] k) := t₁⁻¹ * t₂
        have hw_unip : IsUnipotentPoint w :=
          (hQ_ker w).mp (by
            change kPointsPullHom (k := k) inclQ (t₁⁻¹ * t₂) = 1
            rw [map_mul, map_inv, hqt, inv_mul_cancel])
        obtain ⟨u_m, z₀_inv, u_p, hu_m, hz₀_levi, hz₀_inv_unip, hu_p, hw_inv_fac⟩ :=
          unipotent_decomp_of_comm_unipotent hsolv hU_comm c I₁ hT₁ hdim₁ hIL_le_I₁ w⁻¹ (hIu_inv w hw_unip)
        -- Commutativity of `U_B(c)` and `U_B(-c)` (both are subgroups of `B_u`)
        have hUp_comm : ∀ x y : WithConv ((A ⧸ dynamicUnipotentIdeal k A c) →ₐ[k] k), x * y = y * x := by
          intro x y
          let emb := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (dynamicUnipotentIdeal k A c))
          have hinj : Function.Injective emb := fun p q hpq => by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            exact AlgHom.congr_fun (congrArg WithConv.ofConv hpq) a
          have hle := unipotentPartIdeal_le_dynamicUnipotentIdeal_of_solvable hsolv c
          apply hinj; rw [map_mul, map_mul]
          refine hU_comm _ _ ((hIu_kills _).mp fun a ha => ?_) ((hIu_kills _).mp fun a ha => ?_)
          · change x.ofConv (Ideal.Quotient.mk _ a) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha), map_zero]
          · change y.ofConv (Ideal.Quotient.mk _ a) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha), map_zero]
        have hUm_comm : ∀ x y : WithConv ((A ⧸ dynamicUnipotentIdeal k A c.neg) →ₐ[k] k), x * y = y * x := by
          intro x y
          let emb := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (dynamicUnipotentIdeal k A c.neg))
          have hinj : Function.Injective emb := fun p q hpq => by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            exact AlgHom.congr_fun (congrArg WithConv.ofConv hpq) a
          have hle := unipotentPartIdeal_le_dynamicUnipotentIdeal_of_solvable hsolv c.neg
          apply hinj; rw [map_mul, map_mul]
          refine hU_comm _ _ ((hIu_kills _).mp fun a ha => ?_) ((hIu_kills _).mp fun a ha => ?_)
          · change x.ofConv (Ideal.Quotient.mk _ a) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha), map_zero]
          · change y.ofConv (Ideal.Quotient.mk _ a) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha), map_zero]
        -- Solve `t₁⁻¹ * z_p * t₁ * z_p⁻¹ = u_p` in `U_B(c)` (using `lam⁻¹`).
        obtain ⟨z_p, hz_p_kill, hz_p_eq⟩ := commutator_map_surjective_dynamicUnipotent c lam⁻¹
          (fun D m hm0 hpow => by
            by_cases hmS : m ∈ S
            · exfalso; apply hlam m hmS hm0
              simpa [Units.val_inv_eq_inv_val, inv_zpow, inv_eq_one] using hpow
            · exact hS D m hmS) hUp_comm u_p hu_p
        -- Solve `t₁⁻¹ * z_m * t₁ * z_m⁻¹ = u_m` in `U_B(-c)` (using `c.neg` and `lam`, since `cocharEval c.neg lam = t₁⁻¹`).
        obtain ⟨z_m, hz_m_kill, hz_m_eq⟩ := commutator_map_surjective_dynamicUnipotent c.neg lam
          (fun D m hm0 hpow => by
            have hneg_D : pdWeightProj c.neg m D = pdWeightProj c (-m) D := by
              ext a; rw [pdWeightProj_apply, pdWeightProj_apply, dynCoeff_neg]
            rw [hneg_D]
            by_cases hmS : -m ∈ S
            · exfalso; apply hlam (-m) hmS (neg_ne_zero.mpr hm0)
              rw [zpow_neg, inv_eq_one]; exact hpow
            · exact hS D (-m) hmS) hUm_comm u_m hu_m
        have hcochar_inv_eq : cocharEval (k := k) c lam⁻¹ = t₁⁻¹ := cocharEval_inv c lam
        have hcochar_neg_eq : cocharEval (k := k) c.neg lam = t₁⁻¹ := cocharEval_neg c lam
        rw [hcochar_inv_eq, inv_inv] at hz_p_eq
        rw [hcochar_neg_eq, inv_inv] at hz_m_eq
        -- Set `z := z_m * z_p ∈ B_u(k)` and verify `z * t₂ * z⁻¹ = t₁`.
        have hz_m_unip : IsUnipotentPoint z_m :=
          (hIu_kills z_m).mp fun a ha => hz_m_kill a (unipotentPartIdeal_le_dynamicUnipotentIdeal_of_solvable hsolv c.neg ha)
        have hz_p_unip : IsUnipotentPoint z_p :=
          (hIu_kills z_p).mp fun a ha => hz_p_kill a (unipotentPartIdeal_le_dynamicUnipotentIdeal_of_solvable hsolv c ha)
        have hu_m_unip : IsUnipotentPoint u_m :=
          (hIu_kills u_m).mp fun a ha => hu_m a (unipotentPartIdeal_le_dynamicUnipotentIdeal_of_solvable hsolv c.neg ha)
        have hu_p_unip : IsUnipotentPoint u_p :=
          (hIu_kills u_p).mp fun a ha => hu_p a (unipotentPartIdeal_le_dynamicUnipotentIdeal_of_solvable hsolv c ha)
        let z : WithConv (A →ₐ[k] k) := z_m * z_p
        have hz_unip : IsUnipotentPoint z := hIu_mul z_m z_p hz_m_unip hz_p_unip
        have hφ_z : t₁⁻¹ * z * t₁ * z⁻¹ = u_m * u_p := by
          have h1 : IsUnipotentPoint (t₁⁻¹ * z_p * t₁) := by
            simpa [inv_inv] using hIu_conj t₁⁻¹ z_p hz_p_unip
          have h2 : IsUnipotentPoint z_m⁻¹ := hIu_inv z_m hz_m_unip
          have h3 : IsUnipotentPoint z_p⁻¹ := hIu_inv z_p hz_p_unip
          calc
            t₁⁻¹ * (z_m * z_p) * t₁ * (z_m * z_p)⁻¹
                = (t₁⁻¹ * z_m * t₁) * (t₁⁻¹ * z_p * t₁) * (z_p⁻¹ * z_m⁻¹) := by group
            _ = (t₁⁻¹ * z_m * t₁) * ((t₁⁻¹ * z_p * t₁) * z_p⁻¹) * z_m⁻¹ := by group
            _ = (t₁⁻¹ * z_m * t₁) * (z_m⁻¹ * ((t₁⁻¹ * z_p * t₁) * z_p⁻¹)) := by
                  rw [mul_assoc, hU_comm _ z_m⁻¹ (hIu_mul _ _ h1 h3) h2]
            _ = (t₁⁻¹ * z_m * t₁ * z_m⁻¹) * (t₁⁻¹ * z_p * t₁ * z_p⁻¹) := by group
            _ = u_m * u_p := by rw [hz_m_eq, hz_p_eq]
        have hzt2 : z * t₂ * z⁻¹ = t₁ * z₀_inv⁻¹ := by
          have ht₂_eq : t₂ = t₁ * w := (mul_inv_cancel_left t₁ t₂).symm
          have hzw_comm : w * z⁻¹ = z⁻¹ * w := hU_comm w z⁻¹ hw_unip (hIu_inv z hz_unip)
          have hstep1 : z * t₂ * z⁻¹ = t₁ * ((t₁⁻¹ * z * t₁ * z⁻¹) * w) := by
            rw [ht₂_eq]
            calc
              z * (t₁ * w) * z⁻¹ = z * t₁ * (w * z⁻¹) := by group
              _ = z * t₁ * (z⁻¹ * w) := by rw [hzw_comm]
              _ = t₁ * ((t₁⁻¹ * z * t₁ * z⁻¹) * w) := by group
          rw [hstep1, hφ_z]
          have hw_eq : w = u_p⁻¹ * z₀_inv⁻¹ * u_m⁻¹ := by
            have := congrArg Inv.inv hw_inv_fac
            simpa [inv_inv, mul_inv_rev, mul_assoc] using this
          rw [hw_eq]
          have hup_comm : u_p * (u_p⁻¹ * z₀_inv⁻¹) = z₀_inv⁻¹ := by group
          have h1 : (u_m * u_p) * (u_p⁻¹ * z₀_inv⁻¹ * u_m⁻¹) = u_m * (z₀_inv⁻¹ * u_m⁻¹) := by group
          rw [h1, hU_comm z₀_inv⁻¹ u_m⁻¹ (hIu_inv z₀_inv hz₀_inv_unip) (hIu_inv u_m hu_m_unip)]
          group
        -- By `jordan_unique`, `z₀_inv⁻¹ = 1` and `z * t₂ * z⁻¹ = t₁`.
        have hz_t2_eq_t1 : z * t₂ * z⁻¹ = t₁ := by
          have hzt2_ss : IsSemisimplePoint (z * t₂ * z⁻¹) := by
            have hconj_eq : z * t₂ * z⁻¹ = kPointsPullHom (k := k) (conjBialgEquiv z).toBialgHom t₂ := by
              apply WithConv.ofConv_injective; exact (comp_conjAlgEquiv t₂ z).symm
            rw [hconj_eq]
            exact isSemisimplePoint_kPointsPullHom (conjBialgEquiv z).toBialgHom
              (isSemisimplePoint_of_killsIdeal_isTorus I₂ hT₂ ht₂_T₂)
          have hcomm_tz : Commute t₁ z₀_inv⁻¹ := by
            have hkill_C : KillsIdeal k A (centraliserIdeal k A I₁) z₀_inv := hc_eq.symm ▸ hz₀_levi
            have h1 := ((killsIdeal_centraliserIdeal_iff k A I₁ z₀_inv).mp hkill_C) k (AlgHom.id k k) t₁ ht₁_T₁
            have hid : WithConv.toConv ((AlgHom.id k k).comp z₀_inv.ofConv) = z₀_inv := by
              apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; rfl
            rw [hid] at h1
            have hcomm0 : z₀_inv * t₁ = t₁ * z₀_inv := eq_mul_of_mul_inv_eq h1
            change t₁ * z₀_inv⁻¹ = z₀_inv⁻¹ * t₁
            calc
              t₁ * z₀_inv⁻¹ = z₀_inv⁻¹ * (z₀_inv * t₁) * z₀_inv⁻¹ := by group
              _ = z₀_inv⁻¹ * (t₁ * z₀_inv) * z₀_inv⁻¹ := by rw [hcomm0]
              _ = z₀_inv⁻¹ * t₁ := by group
          have huniq := jordan_unique ht₁_ss (hIu_inv z₀_inv hz₀_inv_unip) hcomm_tz hzt2
          rw [← hzt2_ss] at huniq
          exact huniq.1.symm
        -- Step 2.5: Conjugate `T₂` by `z` to `T₂'`, both `T₁` and `T₂'` lie in `C_B(t₁)°`, with `algDim C_B(t₁)° < algDim B`.
        have ⟨hI2'_hopf, hI2'_dom, hI2'_torus, hI2'_dim, hI2'_kills⟩ := hconj_torus z I₂ hT₂
        let I₂' : Ideal A := Ideal.comap (conjAlgEquiv z).toRingHom I₂
        let I_Ct : Ideal A := centraliserSetIdeal k A {t₁}
        let I_Ct_rad : Ideal A := I_Ct.radical
        have _ : I_Ct_rad.IsHopfIdeal k := isHopfIdeal_radical (k := k) (A := A) I_Ct
        have _ : _root_.IsReduced (A ⧸ I_Ct_rad) := by
          rw [isReduced_iff]; intro x ⟨r, hr⟩
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hr
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.radical_isRadical I_Ct ⟨r, hr⟩)
        have _ : Algebra.FiniteType k (A ⧸ I_Ct_rad) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Ct_rad) Ideal.Quotient.mk_surjective
        have ⟨hIC0_hopf, hIC0_dom, hrad_le_C0, _, hC0_le_of_prime⟩ :=
          identityComponentPull_properties (k := k) I_Ct_rad
        let I_C0 : Ideal A := (identityComponentIdeal k (A ⧸ I_Ct_rad)).comap (Ideal.Quotient.mk I_Ct_rad)
        have _ : Algebra.FiniteType k (A ⧸ I_C0) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_C0) Ideal.Quotient.mk_surjective
        -- Prove `algDim (A ⧸ I_C0) ≤ algDim (A ⧸ dynamicLeviIdeal k A c) < algDim A`.
        have hIC0_lt : algDim (A ⧸ I_C0) < algDim A := by
          have hkill_le : pointDerivationKill (k := k) I_C0 ≤
              pointDerivationKill (k := k) (dynamicLeviIdeal k A c) := by
            intro D hD
            rw [mem_pointDerivationKill_dynamicLevi_iff]
            intro m hm0
            by_cases hmS : m ∈ S
            · -- `D.toDualAlgHom` kills `I_Ct`, so `g_D * t₁_dual * g_D⁻¹ = t₁_dual`.
              let gD : WithConv (A →ₐ[k] DualNumber k) := WithConv.toConv D.toDualAlgHom
              have hgD_kill : KillsIdeal k A I_Ct gD := fun a ha => by
                apply TrivSqZeroExt.ext
                · rw [D.toDualAlgHom_fst]
                  exact Submodule.IsCoideal.counit_eq_zero (I := I_Ct.restrictScalars k) ha
                · rw [D.toDualAlgHom_snd]
                  exact hD a (hrad_le_C0 (Ideal.le_radical ha))
              have hcomm_D := (killsIdeal_centraliserSetIdeal_iff k A {t₁} gD).mp hgD_kill t₁ rfl
              let t₁D : WithConv (A →ₐ[k] DualNumber k) := convPost k A (Algebra.ofId k (DualNumber k)) t₁
              have ht₁D_eq : WithConv.toConv ((Algebra.ofId k (DualNumber k)).comp t₁.ofConv) = t₁D := by
                apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rw [convPost_ofConv_apply]; rfl
              rw [ht₁D_eq] at hcomm_D
              have hconj_eq : t₁D * gD * t₁D⁻¹ = gD :=
                (fun {G : Type u} [Group G] (a b : G) (h : a * b * a⁻¹ = b) =>
                  show b * a * b⁻¹ = a by rw [← eq_mul_of_mul_inv_eq h, mul_inv_cancel_right])
                  gD t₁D hcomm_D
              ext a
              have hval := congrArg (fun f : A →ₐ[k] DualNumber k => TrivSqZeroExt.snd (f (dynCoeff k c m a)))
                (congrArg WithConv.ofConv hconj_eq)
              have hwt := cocharEval_conj_dynCoeff (k := k) (T := DualNumber k) c lam m a gD
              change TrivSqZeroExt.snd ((t₁D * gD * t₁D⁻¹).ofConv (dynCoeff k c m a)) =
                TrivSqZeroExt.snd (gD.ofConv (dynCoeff k c m a)) at hval
              rw [hwt, TrivSqZeroExt.snd_smul, smul_eq_mul] at hval
              simp only [gD, PointDerivation.toDualAlgHom_snd] at hval
              have hsub : ((lam : k) ^ m - 1) * pdWeightProj c m D a = 0 := by
                rw [pdWeightProj_apply]; linear_combination hval
              exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hlam m hmS hm0))
            · exact hS D m hmS
          have _ : _root_.IsReduced (A ⧸ dynamicLeviIdeal k A c) := isReduced_dynamicLevi c
          have _ : Algebra.FiniteType k (A ⧸ dynamicLeviIdeal k A c) :=
            Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
          have hdimC0 := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ I_C0)
          have hfinL : Module.Finite k (PointDerivation k (A ⧸ dynamicLeviIdeal k A c)) := inferInstance
          have hdimL := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ dynamicLeviIdeal k A c)
          let eC0 := pointDerivationQuotEquiv (k := k) I_C0
          let eL := pointDerivationQuotEquiv (k := k) (dynamicLeviIdeal k A c)
          have _ : Module.Finite k (pointDerivationKill (k := k) (dynamicLeviIdeal k A c)) :=
            Module.Finite.equiv eL
          have hfin_le : Module.finrank k (pointDerivationKill (k := k) I_C0) ≤
              Module.finrank k (pointDerivationKill (k := k) (dynamicLeviIdeal k A c)) :=
            Submodule.finrank_mono hkill_le
          have hdim_le : algDim (A ⧸ I_C0) ≤ algDim (A ⧸ dynamicLeviIdeal k A c) := by
            rw [← hdimC0, ← hdimL, eC0.finrank_eq, eL.finrank_eq]; exact hfin_le
          omega
        -- Both `T₁` and `T₂'` commute with `t₁`, hence lie in `C_B(t₁)°` (`I_C0 ≤ I₁` and `I_C0 ≤ I₂'`).
        have hIC0_le_1 : I_C0 ≤ I₁ := by
          refine hC0_le_of_prime I₁ ?_ ((Ideal.Quotient.isDomain_iff_prime I₁).mp inferInstance)
            (fun a ha => Submodule.IsCoideal.counit_eq_zero (I := I₁.restrictScalars k) ha)
          have hraw : I_Ct ≤ I₁ := by
            intro a ha
            have _ : Algebra.FiniteType k (A ⧸ I₁) :=
              Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I₁) Ideal.Quotient.mk_surjective
            have hnil : IsNilpotent (Ideal.Quotient.mk I₁ a) := by
              refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
              let s : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k I₁))
              have hs : KillsIdeal k A I₁ s := fun x hx => by
                change f (Ideal.Quotient.mk I₁ x) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
              have hs_Ct : KillsIdeal k A I_Ct s := (killsIdeal_centraliserSetIdeal_iff k A {t₁} s).mpr fun y hy => by
                rw [Set.mem_singleton_iff.mp hy]
                have hid : WithConv.toConv ((Algebra.ofId k k).comp t₁.ofConv) = t₁ := by
                  apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; rfl
                rw [hid, hT₁_comm s t₁ hs ht₁_T₁, mul_inv_cancel_right]
              exact hs_Ct a ha
            exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
          have hrad := Ideal.radical_mono hraw
          rwa [((Ideal.Quotient.isDomain_iff_prime I₁).mp inferInstance).radical] at hrad
        have hIC0_le_2' : I_C0 ≤ I₂' := by
          have hT₂_comm : ∀ x y : WithConv (A →ₐ[k] k), KillsIdeal k A I₂ x → KillsIdeal k A I₂ y → x * y = y * x := by
            obtain ⟨r₂, ⟨e₂⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT₂
            intro s₁ s₂ h₁ h₂
            let x₁ : WithConv ((A ⧸ I₂) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I₂ s₁.ofConv h₁)
            let x₂ : WithConv ((A ⧸ I₂) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I₂ s₂.ofConv h₂)
            have hcomm_x : x₁ * x₂ = x₂ * x₁ := by
              apply WithConv.ofConv_injective; apply AlgHom.ext; intro y
              rw [← e₂.symm_apply_apply y]; generalize e₂ y = f
              induction f using AddMonoidAlgebra.induction_linear with
              | zero => simp
              | add f₁ f₂ ha hb => simp only [map_add, ha, hb]
              | single v r =>
                have hcom_f : Coalgebra.comul (R := k) (AddMonoidAlgebra.single v r) =
                    r • (AddMonoidAlgebra.single v (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single v (1 : k)) := by
                  have hsr : AddMonoidAlgebra.single v r = r • AddMonoidAlgebra.single v (1 : k) := by
                    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
                  rw [hsr, map_smul, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
                    Algebra.TensorProduct.one_def, TensorProduct.map_tmul]; rfl
                have hcom : Coalgebra.comul (R := k) (e₂.symm (AddMonoidAlgebra.single v r)) =
                    r • (e₂.symm (AddMonoidAlgebra.single v (1 : k)) ⊗ₜ[k]
                      e₂.symm (AddMonoidAlgebra.single v (1 : k))) := by
                  have h1 := LinearMap.congr_fun e₂.symm.toBialgHom.map_comp_comul (AddMonoidAlgebra.single v r)
                  simp only [LinearMap.comp_apply] at h1
                  change TensorProduct.map e₂.symm.toBialgHom.toLinearMap e₂.symm.toBialgHom.toLinearMap
                    (Coalgebra.comul (R := k) (AddMonoidAlgebra.single v r)) =
                    Coalgebra.comul (R := k) (e₂.symm (AddMonoidAlgebra.single v r)) at h1
                  rw [← h1, hcom_f, map_smul, TensorProduct.map_tmul]; rfl
                change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x₁.ofConv x₂.ofConv)
                  (Coalgebra.comul (R := k) (e₂.symm (AddMonoidAlgebra.single v r)))) =
                  (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x₂.ofConv x₁.ofConv)
                  (Coalgebra.comul (R := k) (e₂.symm (AddMonoidAlgebra.single v r))))
                rw [hcom, map_smul, map_smul, map_smul, map_smul, Algebra.TensorProduct.map_tmul,
                  Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
                  Algebra.TensorProduct.lmul'_apply_tmul, mul_comm]
            have h12 := congrArg (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I₂)) hcomm_x
            rw [map_mul, map_mul] at h12
            have hx₁ : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I₂) x₁ = s₁ := by
              apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
            have hx₂ : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I₂) x₂ = s₂ := by
              apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
            rwa [hx₁, hx₂] at h12
          refine hC0_le_of_prime I₂' ?_ ((Ideal.Quotient.isDomain_iff_prime I₂').mp inferInstance)
            (fun a ha => Submodule.IsCoideal.counit_eq_zero (I := I₂'.restrictScalars k) ha)
          have hraw : I_Ct ≤ I₂' := by
            intro a ha
            have _ : Algebra.FiniteType k (A ⧸ I₂') :=
              Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I₂') Ideal.Quotient.mk_surjective
            have hnil : IsNilpotent (Ideal.Quotient.mk I₂' a) := by
              refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
              let s : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k I₂'))
              have hs' : KillsIdeal k A I₂' s := fun x hx => by
                change f (Ideal.Quotient.mk I₂' x) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
              have hs_Ct : KillsIdeal k A I_Ct s := (killsIdeal_centraliserSetIdeal_iff k A {t₁} s).mpr fun y hy => by
                rw [Set.mem_singleton_iff.mp hy]
                have hid : WithConv.toConv ((Algebra.ofId k k).comp t₁.ofConv) = t₁ := by
                  apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; rfl
                rw [hid, ← hz_t2_eq_t1]
                have hcomm_s2 : (z⁻¹ * s * z) * t₂ = t₂ * (z⁻¹ * s * z) :=
                  hT₂_comm _ t₂ ((hI2'_kills s).mp hs') ht₂_T₂
                calc
                  s * (z * t₂ * z⁻¹) * s⁻¹ = z * ((z⁻¹ * s * z) * t₂) * (z⁻¹ * s⁻¹) := by group
                  _ = z * (t₂ * (z⁻¹ * s * z)) * (z⁻¹ * s⁻¹) := by rw [hcomm_s2]
                  _ = z * t₂ * z⁻¹ := by group
              exact hs_Ct a ha
            exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
          have hrad := Ideal.radical_mono hraw
          rwa [((Ideal.Quotient.isDomain_iff_prime I₂').mp inferInstance).radical] at hrad
        -- Apply IH in `C_B(t₁)° = Spec (A ⧸ I_C0)`.
        obtain ⟨v, hv_unip, hv_conj⟩ :=
          hdescend_ih I_C0 hIC0_lt hIC0_le_1 I₂' hI2'_torus (hI2'_dim.trans hdim₂) hIC0_le_2'
        refine ⟨v * z, hIu_mul v z hv_unip hz_unip, ?_⟩
        have ⟨_, hI2vz_dom, _, _, hI2vz_kills⟩ := hconj_torus (v * z) I₂ hT₂
        refine heq_of_same_pts (Ideal.comap (conjAlgEquiv (v * z)).toRingHom I₂) I₁ fun g => ?_
        rw [hI2vz_kills]
        have h1 : KillsIdeal k A I₂' (v⁻¹ * g * v) ↔ KillsIdeal k A I₁ g := by
          rw [← hv_conj]
          constructor
          · intro hg a ha
            have h2 := AlgHom.congr_fun (comp_conjAlgEquiv_symm g v) (conjAlgEquiv v a)
            change g.ofConv ((conjAlgEquiv v).symm (conjAlgEquiv v a)) = (v⁻¹ * g * v).ofConv (conjAlgEquiv v a) at h2
            rw [AlgEquiv.symm_apply_apply] at h2; rw [h2]; exact hg _ ha
          · intro hg a ha
            have h2 := AlgHom.congr_fun (comp_conjAlgEquiv_symm g v) a
            change g.ofConv ((conjAlgEquiv v).symm a) = (v⁻¹ * g * v).ofConv a at h2
            rw [← h2]; exact hg _ (by change conjAlgEquiv v ((conjAlgEquiv v).symm a) ∈ I₂'; rwa [AlgEquiv.apply_symm_apply])
        rw [← h1, hI2'_kills]
        have heq_g : (v * z)⁻¹ * g * (v * z) = z⁻¹ * (v⁻¹ * g * v) * z := by group
        rw [heq_g]

/-- Corollary: any two inclusion-maximal tori of a connected solvable algebraic group `B = Spec A`
are conjugate by a unipotent element `u ∈ B_u(k)`. -/
theorem maximalTori_conjugate_in_solvable_of_maximal {A : Type u}
    [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hsolv : Group.IsSolvable (WithConv (A →ₐ[k] k)))
    (I₁ : Ideal A) [I₁.IsHopfIdeal k] [IsDomain (A ⧸ I₁)]
    (hT₁ : IsMaxTorusIdeal k A I₁)
    (I₂ : Ideal A) [I₂.IsHopfIdeal k] [IsDomain (A ⧸ I₂)]
    (hT₂ : IsMaxTorusIdeal k A I₂) :
    ∃ u : WithConv (A →ₐ[k] k), IsUnipotentPoint u ∧
      Ideal.comap (conjAlgEquiv u).toRingHom I₂ = I₁ := by
  obtain ⟨J₁, _, _, hJ₁_split, hJ₁_le, hJ₁_dim⟩ := exists_maximalTorus_le_of_solvable_torus hsolv I₁ hT₁.isTorus
  obtain ⟨J₂, _, _, hJ₂_split, hJ₂_le, hJ₂_dim⟩ := exists_maximalTorus_le_of_solvable_torus hsolv I₂ hT₂.isTorus
  have h1 : J₁ = I₁ := hT₁.forall_eq J₁ ((isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hJ₁_split) hJ₁_le
  have h2 : J₂ = I₂ := hT₂.forall_eq J₂ ((isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hJ₂_split) hJ₂_le
  exact maximalTori_conjugate_in_solvable hsolv I₁ hT₁.isTorus (h1 ▸ hJ₁_dim) I₂ hT₂.isTorus (h2 ▸ hJ₂_dim)

end SolvableToriConjugacy

end GroupScheme
end AlgebraicGeometry
