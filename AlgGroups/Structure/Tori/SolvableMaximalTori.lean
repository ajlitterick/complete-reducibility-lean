/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Tori.SolvablePullbacks

/-!
# Maximal tori of connected solvable groups

Every diagonalisable subgroup of a connected solvable group lies in a maximal torus (`exists_maximalTorus_contains_diag_of_solvable`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Existence of Maximal Tori Containing Any Diagonalisable Subgroup -/

section SolvableMaximalToriExistence

open scoped commutatorElement

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **Existence of maximal tori in connected solvable groups (containing any reduced
diagonalisable closed subgroup)**:
let `B = Spec A` be a connected solvable linear algebraic group over `k = k̄`, and let
`D = Spec (A ⧸ I_D)` be any reduced diagonalisable closed subgroup (`(A ⧸ I_D) ≃ₐc[k] DiagHopf k M`).
Then there exists a split torus `T = Spec (A ⧸ I_T)` (`I_T.IsHopfIdeal k`, `IsDomain (A ⧸ I_T)`,
`IsSplitTorus k (Spec (A ⧸ I_T))`) containing `D` (`I_T ≤ I_D`) of dimension
`algDim (A ⧸ I_T) = algDim A - algDim (A ⧸ unipotentPartIdeal k A)`. -/
theorem exists_maximalTorus_contains_diag_of_solvable {A M : Type u}
    [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A] [AddCommGroup M]
    (hsolv : Group.IsSolvable (WithConv (A →ₐ[k] k)))
    (I_D : Ideal A) [I_D.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I_D)]
    (eD : (A ⧸ I_D) ≃ₐc[k] DiagHopf k M) :
    ∃ (I_T : Ideal A) (_ : I_T.IsHopfIdeal k) (_ : IsDomain (A ⧸ I_T)),
      IsSplitTorus k (Spec[k] (A ⧸ I_T)) ∧
      I_T ≤ I_D ∧
      algDim (A ⧸ I_T) = algDim A - algDim (A ⧸ unipotentPartIdeal k A) := by
  classical
  -- Strong induction on `N = algDim A`.
  suffices hind : ∀ (N : ℕ) (A : Type u) [CommRing A] [IsDomain A] [HopfAlgebra k A]
      [Algebra.FiniteType k A], algDim A = N →
      Group.IsSolvable (WithConv (A →ₐ[k] k)) →
      ∀ (M : Type u) [AddCommGroup M] (I_D : Ideal A) [I_D.IsHopfIdeal k]
        [_root_.IsReduced (A ⧸ I_D)],
        ((A ⧸ I_D) ≃ₐc[k] DiagHopf k M) →
        ∃ (I_T : Ideal A) (_ : I_T.IsHopfIdeal k) (_ : IsDomain (A ⧸ I_T)),
          IsSplitTorus k (Spec[k] (A ⧸ I_T)) ∧
          I_T ≤ I_D ∧
          algDim (A ⧸ I_T) = algDim A - algDim (A ⧸ unipotentPartIdeal k A) by
    exact hind (algDim A) A rfl hsolv M I_D eD
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro A _ _ _ _ hdim hsolv M _ I_D _ _ eD
    have ih' : ∀ (B : Type u) [CommRing B] [IsDomain B] [HopfAlgebra k B] [Algebra.FiniteType k B],
        algDim B < algDim A → Group.IsSolvable (WithConv (B →ₐ[k] k)) →
        ∀ (M' : Type u) [AddCommGroup M'] (I_D' : Ideal B) [I_D'.IsHopfIdeal k]
          [_root_.IsReduced (B ⧸ I_D')],
          ((B ⧸ I_D') ≃ₐc[k] DiagHopf k M') →
          ∃ (I_T : Ideal B) (_ : I_T.IsHopfIdeal k) (_ : IsDomain (B ⧸ I_T)),
            IsSplitTorus k (Spec[k] (B ⧸ I_T)) ∧
            I_T ≤ I_D' ∧
            algDim (B ⧸ I_T) = algDim B - algDim (B ⧸ unipotentPartIdeal k B) :=
      fun B _ _ _ _ hlt => ih (algDim B) (hdim ▸ hlt) B rfl
    have hD_ss : ∀ d : WithConv (A →ₐ[k] k), KillsIdeal k A I_D d → IsSemisimplePoint d := by
      intro d hd
      let φD : A →ₐc[k] DiagHopf k M := eD.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_D)
      let x : WithConv (DiagHopf k M →ₐ[k] k) := WithConv.toConv
        ((Ideal.Quotient.liftₐ I_D d.ofConv hd).comp eD.symm.toAlgEquiv.toAlgHom)
      have hx_ss : IsSemisimplePoint x := isSemisimplePoint_diagHopf x
      have hd_eq : d = kPointsPullHom (k := k) φD x := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
        change d.ofConv a = (Ideal.Quotient.liftₐ I_D d.ofConv hd) (eD.symm (eD (Ideal.Quotient.mk I_D a)))
        rw [eD.symm_apply_apply]; rfl
      rw [hd_eq]
      exact isSemisimplePoint_kPointsPullHom φD hx_ss
    have hD_comm : ∀ d₁ d₂ : WithConv (A →ₐ[k] k), KillsIdeal k A I_D d₁ → KillsIdeal k A I_D d₂ →
        d₁ * d₂ = d₂ * d₁ := by
      intro d₁ d₂ hd₁ hd₂
      let φD : A →ₐc[k] DiagHopf k M := eD.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_D)
      let x₁ : WithConv (DiagHopf k M →ₐ[k] k) := WithConv.toConv
        ((Ideal.Quotient.liftₐ I_D d₁.ofConv hd₁).comp eD.symm.toAlgEquiv.toAlgHom)
      let x₂ : WithConv (DiagHopf k M →ₐ[k] k) := WithConv.toConv
        ((Ideal.Quotient.liftₐ I_D d₂.ofConv hd₂).comp eD.symm.toAlgEquiv.toAlgHom)
      have hx_comm : x₁ * x₂ = x₂ * x₁ := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro f
        induction f using AddMonoidAlgebra.induction_on with
        | of v =>
          change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x₁.ofConv x₂.ofConv)
            (Coalgebra.comul (R := k) (AddMonoidAlgebra.single v (1 : k)))) =
            (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x₂.ofConv x₁.ofConv)
              (Coalgebra.comul (R := k) (AddMonoidAlgebra.single v (1 : k))))
          rw [AddMonoidAlgebra.comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
            TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply]
          simp [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul, mul_comm]
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | smul c a ha => rw [map_smul, map_smul, ha]
      have h1 : d₁ = kPointsPullHom (k := k) φD x₁ := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
        change d₁.ofConv a = (Ideal.Quotient.liftₐ I_D d₁.ofConv hd₁) (eD.symm (eD (Ideal.Quotient.mk I_D a)))
        rw [eD.symm_apply_apply]; rfl
      have h2 : d₂ = kPointsPullHom (k := k) φD x₂ := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
        change d₂.ofConv a = (Ideal.Quotient.liftₐ I_D d₂.ofConv hd₂) (eD.symm (eD (Ideal.Quotient.mk I_D a)))
        rw [eD.symm_apply_apply]; rfl
      rw [h1, h2, ← map_mul, ← map_mul, hx_comm]
    -- Split by commutativity of `B(k)`:
    by_cases hcomm : ∀ g h : WithConv (A →ₐ[k] k), g * h = h * g
    · -- **Case 0: `B(k)` is commutative!**
      obtain ⟨πs, πu, hπs, hπu, _, _, _, _, ⟨eProd⟩⟩ :=
        comm_semisimple_unipotent_decomp (k := k) (A := A) hcomm
      let Is := RingHom.ker πs.toAlgHom.toRingHom
      let Iu_c := RingHom.ker πu.toAlgHom.toRingHom
      have _ : Is.IsHopfIdeal k := isHopfIdeal_ker_bialgHom πs
      have _ : Iu_c.IsHopfIdeal k := isHopfIdeal_ker_bialgHom πu
      have _ : Algebra.FiniteType k (A ⧸ Is) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Is) Ideal.Quotient.mk_surjective
      have _ : Algebra.FiniteType k (A ⧸ Iu_c) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Iu_c) Ideal.Quotient.mk_surjective
      have hdom_prod : IsDomain (TensorProduct k (A ⧸ Is) (A ⧸ Iu_c)) :=
        Function.Injective.isDomain eProd.symm.toAlgEquiv.toRingEquiv.toRingHom eProd.symm.injective
      have hdom_s : IsDomain (A ⧸ Is) := by
        let ι₁ : (A ⧸ Is) →+* (TensorProduct k (A ⧸ Is) (A ⧸ Iu_c)) :=
          (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A ⧸ Is) (B := A ⧸ Iu_c)).toRingHom
        have hinj : Function.Injective ι₁ := fun x y hxy => by
          let ev : (TensorProduct k (A ⧸ Is) (A ⧸ Iu_c)) →ₐ[k] (A ⧸ Is) :=
            Algebra.TensorProduct.lift (AlgHom.id k (A ⧸ Is))
              ((Algebra.ofId k (A ⧸ Is)).comp (Bialgebra.counitAlgHom k (A ⧸ Iu_c)))
              (fun _ _ => Commute.all _ _)
          simpa [ι₁, ev, Bialgebra.counit_one] using congrArg ev hxy
        exact Function.Injective.isDomain ι₁ hinj
      have hdom_u : IsDomain (A ⧸ Iu_c) := by
        let ι₂ : (A ⧸ Iu_c) →+* (TensorProduct k (A ⧸ Is) (A ⧸ Iu_c)) :=
          (Algebra.TensorProduct.includeRight (R := k) (A := A ⧸ Is) (B := A ⧸ Iu_c)).toRingHom
        have hinj : Function.Injective ι₂ := fun x y hxy => by
          let ev : (TensorProduct k (A ⧸ Is) (A ⧸ Iu_c)) →ₐ[k] (A ⧸ Iu_c) :=
            Algebra.TensorProduct.lift
              ((Algebra.ofId k (A ⧸ Iu_c)).comp (Bialgebra.counitAlgHom k (A ⧸ Is)))
              (AlgHom.id k (A ⧸ Iu_c)) (fun _ _ => Commute.all _ _)
          simpa [ι₂, ev, Bialgebra.counit_one] using congrArg ev hxy
        exact Function.Injective.isDomain ι₂ hinj
      have hdim_sum : algDim A = algDim (A ⧸ Is) + algDim (A ⧸ Iu_c) := by
        rw [algDim_eq_of_ringEquiv eProd.toAlgEquiv.toRingEquiv, algDim_tensorProduct]
      -- Show `Iu_c = unipotentPartIdeal k A`.
      have hIuc_eq : Iu_c = unipotentPartIdeal k A := by
        apply le_antisymm
        · intro a ha g hg
          have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (hπu g)) a
          change g.ofConv (πu a) = (jordanUnipotent g).ofConv a at h1
          rw [show πu a = 0 from ha, map_zero, ← hg] at h1
          exact h1.symm
        · intro a ha
          have hnil : IsNilpotent (Ideal.Quotient.mk Iu_c a) := by
            refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
            let g : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k Iu_c))
            have hgu : IsUnipotentPoint g := by
              -- `πu` is idempotent mod `Iu_c`: `g ∘ πu = g` since `πu(πu x - x) = 0`.
              have hπu_idem : ∀ x : A, πu x - x ∈ Iu_c := by
                intro x; change πu (πu x - x) = 0; rw [map_sub, sub_eq_zero]
                have hnil' : IsNilpotent (πu (πu x) - πu x) :=
                  isNilpotent_of_forall_algHom_eq_zero (k := k) fun z => by
                    rw [map_sub, sub_eq_zero]
                    have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (hπu (WithConv.toConv z))) (πu x)
                    have h2 := AlgHom.congr_fun (congrArg WithConv.ofConv
                      (hπu (WithConv.toConv (z.comp πu.toAlgHom)))) x
                    change z (πu (πu x)) = (jordanUnipotent (WithConv.toConv z)).ofConv (πu x) at h1
                    change (WithConv.toConv (z.comp πu.toAlgHom)).ofConv (πu x) =
                      (jordanUnipotent (WithConv.toConv (z.comp πu.toAlgHom))).ofConv x at h2
                    rw [hπu (WithConv.toConv z), ← isUnipotentPoint_jordanUnipotent] at h2
                    have h3 := AlgHom.congr_fun (congrArg WithConv.ofConv (hπu (WithConv.toConv z))) x
                    change z (πu x) = (jordanUnipotent (WithConv.toConv z)).ofConv x at h3
                    rw [← h3] at h2
                    exact h1.trans h2
                exact sub_eq_zero.mp hnil'.eq_zero
              have hgeq : WithConv.toConv (g.ofConv.comp πu.toAlgHom) = g := by
                apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
                have h0 : f (Ideal.Quotient.mk Iu_c (πu x - x)) = 0 := by
                  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hπu_idem x), map_zero]
                rw [map_sub, map_sub, sub_eq_zero] at h0; exact h0
              exact hgeq.symm.trans (hπu g)
            exact ha g hgu
          exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
      -- Show `A ⧸ Is` is a split torus.
      have hIs_torus : IsSplitTorus k (Spec[k] (A ⧸ Is)) := by
        refine isSplitTorus_of_comm_connected_semisimple (fun x₁ x₂ => ?_) (fun x => ?_)
        · let emb := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom Is)
          have hinj : Function.Injective emb := fun u v h => by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            exact AlgHom.congr_fun (congrArg WithConv.ofConv h) a
          apply hinj; rw [map_mul, map_mul, hcomm]
        · let mkIs : A →ₐc[k] (A ⧸ Is) := Bialgebra.Quotient.mkBialgHom Is
          let g := kPointsPullHom (k := k) mkIs x
          have hgs : IsSemisimplePoint g := by
            have hπs_idem : ∀ a : A, πs a - a ∈ Is := by
              intro a; change πs (πs a - a) = 0; rw [map_sub, sub_eq_zero]
              have hnil' : IsNilpotent (πs (πs a) - πs a) :=
                isNilpotent_of_forall_algHom_eq_zero (k := k) fun z => by
                  rw [map_sub, sub_eq_zero]
                  have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (hπs (WithConv.toConv z))) (πs a)
                  have h2 := AlgHom.congr_fun (congrArg WithConv.ofConv
                    (hπs (WithConv.toConv (z.comp πs.toAlgHom)))) a
                  change z (πs (πs a)) = (jordanSemisimple (WithConv.toConv z)).ofConv (πs a) at h1
                  change (WithConv.toConv (z.comp πs.toAlgHom)).ofConv (πs a) =
                    (jordanSemisimple (WithConv.toConv (z.comp πs.toAlgHom))).ofConv a at h2
                  rw [hπs (WithConv.toConv z), ← isSemisimplePoint_jordanSemisimple] at h2
                  have h3 := AlgHom.congr_fun (congrArg WithConv.ofConv (hπs (WithConv.toConv z))) a
                  change z (πs a) = (jordanSemisimple (WithConv.toConv z)).ofConv a at h3
                  rw [← h3] at h2
                  exact h1.trans h2
              exact sub_eq_zero.mp hnil'.eq_zero
            have hgeq : WithConv.toConv (g.ofConv.comp πs.toAlgHom) = g := by
              apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
              have h0 : x.ofConv (Ideal.Quotient.mk Is (πs a - a)) = 0 := by
                rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hπs_idem a), map_zero]
              rw [map_sub, map_sub, sub_eq_zero] at h0; exact h0
            exact hgeq.symm.trans (hπs g)
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (jordan_map_bialgHom mkIs x).1) a
          change (jordanSemisimple g).ofConv a = (jordanSemisimple x).ofConv (Ideal.Quotient.mk Is a) at h1
          rw [← hgs] at h1; exact h1
      -- Show `Is ≤ I_D` (every `k`-point of `A ⧸ I_D` is semisimple, hence kills `Is`).
      have hIs_le_ID : Is ≤ I_D := by
        intro a ha
        have _ : Algebra.FiniteType k (A ⧸ I_D) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_D) Ideal.Quotient.mk_surjective
        have hnil : IsNilpotent (Ideal.Quotient.mk I_D a) := by
          refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
          let d : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k I_D))
          have hdD : KillsIdeal k A I_D d := fun x hx => by
            change f (Ideal.Quotient.mk I_D x) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
          have hd_ss : IsSemisimplePoint d := hD_ss d hdD
          have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (hπs d)) a
          change d.ofConv (πs a) = (jordanSemisimple d).ofConv a at h1
          rw [show πs a = 0 from ha, map_zero, ← hd_ss] at h1
          exact h1.symm
        exact Ideal.Quotient.eq_zero_iff_mem.mp (IsReduced.eq_zero _ hnil)
      refine ⟨Is, inferInstance, hdom_s, hIs_torus, hIs_le_ID, ?_⟩
      rw [← hIuc_eq]; omega
    · -- `B(k)` is not commutative. Split by commutativity of `B_u(k)`:
      by_cases hBu_comm : ∀ u₁ u₂ : WithConv (A →ₐ[k] k),
          IsUnipotentPoint u₁ → IsUnipotentPoint u₂ → u₁ * u₂ = u₂ * u₁
      · -- **Case 2: `B(k)` is non-commutative, `B_u(k)` IS commutative!**
        have ⟨hIu_dom, Q, _, hQ_dom, _, _, incl, _, _, _, hπ_surj, hπ_ker, hdim_Q⟩ :=
          isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable (k := k) (A := A) hsolv
        have ⟨hIu_hopf, hIu_red, hIu_kills, _, _, _, hIu_comm⟩ :=
          unipotentPartIdeal_properties_of_solvable (k := k) (A := A) hsolv
        let Iu := unipotentPartIdeal k A
        -- Find a reduced diagonalisable `D'` not central in `B(k)`.
        have hex_D' : ∃ (M' : Type u) (_ : AddCommGroup M') (I_D' : Ideal A) (_ : I_D'.IsHopfIdeal k)
            (_ : _root_.IsReduced (A ⧸ I_D')),
            Nonempty ((A ⧸ I_D') ≃ₐc[k] DiagHopf k M') ∧
            (∃ d' g : WithConv (A →ₐ[k] k), KillsIdeal k A I_D' d' ∧ d' * g ≠ g * d') ∧
            (∀ d : WithConv (A →ₐ[k] k), KillsIdeal k A I_D d →
              ∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A (centraliserIdeal k A I_D') x → d * x = x * d) := by
          by_cases hD_cent : ∀ d g : WithConv (A →ₐ[k] k), KillsIdeal k A I_D d → d * g = g * d
          · -- `D` is central in `B(k)`: pick a non-central semisimple `s' ∈ B(k)`.
            have hex_s' : ∃ s' g : WithConv (A →ₐ[k] k), IsSemisimplePoint s' ∧ s' * g ≠ g * s' := by
              by_contra hall
              push Not at hall
              apply hcomm
              intro g₁ g₂
              have h1 := jordan_mul g₁; have h2 := jordan_mul g₂
              have hs₁ : ∀ x, jordanSemisimple g₁ * x = x * jordanSemisimple g₁ :=
                fun x => hall (jordanSemisimple g₁) x (isSemisimplePoint_jordanSemisimple g₁)
              have hs₂ : ∀ x, jordanSemisimple g₂ * x = x * jordanSemisimple g₂ :=
                fun x => hall (jordanSemisimple g₂) x (isSemisimplePoint_jordanSemisimple g₂)
              have hu_comm : jordanUnipotent g₁ * jordanUnipotent g₂ = jordanUnipotent g₂ * jordanUnipotent g₁ :=
                hBu_comm _ _ (isUnipotentPoint_jordanUnipotent g₁) (isUnipotentPoint_jordanUnipotent g₂)
              rw [h1, h2]
              calc jordanSemisimple g₁ * jordanUnipotent g₁ * (jordanSemisimple g₂ * jordanUnipotent g₂)
                  = jordanSemisimple g₁ * (jordanUnipotent g₁ * jordanSemisimple g₂) * jordanUnipotent g₂ := by group
                _ = jordanSemisimple g₁ * (jordanSemisimple g₂ * jordanUnipotent g₁) * jordanUnipotent g₂ := by
                    rw [← hs₂ (jordanUnipotent g₁)]
                _ = (jordanSemisimple g₁ * jordanSemisimple g₂) * (jordanUnipotent g₁ * jordanUnipotent g₂) := by group
                _ = (jordanSemisimple g₂ * jordanSemisimple g₁) * (jordanUnipotent g₂ * jordanUnipotent g₁) := by
                    rw [hs₁ (jordanSemisimple g₂), hu_comm]
                _ = jordanSemisimple g₂ * (jordanSemisimple g₁ * jordanUnipotent g₂) * jordanUnipotent g₁ := by group
                _ = jordanSemisimple g₂ * (jordanUnipotent g₂ * jordanSemisimple g₁) * jordanUnipotent g₁ := by
                    rw [hs₁ (jordanUnipotent g₂)]
                _ = jordanSemisimple g₂ * jordanUnipotent g₂ * (jordanSemisimple g₁ * jordanUnipotent g₁) := by group
            obtain ⟨s', g₀, hs'_ss, hne_s'⟩ := hex_s'
            have ⟨hID'_hopf, hID'_red, ⟨M', _, _, ⟨eD'⟩⟩, hs'_kills, _, _⟩ :=
              exists_diagHopf_of_comm_semisimple_set (k := k) (A := A) ({s'} : Set _)
                (by rintro _ rfl _ rfl; rfl) (by rintro _ rfl; exact hs'_ss)
            refine ⟨M', inferInstance, vanishingIdeal k A (Subgroup.closure {s'}), hID'_hopf, hID'_red,
              ⟨eD'⟩, ⟨s', g₀, hs'_kills s' rfl, hne_s'⟩, fun d hd x _ => hD_cent d x hd⟩
          · push Not at hD_cent
            obtain ⟨d₀, g₀, hd₀, hne_d₀⟩ := hD_cent
            refine ⟨M, inferInstance, I_D, inferInstance, inferInstance, ⟨eD⟩, ⟨d₀, g₀, hd₀, hne_d₀⟩, ?_⟩
            intro d hd x hx
            have h1 := (killsIdeal_centraliserIdeal_kPoints_iff (k := k) (A := A) I_D x).mp hx d hd
            calc d * x = (x * d * x⁻¹) * x := by rw [h1]
              _ = x * d := by group
        obtain ⟨M', _, I_D', _, _, ⟨eD'⟩, ⟨d₀, g₀, hd₀_kills, hd₀_nc⟩, hD_comm_C⟩ := hex_D'
        let I_C := centraliserIdeal k A I_D'
        let I_C0 := (identityComponentIdeal k (A ⧸ I_C)).comap (Ideal.Quotient.mk I_C)
        have hC_red : _root_.IsReduced (A ⧸ I_C) := isReduced_centraliser_of_diagEquiv I_D' eD'
        have ⟨hIC0_hopf, hIC0_dom, hIC_le_IC0, hdim_C0, _⟩ :=
          identityComponentPull_properties (k := k) I_C
        have _ : Algebra.FiniteType k (A ⧸ I_C0) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_C0) Ideal.Quotient.mk_surjective
        -- `I_C ≠ ⊥` (since `g₀` does not commute with `d₀`), so `algDim (A ⧸ I_C0) < algDim A`.
        have hIC_ne_bot : I_C ≠ ⊥ := by
          intro hbot
          have hg₀_kills : KillsIdeal k A I_C g₀ := fun a ha => by
            rw [hbot, Ideal.mem_bot] at ha; rw [ha, map_zero]
          have h1 := (killsIdeal_centraliserIdeal_kPoints_iff (k := k) (A := A) I_D' g₀).mp hg₀_kills d₀ hd₀_kills
          apply hd₀_nc
          calc d₀ * g₀ = (g₀ * d₀ * g₀⁻¹) * g₀ := by rw [h1]
            _ = g₀ * d₀ := by group
        have hIC_ne_top : I_C ≠ ⊤ := by
          intro htop
          have h1 : (1 : A) ∈ I_C := htop ▸ Submodule.mem_top
          have hc0 := Submodule.IsCoideal.counit_eq_zero (I := I_C.restrictScalars k) h1
          rw [Bialgebra.counit_one] at hc0; exact one_ne_zero hc0
        have hC0_lt : algDim (A ⧸ I_C0) < algDim A := by
          rw [hdim_C0]; exact algDim_quotient_lt_of_ne_bot (k := k) hIC_ne_bot hIC_ne_top
        -- By Section 2 (`surj_quotient_of_diagCentraliser_identityComponent`), `C_B(D')°(k) ↠ Q(k)`.
        have hsurj_C0 := surj_quotient_of_diagCentraliser_identityComponent
          Iu (fun g₁ g₂ => (hIu_kills _).mpr (hIu_comm g₁ g₂)) incl
          (fun g => by rw [hπ_ker g, hIu_kills g]) hdim_Q I_D' eD'
        -- Show `algDim (A ⧸ I_C0) - algDim ((A ⧸ I_C0) ⧸ unipotentPartIdeal k (A ⧸ I_C0)) = algDim Q`.
        let mkC0 : A →ₐc[k] (A ⧸ I_C0) := Bialgebra.Quotient.mkBialgHom I_C0
        let ψ : Q →ₐc[k] (A ⧸ I_C0) := mkC0.comp incl
        have hC0_solv : Group.IsSolvable (WithConv ((A ⧸ I_C0) →ₐ[k] k)) := by
          have hinj : Function.Injective (kPointsPullHom (k := k) mkC0) := fun x y h => by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            exact AlgHom.congr_fun (congrArg WithConv.ofConv h) a
          exact Group.isSolvable_of_isSolvable_injective hinj
        have hC0_rank : algDim (A ⧸ I_C0) - algDim ((A ⧸ I_C0) ⧸ unipotentPartIdeal k (A ⧸ I_C0)) =
            algDim Q := by
          have hψ_surj : Function.Surjective (kPointsPullHom (k := k) ψ) := by
            intro y
            obtain ⟨g, hgC0, hgy⟩ := hsurj_C0 y
            refine ⟨WithConv.toConv (Ideal.Quotient.liftₐ I_C0 g.ofConv hgC0), ?_⟩
            rw [← hgy]; apply WithConv.ofConv_injective; apply AlgHom.ext; intro q; rfl
          have hψ_inj : Function.Injective ψ := by
            rw [injective_iff_map_eq_zero]; intro q hq
            have hnil : IsNilpotent q := isNilpotent_of_forall_algHom_eq_zero (k := k) fun y_alg => by
              obtain ⟨x, hx⟩ := hψ_surj (WithConv.toConv y_alg)
              have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hx) q
              change x.ofConv (ψ q) = y_alg q at h1
              rw [hq, map_zero] at h1; exact h1.symm
            exact hnil.eq_zero
          let Kψ := Ideal.map ψ.toAlgHom.toRingHom (RingHom.ker (Bialgebra.counitAlgHom k Q).toRingHom)
          have hsum := algDim_eq_algDim_ker_add_algDim_image (k := k) ψ
          change algDim ((A ⧸ I_C0) ⧸ Kψ) + algDim (Q ⧸ RingHom.ker ψ.toAlgHom.toRingHom) =
            algDim (A ⧸ I_C0) at hsum
          have hker_bot : RingHom.ker ψ.toAlgHom.toRingHom = ⊥ :=
            (RingHom.injective_iff_ker_eq_bot _).mp hψ_inj
          have hdim_im : algDim (Q ⧸ RingHom.ker ψ.toAlgHom.toRingHom) = algDim Q := by
            rw [hker_bot]; exact algDim_eq_of_ringEquiv (RingEquiv.quotientBot Q)
          -- Show `Kψ.radical = unipotentPartIdeal k (A ⧸ I_C0)`.
          have hKψ_rad : Kψ.radical = unipotentPartIdeal k (A ⧸ I_C0) := by
            have _ : Algebra.FiniteType k ((A ⧸ I_C0) ⧸ Kψ) :=
              Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Kψ) Ideal.Quotient.mk_surjective
            have hUnip_iff : ∀ x : WithConv ((A ⧸ I_C0) →ₐ[k] k),
                IsUnipotentPoint x ↔ kPointsPullHom (k := k) ψ x = 1 := by
              intro x
              have hpush : IsUnipotentPoint x ↔ IsUnipotentPoint (kPointsPullHom (k := k) mkC0 x) := by
                constructor
                · intro hx; exact isUnipotentPoint_kPointsPullHom mkC0 hx
                · intro hgx
                  apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
                  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
                  have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (jordan_map_bialgHom mkC0 x).2) a
                  change (jordanUnipotent (kPointsPullHom (k := k) mkC0 x)).ofConv a =
                    (jordanUnipotent x).ofConv (Ideal.Quotient.mk I_C0 a) at h1
                  rw [← hgx] at h1; exact h1
              rw [hpush, ← hπ_ker (kPointsPullHom (k := k) mkC0 x)]
              rfl
            apply le_antisymm
            · have hle : Kψ ≤ unipotentPartIdeal k (A ⧸ I_C0) := by
                rw [Ideal.map_le_iff_le_comap]; intro q hq x hx
                have hx1 : kPointsPullHom (k := k) ψ x = 1 := (hUnip_iff x).mp hx
                have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hx1) q
                change x.ofConv (ψ q) = Coalgebra.counit (R := k) q at h1
                change x.ofConv (ψ q) = 0
                rw [h1]; exact hq
              have hrad := Ideal.radical_mono hle
              have hprime : (unipotentPartIdeal k (A ⧸ I_C0)).IsPrime :=
                (Ideal.Quotient.isDomain_iff_prime _).mp (isDomain_unipotentPartIdeal_of_solvable hC0_solv)
              rwa [hprime.radical] at hrad
            · intro z hz
              have hnil : IsNilpotent (Ideal.Quotient.mk Kψ z) := by
                refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
                let x : WithConv ((A ⧸ I_C0) →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k Kψ))
                have hx1 : kPointsPullHom (k := k) ψ x = 1 := by
                  apply WithConv.ofConv_injective; apply AlgHom.ext; intro q
                  let q₀ : Q := q - algebraMap k Q (Coalgebra.counit (R := k) q)
                  have hq₀ : q₀ ∈ RingHom.ker (Bialgebra.counitAlgHom k Q).toRingHom := by
                    change Coalgebra.counit (R := k) q₀ = 0
                    dsimp only [q₀]; rw [map_sub, Bialgebra.counit_algebraMap, sub_self]
                  have hmemK : ψ q₀ ∈ Kψ := Ideal.mem_map_of_mem ψ.toAlgHom.toRingHom hq₀
                  have h0 : x.ofConv (ψ q₀) = 0 := by
                    change f (Ideal.Quotient.mk Kψ (ψ q₀)) = 0
                    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmemK, map_zero]
                  have hψq₀ : ψ q₀ = ψ q - algebraMap k (A ⧸ I_C0) (Coalgebra.counit (R := k) q) := by
                    dsimp only [q₀]; rw [map_sub]; congr 1; exact AlgHom.commutes ψ.toAlgHom _
                  rw [hψq₀, map_sub, AlgHom.commutes] at h0
                  exact sub_eq_zero.mp h0
                exact hz x ((hUnip_iff x).mpr hx1)
              obtain ⟨n, hn⟩ := hnil
              rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
              exact ⟨n, hn⟩
          rw [← algDim_quotient_radical Kψ, hKψ_rad, hdim_im] at hsum
          omega
        -- Apply IH to `(A ⧸ I_C0, trivial diagonalizable {1})`.
        let I1 : Ideal (A ⧸ I_C0) := vanishingIdeal k (A ⧸ I_C0) (⊥ : Subgroup _)
        have _ : I1.IsHopfIdeal k := isHopfIdeal_vanishingIdeal k (A ⧸ I_C0) (⊥ : Subgroup _)
        have hI1_iff : ∀ x : A ⧸ I_C0, x ∈ I1 ↔ Coalgebra.counit (R := k) x = 0 := fun x =>
          ⟨fun hx => hx 1 (Subgroup.mem_bot.mpr rfl), fun hx g hg => by
            rw [Subgroup.mem_bot.mp hg]; exact hx⟩
        let e1 : ((A ⧸ I_C0) ⧸ I1) ≃ₐc[k] DiagHopf k (DiagM.{u} 0) := by
          let toK : ((A ⧸ I_C0) ⧸ I1) →ₐ[k] k :=
            Ideal.Quotient.liftₐ I1 (Bialgebra.counitAlgHom k (A ⧸ I_C0)) (fun x hx => (hI1_iff x).mp hx)
          let toD0 : ((A ⧸ I_C0) ⧸ I1) →ₐ[k] DiagHopf k (DiagM.{u} 0) :=
            (Algebra.ofId k (DiagHopf k (DiagM.{u} 0))).comp toK
          let fromD0 : DiagHopf k (DiagM.{u} 0) →ₐ[k] ((A ⧸ I_C0) ⧸ I1) :=
            (Algebra.ofId k ((A ⧸ I_C0) ⧸ I1)).comp (Bialgebra.counitAlgHom k (DiagHopf k (DiagM.{u} 0)))
          have h0_eq : ∀ v : DiagM.{u} 0, v = 0 := fun v => by apply ULift.ext; ext i; exact Fin.elim0 i
          refine
            { __ := toD0
              map_smul' := map_smul toD0
              invFun := fromD0
              left_inv := fun z => by
                obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
                change algebraMap k ((A ⧸ I_C0) ⧸ I1)
                  (Coalgebra.counit (R := k) (algebraMap k (DiagHopf k (DiagM.{u} 0)) (Coalgebra.counit (R := k) x))) =
                  Ideal.Quotient.mk I1 x
                rw [Bialgebra.counit_algebraMap]
                apply Ideal.Quotient.eq.mpr
                rw [hI1_iff, map_sub, Bialgebra.counit_algebraMap, sub_self]
              right_inv := fun f => by
                induction f using AddMonoidAlgebra.induction_linear with
                | zero => change toD0 (fromD0 0) = 0; simp
                | add a b ha hb =>
                  change toD0 (fromD0 (a + b)) = a + b
                  rw [map_add, map_add]; exact congrArg₂ (· + ·) ha hb
                | single v r =>
                  rw [h0_eq v]
                  change toD0 (fromD0 (AddMonoidAlgebra.single (0 : DiagM.{u} 0) r)) = _
                  have hsingle : AddMonoidAlgebra.single (0 : DiagM.{u} 0) r =
                      algebraMap k (DiagHopf k (DiagM.{u} 0)) r := by
                    rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
                      AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
                  rw [hsingle, AlgHom.commutes, AlgHom.commutes]
              counit_comp := by
                apply LinearMap.ext; intro z
                obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
                change Coalgebra.counit (R := k) (algebraMap k (DiagHopf k (DiagM.{u} 0)) (Coalgebra.counit (R := k) x)) =
                  Coalgebra.counit (R := k) (Ideal.Quotient.mk I1 x)
                rw [Bialgebra.counit_algebraMap, Bialgebra.Quotient.counit_mk]
              map_comp_comul := by
                apply LinearMap.ext; intro z
                obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
                have hz : Ideal.Quotient.mk I1 x = algebraMap k ((A ⧸ I_C0) ⧸ I1) (Coalgebra.counit (R := k) x) := by
                  apply Ideal.Quotient.eq.mpr
                  rw [hI1_iff, map_sub, Bialgebra.counit_algebraMap, sub_self]
                rw [hz]
                simp only [LinearMap.comp_apply]
                change TensorProduct.map toD0.toLinearMap toD0.toLinearMap
                  (Coalgebra.comul (R := k) (algebraMap k ((A ⧸ I_C0) ⧸ I1) (Coalgebra.counit (R := k) x))) =
                  Coalgebra.comul (R := k) (toD0 (algebraMap k ((A ⧸ I_C0) ⧸ I1) (Coalgebra.counit (R := k) x)))
                rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul, map_smul,
                  Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
                  AlgHom.toLinearMap_apply, map_one toD0, Bialgebra.comul_one, Algebra.TensorProduct.one_def] }
        have hred1 : _root_.IsReduced ((A ⧸ I_C0) ⧸ I1) := by
          rw [isReduced_iff]; intro z ⟨r, hr⟩
          have h1 : (e1 z) ^ r = 0 := by rw [← map_pow, hr, map_zero]
          have h2 : e1 z = 0 := IsReduced.eq_zero _ ⟨r, h1⟩
          exact e1.injective (h2.trans (map_zero _).symm)
        obtain ⟨J_T, _, _, hJT_torus, _, hJT_dim⟩ :=
          ih' (A ⧸ I_C0) hC0_lt hC0_solv (DiagM.{u} 0) I1 e1
        -- Lift `J_T` back to `A` via `I_T := J_T.comap (Ideal.Quotient.mk I_C0)`.
        let I_T : Ideal A := J_T.comap (Ideal.Quotient.mk I_C0)
        let eT_alg : (A ⧸ I_T) ≃ₐ[k] ((A ⧸ I_C0) ⧸ J_T) :=
          AlgEquiv.ofBijective
            (Ideal.Quotient.liftₐ I_T ((Ideal.Quotient.mkₐ k J_T).comp (Ideal.Quotient.mkₐ k I_C0))
              (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
            intro x y h
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
            apply Ideal.Quotient.eq.mpr
            change Ideal.Quotient.mk I_C0 (a - b) ∈ J_T
            rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact h, by
            intro z
            obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
            exact ⟨Ideal.Quotient.mk I_T a, rfl⟩⟩
        have _ : I_T.IsHopfIdeal k := by
          refine
            { counit_eq_zero := fun a ha => ?_
              map_mkQ_comul_eq_zero := fun a ha => ?_
              antipode_mem := fun a ha => ?_ }
          · have h1 := Submodule.IsCoideal.counit_eq_zero (I := J_T.restrictScalars k) ha
            rwa [Bialgebra.Quotient.counit_mk] at h1
          · have h1 := Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := J_T.restrictScalars k) ha
            change TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_C0 a)) = 0 at h1
            rw [Bialgebra.Quotient.comul_mk] at h1
            change TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap
              (Coalgebra.comul (R := k) a) = 0
            apply (TensorProduct.congr eT_alg.toLinearEquiv eT_alg.toLinearEquiv).injective
            rw [map_zero]
            have hcomp2 : TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap =
                TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k I_C0).toLinearMap (Ideal.Quotient.mkₐ k I_C0).toLinearMap := by
              apply TensorProduct.ext'; intro x y; rfl
            change (TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap)
              (Coalgebra.comul (R := k) a) = 0
            rw [hcomp2, LinearMap.comp_apply]; exact h1
          · change Ideal.Quotient.mk I_C0 (HopfAlgebra.antipode k a) ∈ J_T
            rw [← HopfAlgebra.Quotient.antipode_mk]
            exact Ideal.IsHopfIdeal.antipode_mem (R := k) ha
        have hIT_dom : IsDomain (A ⧸ I_T) :=
          Function.Injective.isDomain eT_alg.toRingEquiv.toRingHom eT_alg.injective
        let eT_bialg : (A ⧸ I_T) ≃ₐc[k] ((A ⧸ I_C0) ⧸ J_T) :=
          { __ := eT_alg
            map_smul' := map_smul eT_alg
            counit_comp := by
              apply LinearMap.ext; intro z
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
              change Coalgebra.counit (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_C0 a)) =
                Coalgebra.counit (R := k) (Ideal.Quotient.mk I_T a)
              rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
            map_comp_comul := by
              apply LinearMap.ext; intro z
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
              simp only [LinearMap.comp_apply]
              change TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap
                (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_T a)) =
                Coalgebra.comul (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_C0 a))
              rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
              have hcomp2 : TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap ∘ₗ
                  TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap =
                  TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap ∘ₗ
                  TensorProduct.map (Ideal.Quotient.mkₐ k I_C0).toLinearMap (Ideal.Quotient.mkₐ k I_C0).toLinearMap := by
                apply TensorProduct.ext'; intro x y; rfl
              exact LinearMap.congr_fun hcomp2 (Coalgebra.comul (R := k) a) }
        have hIT_torus : IsSplitTorus k (Spec[k] (A ⧸ I_T)) := by
          obtain ⟨r, ⟨eJ⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus
            ((isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hJT_torus)
          exact isSplitTorus_of_bialgEquiv_diagM (eT_bialg.trans eJ)
        have hIT_dim : algDim (A ⧸ I_T) = algDim Q := by
          rw [algDim_eq_of_ringEquiv eT_alg.toRingEquiv, hJT_dim, hC0_rank]
        -- Since `T ≤ C_B(D')° ≤ C_B(D')`, every `d ∈ D(k)` commutes with `T(k)` and is semisimple,
        -- hence `d ∈ T(k)` by `torus_rank_bound_and_bijection_of_solvable`, giving `I_T ≤ I_D`.
        have hIT_le_ID : I_T ≤ I_D := by
          have ⟨_, hbij_T⟩ := torus_rank_bound_and_bijection_of_solvable incl hπ_ker I_T
            ((isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hIT_torus)
          have hmem_T := (hbij_T hIT_dim).2
          intro a ha
          have _ : Algebra.FiniteType k (A ⧸ I_D) :=
            Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_D) Ideal.Quotient.mk_surjective
          have hnil : IsNilpotent (Ideal.Quotient.mk I_D a) := by
            refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
            let d : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k I_D))
            have hdD : KillsIdeal k A I_D d := fun x hx => by
              change f (Ideal.Quotient.mk I_D x) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
            have hd_T : KillsIdeal k A I_T d := hmem_T d (hD_ss d hdD) fun t htT => by
              have htC : KillsIdeal k A I_C t := fun x hx => htT x (by
                change Ideal.Quotient.mk I_C0 x ∈ J_T
                rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hIC_le_IC0 hx)]; exact J_T.zero_mem)
              exact hD_comm_C d hdD t htC
            exact hd_T a ha
          exact Ideal.Quotient.eq_zero_iff_mem.mp (IsReduced.eq_zero _ hnil)
        refine ⟨I_T, inferInstance, hIT_dom, hIT_torus, hIT_le_ID, ?_⟩
        rw [hIT_dim]; omega
      · -- **Case 1: `B(k)` is non-commutative, `B_u(k)` is non-commutative!**
        obtain ⟨I_Z0, _, _, Abar, _, _, _, _, incl, hincl_inj, hπ_surj, hπ_ker, hAbar_solv,
          hZ0_unip, hZ0_pos, hZ0_lt_Iu, hAbar_lt, hdim_sum, hrank_eq⟩ :=
          noncomm_unipotent_quotient_reduction hsolv hBu_comm
        -- Take diagonalisable closure `Dbar` of `π(D(k))` in `Abar`.
        let SD : Set (WithConv (Abar →ₐ[k] k)) :=
          { y | ∃ d : WithConv (A →ₐ[k] k), KillsIdeal k A I_D d ∧ kPointsPullHom (k := k) incl d = y }
        have hSD_comm : ∀ y₁ ∈ SD, ∀ y₂ ∈ SD, y₁ * y₂ = y₂ * y₁ := by
          rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
          rw [← map_mul, ← map_mul, hD_comm d₁ d₂ hd₁ hd₂]
        have hSD_ss : ∀ y ∈ SD, IsSemisimplePoint y := by
          rintro _ ⟨d, hd, rfl⟩
          exact isSemisimplePoint_kPointsPullHom incl (hD_ss d hd)
        have ⟨hIDbar_hopf, hIDbar_red, ⟨Mbar, _, _, ⟨eDbar⟩⟩, hSD_kills, _, _⟩ :=
          exists_diagHopf_of_comm_semisimple_set (k := k) (A := Abar) SD hSD_comm hSD_ss
        let I_Dbar := vanishingIdeal k Abar (Subgroup.closure SD)
        -- Apply IH to `(Abar, Dbar)`.
        obtain ⟨I_Tbar, _, _, hTbar_torus, hTbar_le_Dbar, hTbar_dim⟩ :=
          ih' Abar hAbar_lt hAbar_solv Mbar I_Dbar eDbar
        -- Pull back `Tbar` to `H = π⁻¹(Tbar) ≤ B`.
        have ⟨hIH_hopf, hIH_dom, hIH_kills, hIH_dim⟩ :=
          pullback_connected_of_connected_kernel incl hπ_surj I_Z0 hπ_ker I_Tbar
        let I_H := (Ideal.map incl.toAlgHom.toRingHom I_Tbar).radical
        have _ : Algebra.FiniteType k (A ⧸ I_H) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_H) Ideal.Quotient.mk_surjective
        have hH_lt : algDim (A ⧸ I_H) < algDim A := by
          rw [hIH_dim, hTbar_dim, hrank_eq]
          have hIu_le : algDim (A ⧸ unipotentPartIdeal k A) ≤ algDim A := by
            have ⟨_, Q, _, _, _, _, _, _, _, _, _, _, hdimQ⟩ :=
              isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable (k := k) (A := A) hsolv
            omega
          omega
        have hH_solv : Group.IsSolvable (WithConv ((A ⧸ I_H) →ₐ[k] k)) := by
          let emb := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H)
          have hinj : Function.Injective emb := fun u v h => by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            exact AlgHom.congr_fun (congrArg WithConv.ofConv h) a
          exact Group.isSolvable_of_isSolvable_injective hinj
        -- Show `I_H ≤ I_D`.
        have hIH_le_ID : I_H ≤ I_D := by
          intro a ha
          have _ : Algebra.FiniteType k (A ⧸ I_D) :=
            Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_D) Ideal.Quotient.mk_surjective
          have hnil : IsNilpotent (Ideal.Quotient.mk I_D a) := by
            refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
            let d : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k I_D))
            have hdD : KillsIdeal k A I_D d := fun x hx => by
              change f (Ideal.Quotient.mk I_D x) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
            have hdH : KillsIdeal k A I_H d := (hIH_kills d).mpr fun b hb =>
              hSD_kills _ ⟨d, hdD, rfl⟩ b (hTbar_le_Dbar hb)
            exact hdH a ha
          exact Ideal.Quotient.eq_zero_iff_mem.mp (IsReduced.eq_zero _ hnil)
        -- Show `H_u = Z₀` so `algDim (A ⧸ I_H) - algDim H_u = algDim (Abar ⧸ I_Tbar) = algDim A - algDim B_u`.
        have hHu_dim : algDim ((A ⧸ I_H) ⧸ unipotentPartIdeal k (A ⧸ I_H)) = algDim (A ⧸ I_Z0) := by
          let IuH_pull : Ideal A := (unipotentPartIdeal k (A ⧸ I_H)).comap (Ideal.Quotient.mk I_H)
          let eHu : (A ⧸ IuH_pull) ≃+* ((A ⧸ I_H) ⧸ unipotentPartIdeal k (A ⧸ I_H)) :=
            RingEquiv.ofBijective
              (Ideal.Quotient.lift IuH_pull ((Ideal.Quotient.mk _).comp (Ideal.Quotient.mk I_H))
                (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
              intro x y h
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
              obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
              apply Ideal.Quotient.eq.mpr
              change Ideal.Quotient.mk I_H (a - b) ∈ unipotentPartIdeal k (A ⧸ I_H)
              rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact h, by
              intro z
              obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
              exact ⟨Ideal.Quotient.mk IuH_pull a, rfl⟩⟩
          rw [← algDim_eq_of_ringEquiv eHu]
          have hIuH_eq_Z0 : IuH_pull = I_Z0 := by
            let mkH : A →ₐc[k] (A ⧸ I_H) := Bialgebra.Quotient.mkBialgHom I_H
            have hpts : ∀ x : WithConv ((A ⧸ I_H) →ₐ[k] k),
                IsUnipotentPoint x ↔ KillsIdeal k A I_Z0 (kPointsPullHom (k := k) mkH x) := by
              intro x
              let g := kPointsPullHom (k := k) mkH x
              have hgH : KillsIdeal k A I_H g := fun a ha => by
                change x.ofConv (Ideal.Quotient.mk I_H a) = 0
                rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
              have hpush : IsUnipotentPoint x ↔ IsUnipotentPoint g := by
                constructor
                · intro hx; exact isUnipotentPoint_kPointsPullHom mkH hx
                · intro hg
                  apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
                  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
                  have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (jordan_map_bialgHom mkH x).2) a
                  change (jordanUnipotent g).ofConv a = (jordanUnipotent x).ofConv (Ideal.Quotient.mk I_H a) at h1
                  rw [← hg] at h1; exact h1
              rw [hpush, ← hπ_ker g]
              constructor
              · intro hg
                have hy_u : IsUnipotentPoint (kPointsPullHom (k := k) incl g) :=
                  isUnipotentPoint_kPointsPullHom incl hg
                have hy_ss : IsSemisimplePoint (kPointsPullHom (k := k) incl g) :=
                  isSemisimplePoint_of_killsIdeal_isTorus I_Tbar
                    ((isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hTbar_torus) ((hIH_kills g).mp hgH)
                have huniq := jordan_unique hy_ss isUnipotentPoint_one (Commute.one_right _) (mul_one _).symm
                rw [← hy_u] at huniq
                exact huniq.2.symm
              · intro hg1; exact hZ0_unip g ((hπ_ker g).mp hg1)
            apply le_antisymm
            · intro a ha
              have _ : Algebra.FiniteType k (A ⧸ I_Z0) :=
                Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Z0) Ideal.Quotient.mk_surjective
              have hnil : IsNilpotent (Ideal.Quotient.mk I_Z0 a) := by
                refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
                let g : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k I_Z0))
                have hgZ : KillsIdeal k A I_Z0 g := fun x hx => by
                  change f (Ideal.Quotient.mk I_Z0 x) = 0
                  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
                have hgH : KillsIdeal k A I_H g := (hIH_kills g).mpr (by
                  rw [(hπ_ker g).mpr hgZ]
                  intro b hb; exact Submodule.IsCoideal.counit_eq_zero (I := I_Tbar.restrictScalars k) hb)
                let x : WithConv ((A ⧸ I_H) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_H g.ofConv hgH)
                have hgx : kPointsPullHom (k := k) mkH x = g := by
                  apply WithConv.ofConv_injective; apply AlgHom.ext; intro y; rfl
                have hxu : IsUnipotentPoint x := (hpts x).mpr (hgx.symm ▸ hgZ)
                exact ha x hxu
              exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
            · intro a ha x hx
              exact ((hpts x).mp hx) a ha
          rw [hIuH_eq_Z0]
        -- Push `D` into `H` via `J_D := Ideal.map (Ideal.Quotient.mk I_H) I_D`.
        let J_D : Ideal (A ⧸ I_H) := Ideal.map (Ideal.Quotient.mk I_H) I_D
        let eJD_alg : ((A ⧸ I_H) ⧸ J_D) ≃ₐ[k] (A ⧸ I_D) :=
          AlgEquiv.ofBijective
            (Ideal.Quotient.liftₐ J_D (Ideal.Quotient.liftₐ I_H (Ideal.Quotient.mkₐ k I_D)
              (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hIH_le_ID ha))) (by
                intro z hz
                rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hz
                obtain ⟨a, ha, rfl⟩ := hz
                exact Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
            intro x y h
            obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
            obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
            apply Ideal.Quotient.eq.mpr
            change Ideal.Quotient.mk I_H (a - b) ∈ J_D
            exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp h), by
            intro z
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            exact ⟨Ideal.Quotient.mk J_D (Ideal.Quotient.mk I_H a), rfl⟩⟩
        have _ : J_D.IsHopfIdeal k := by
          refine
            { counit_eq_zero := fun z hz => ?_
              map_mkQ_comul_eq_zero := fun z hz => ?_
              antipode_mem := fun z hz => ?_ }
          · change z ∈ J_D at hz
            rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hz
            obtain ⟨a, ha, rfl⟩ := hz
            rw [Bialgebra.Quotient.counit_mk]
            exact Submodule.IsCoideal.counit_eq_zero (I := I_D.restrictScalars k) ha
          · change z ∈ J_D at hz
            rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hz
            obtain ⟨a, ha, rfl⟩ := hz
            change TensorProduct.map (Ideal.Quotient.mkₐ k J_D).toLinearMap (Ideal.Quotient.mkₐ k J_D).toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_H a)) = 0
            rw [Bialgebra.Quotient.comul_mk]
            apply (TensorProduct.congr eJD_alg.toLinearEquiv eJD_alg.toLinearEquiv).injective
            rw [map_zero]
            have hcomp2 : TensorProduct.map eJD_alg.toLinearMap eJD_alg.toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k J_D).toLinearMap (Ideal.Quotient.mkₐ k J_D).toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k I_H).toLinearMap (Ideal.Quotient.mkₐ k I_H).toLinearMap =
                TensorProduct.map (Ideal.Quotient.mkₐ k I_D).toLinearMap (Ideal.Quotient.mkₐ k I_D).toLinearMap := by
              apply TensorProduct.ext'; intro x y; rfl
            change (TensorProduct.map eJD_alg.toLinearMap eJD_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k J_D).toLinearMap (Ideal.Quotient.mkₐ k J_D).toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_H).toLinearMap (Ideal.Quotient.mkₐ k I_H).toLinearMap)
              (Coalgebra.comul (R := k) a) = 0
            rw [hcomp2]
            exact Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := I_D.restrictScalars k) ha
          · rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hz
            obtain ⟨a, ha, rfl⟩ := hz
            rw [HopfAlgebra.Quotient.antipode_mk]
            exact Ideal.mem_map_of_mem _ (Ideal.IsHopfIdeal.antipode_mem (R := k) ha)
        have hred_JD : _root_.IsReduced ((A ⧸ I_H) ⧸ J_D) := by
          rw [isReduced_iff]; intro z ⟨r, hr⟩
          have h1 : (eJD_alg z) ^ r = 0 := by rw [← map_pow, hr, map_zero]
          exact eJD_alg.injective ((IsReduced.eq_zero _ ⟨r, h1⟩).trans (map_zero _).symm)
        let eJD_bialg : ((A ⧸ I_H) ⧸ J_D) ≃ₐc[k] (A ⧸ I_D) :=
          { __ := eJD_alg
            map_smul' := map_smul eJD_alg
            counit_comp := by
              apply LinearMap.ext; intro z
              obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
              change Coalgebra.counit (R := k) (Ideal.Quotient.mk I_D a) =
                Coalgebra.counit (R := k) (Ideal.Quotient.mk J_D (Ideal.Quotient.mk I_H a))
              rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
            map_comp_comul := by
              apply LinearMap.ext; intro z
              obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
              simp only [LinearMap.comp_apply]
              change TensorProduct.map eJD_alg.toLinearMap eJD_alg.toLinearMap
                (Coalgebra.comul (R := k) (Ideal.Quotient.mk J_D (Ideal.Quotient.mk I_H a))) =
                Coalgebra.comul (R := k) (Ideal.Quotient.mk I_D a)
              rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
              have hcomp2 : TensorProduct.map eJD_alg.toLinearMap eJD_alg.toLinearMap ∘ₗ
                  TensorProduct.map (Ideal.Quotient.mkₐ k J_D).toLinearMap (Ideal.Quotient.mkₐ k J_D).toLinearMap ∘ₗ
                  TensorProduct.map (Ideal.Quotient.mkₐ k I_H).toLinearMap (Ideal.Quotient.mkₐ k I_H).toLinearMap =
                  TensorProduct.map (Ideal.Quotient.mkₐ k I_D).toLinearMap (Ideal.Quotient.mkₐ k I_D).toLinearMap := by
                apply TensorProduct.ext'; intro x y; rfl
              exact LinearMap.congr_fun hcomp2 (Coalgebra.comul (R := k) a) }
        -- Apply IH to `(A ⧸ I_H, J_D)`.
        obtain ⟨J_T, _, _, hJT_torus, hJT_le_JD, hJT_dim⟩ :=
          ih' (A ⧸ I_H) hH_lt hH_solv M J_D (eJD_bialg.trans eD)
        -- Pull `J_T` back to `A` via `I_T := J_T.comap (Ideal.Quotient.mk I_H)`.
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
            intro z
            obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
            exact ⟨Ideal.Quotient.mk I_T a, rfl⟩⟩
        have _ : I_T.IsHopfIdeal k := by
          refine
            { counit_eq_zero := fun a ha => ?_
              map_mkQ_comul_eq_zero := fun a ha => ?_
              antipode_mem := fun a ha => ?_ }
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
        have hIT_dom : IsDomain (A ⧸ I_T) :=
          Function.Injective.isDomain eT_alg.toRingEquiv.toRingHom eT_alg.injective
        let eT_bialg : (A ⧸ I_T) ≃ₐc[k] ((A ⧸ I_H) ⧸ J_T) :=
          { __ := eT_alg
            map_smul' := map_smul eT_alg
            counit_comp := by
              apply LinearMap.ext; intro z
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
              change Coalgebra.counit (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_H a)) =
                Coalgebra.counit (R := k) (Ideal.Quotient.mk I_T a)
              rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
            map_comp_comul := by
              apply LinearMap.ext; intro z
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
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
        have hIT_torus : IsSplitTorus k (Spec[k] (A ⧸ I_T)) := by
          obtain ⟨r, ⟨eJ⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus
            ((isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hJT_torus)
          exact isSplitTorus_of_bialgEquiv_diagM (eT_bialg.trans eJ)
        have hIT_le_ID : I_T ≤ I_D := fun a ha => by
          have hmem : Ideal.Quotient.mk I_H a ∈ J_D := hJT_le_JD ha
          rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem
          obtain ⟨b, hb, hba⟩ := hmem
          have hsub : b - a ∈ I_H := Ideal.Quotient.eq.mp hba
          have ha_eq : a = b - (b - a) := by ring
          rw [ha_eq]
          exact I_D.sub_mem hb (hIH_le_ID hsub)
        refine ⟨I_T, inferInstance, hIT_dom, hIT_torus, hIT_le_ID, ?_⟩
        rw [algDim_eq_of_ringEquiv eT_alg.toRingEquiv, hJT_dim, hHu_dim, hIH_dim,
          Nat.add_sub_cancel_left, hTbar_dim, hrank_eq]

/-- Every semisimple element of a connected solvable group `B = Spec A` lies in a maximal split
torus `T = Spec (A ⧸ I_T)` of dimension `algDim B - algDim B_u`. -/
theorem exists_maximalTorus_mem_of_solvable_semisimple {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hsolv : Group.IsSolvable (WithConv (A →ₐ[k] k)))
    (s : WithConv (A →ₐ[k] k)) (hs : IsSemisimplePoint s) :
    ∃ (I_T : Ideal A) (_ : I_T.IsHopfIdeal k) (_ : IsDomain (A ⧸ I_T)),
      IsSplitTorus k (Spec[k] (A ⧸ I_T)) ∧
      KillsIdeal k A I_T s ∧
      algDim (A ⧸ I_T) = algDim A - algDim (A ⧸ unipotentPartIdeal k A) := by
  have ⟨hID_hopf, hID_red, ⟨M, _, _, ⟨eD⟩⟩, hs_kills, _, _⟩ :=
    exists_diagHopf_of_comm_semisimple_set (k := k) (A := A) ({s} : Set _)
      (by rintro _ rfl _ rfl; rfl) (by rintro _ rfl; exact hs)
  obtain ⟨I_T, _, _, hT_torus, hT_le, hT_dim⟩ :=
    exists_maximalTorus_contains_diag_of_solvable hsolv (vanishingIdeal k A (Subgroup.closure {s})) eD
  exact ⟨I_T, inferInstance, inferInstance, hT_torus, fun a ha => hs_kills s rfl a (hT_le ha), hT_dim⟩

/-- Every torus `S = Spec (A ⧸ I_S)` in a connected solvable group `B = Spec A` is contained in a
maximal split torus `T = Spec (A ⧸ I_T)` of dimension `algDim B - algDim B_u`. -/
theorem exists_maximalTorus_le_of_solvable_torus {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hsolv : Group.IsSolvable (WithConv (A →ₐ[k] k)))
    (I_S : Ideal A) [I_S.IsHopfIdeal k]
    (hS : IsTorus k (Spec[k] (A ⧸ I_S))) :
    ∃ (I_T : Ideal A) (_ : I_T.IsHopfIdeal k) (_ : IsDomain (A ⧸ I_T)),
      IsSplitTorus k (Spec[k] (A ⧸ I_T)) ∧
      I_T ≤ I_S ∧
      algDim (A ⧸ I_T) = algDim A - algDim (A ⧸ unipotentPartIdeal k A) := by
  obtain ⟨r, ⟨eS⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hS
  have _ : IsDomain (A ⧸ I_S) :=
    Function.Injective.isDomain eS.toAlgEquiv.toRingEquiv.toRingHom eS.injective
  exact exists_maximalTorus_contains_diag_of_solvable hsolv I_S eS

end SolvableMaximalToriExistence

end GroupScheme

end AlgebraicGeometry
