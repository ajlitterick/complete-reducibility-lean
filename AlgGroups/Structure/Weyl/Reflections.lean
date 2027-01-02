/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Weyl.RankOne
import AlgGroups.Structure.Levi.LeviWeyl

/-!
# Reflections in the Weyl group

`k` is an algebraically closed field, `G = Spec A` a connected reductive group (`A` a commutative
Hopf domain of finite type) and `T = Spec (A ⧸ I)` a maximal torus of `G`.

## Main results

* `diagConjCoeff_eq_zero_of_forall_pdDiagWeightProj_eq_zero`: a diagonalisable subgroup of a
  connected group which acts trivially on the Lie algebra is central.
* `hasReflections`: every root `α` has a reflection `s ∈ W(G, T)`, acting on `X(T)` by
  `s • x = x - a(x) α` for an additive `a : X(T) → ℤ` with `a(α) = 2`.
* `neg_mem_rootSet`: if `α` is a root, so is `-α`.
* `eq_or_eq_neg_of_mem_rootSet_of_zsmul_eq'`: a root `β` with `m β = n α`, `m ≠ 0`, is `α`
  or `-α`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k]

/-! ### Diagonalisable subgroups acting trivially on the Lie algebra -/

section TrivialOnLie

variable {B : Type u} [CommRing B] [HopfAlgebra k B]

/-- An element of the augmentation ideal `𝔪` of `B` killed by every point derivation lies in
`𝔪 ^ 2`. -/
lemma mem_ker_counit_sq_of_forall_pointDerivation {x : B}
    (hx : Coalgebra.counit (R := k) x = 0) (h : ∀ D : PointDerivation k B, D x = 0) :
    x ∈ RingHom.ker (Bialgebra.counitAlgHom k B : B →+* k) ^ 2 := by
  by_contra hmem
  let p : Submodule k B := (RingHom.ker (Bialgebra.counitAlgHom k B : B →+* k) ^ 2).restrictScalars k
  have hxp : x ∉ p := hmem
  obtain ⟨f, hfx, hfp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxp inferInstance
  have hf0 : ∀ y ∈ p, f y = 0 := fun y hy =>
    (Submodule.eq_bot_iff _).mp hfp _ (Submodule.mem_map_of_mem hy)
  let r : B →ₗ[k] B := LinearMap.id - (Algebra.linearMap k B) ∘ₗ Coalgebra.counit (R := k)
  have hr : ∀ a : B, r a = a - algebraMap k B (Coalgebra.counit (R := k) a) := fun a => rfl
  have hrm : ∀ a : B, r a ∈ RingHom.ker (Bialgebra.counitAlgHom k B : B →+* k) := fun a => by
    rw [RingHom.mem_ker, hr]
    change Coalgebra.counit (R := k) (a - algebraMap k B (Coalgebra.counit (R := k) a)) = 0
    rw [map_sub, Bialgebra.counit_algebraMap]
    simp
  let D : PointDerivation k B :=
    { toLinearMap := f ∘ₗ r
      leibniz := fun a b => by
        have key : r (a * b) = Coalgebra.counit (R := k) a • r b +
            Coalgebra.counit (R := k) b • r a + r a * r b := by
          simp only [hr, Bialgebra.counit_mul, Algebra.smul_def, map_mul]
          ring
        change f (r (a * b)) = Coalgebra.counit (R := k) a * f (r b) +
          f (r a) * Coalgebra.counit (R := k) b
        rw [key, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          hf0 (r a * r b) (by
            change r a * r b ∈ RingHom.ker (Bialgebra.counitAlgHom k B : B →+* k) ^ 2
            rw [pow_two]; exact Ideal.mul_mem_mul (hrm a) (hrm b)), add_zero]
        ring }
  apply hfx
  have h1 : D x = f (r x) := rfl
  rw [hr, hx, map_zero, sub_zero] at h1
  rw [← h1, h D]

variable {M : Type u} [AddCommGroup M]

open Classical in
/-- A product of weight vectors for a diagonalisable subgroup is a weight vector. -/
lemma diagConjCoeff_mul_diagConjCoeff (φ : B →ₐc[k] AddMonoidAlgebra k M) (p q m : M)
    (a b : B) :
    diagConjCoeff φ m (diagConjCoeff φ p a * diagConjCoeff φ q b) =
      if p + q = m then diagConjCoeff φ p a * diagConjCoeff φ q b else 0 := by
  change (diagUnivOrbit φ (diagConjCoeff φ p a * diagConjCoeff φ q b)).coeff m = _
  rw [map_mul, diagUnivOrbit_diagConjCoeff, diagUnivOrbit_diagConjCoeff,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- The weight components for a diagonalisable subgroup preserve the augmentation ideal. -/
lemma diagConjCoeff_mem_ker_counit (φ : B →ₐc[k] AddMonoidAlgebra k M) (m : M) {b : B}
    (hb : b ∈ RingHom.ker (Bialgebra.counitAlgHom k B : B →+* k)) :
    diagConjCoeff φ m b ∈ RingHom.ker (Bialgebra.counitAlgHom k B : B →+* k) := by
  classical
  rw [RingHom.mem_ker] at hb ⊢
  change Coalgebra.counit (R := k) (diagConjCoeff φ m b) = 0
  rw [counit_diagConjCoeff]
  split_ifs
  · exact hb
  · rfl

/-- Let the diagonalisable subgroup `φ : B → k[M]` of `H = Spec B` act trivially on `Lie H`.
If its components of nonzero weight on `B` lie in `𝔪 ^ (j + 2)`, for `𝔪` the augmentation ideal,
they lie in `𝔪 ^ (j + 3)`. -/
lemma diagConjCoeff_mem_pow_succ (φ : B →ₐc[k] AddMonoidAlgebra k M) (j : ℕ)
    (h : ∀ m : M, m ≠ 0 → ∀ b : B,
      diagConjCoeff φ m b ∈ RingHom.ker (Bialgebra.counitAlgHom k B : B →+* k) ^ (j + 2))
    {m : M} (hm : m ≠ 0) (b : B) :
    diagConjCoeff φ m b ∈ RingHom.ker (Bialgebra.counitAlgHom k B : B →+* k) ^ (j + 3) := by
  classical
  have step : ∀ y ∈ RingHom.ker (Bialgebra.counitAlgHom k B : B →+* k) ^ (j + 2),
      diagConjCoeff φ m y ∈ RingHom.ker (Bialgebra.counitAlgHom k B : B →+* k) ^ (j + 3) := by
    intro y hy
    rw [show j + 2 = (j + 1) + 1 from rfl, pow_succ'] at hy
    refine Submodule.mul_induction_on hy (fun a ha b' hb' => ?_) (fun y₁ y₂ h₁ h₂ => ?_)
    · have hb1 : b' ∈ RingHom.ker (Bialgebra.counitAlgHom k B : B →+* k) :=
        Ideal.pow_le_self (Nat.succ_ne_zero j) hb'
      have hab : diagConjCoeff φ m (a * b') = diagConjCoeff φ m
          ((∑ p ∈ (diagUnivOrbit φ a).coeff.support, diagConjCoeff φ p a) *
            ∑ q ∈ (diagUnivOrbit φ b').coeff.support, diagConjCoeff φ q b') := by
        rw [diagConjCoeff_sum, diagConjCoeff_sum]
      rw [hab, Finset.sum_mul_sum, map_sum]
      refine Ideal.sum_mem _ fun p _ => ?_
      rw [map_sum]
      refine Ideal.sum_mem _ fun q _ => ?_
      rw [diagConjCoeff_mul_diagConjCoeff]
      split_ifs with hpq
      · by_cases hp : p = 0
        · have hq : q ≠ 0 := fun hq => hm (by rw [← hpq, hp, hq, add_zero])
          rw [show j + 3 = 1 + (j + 2) from by omega, pow_add, pow_one]
          exact Ideal.mul_mem_mul (diagConjCoeff_mem_ker_counit φ p ha) (h q hq b')
        · rw [show j + 3 = (j + 2) + 1 from rfl, pow_succ]
          exact Ideal.mul_mem_mul (h p hp a) (diagConjCoeff_mem_ker_counit φ q hb1)
      · exact Ideal.zero_mem _
    · rw [map_add]; exact Ideal.add_mem _ h₁ h₂
  have hfix : diagConjCoeff φ m (diagConjCoeff φ m b) = diagConjCoeff φ m b := by
    rw [diagConjCoeff_comp, ite_eq_left rfl]
  rw [← hfix]
  exact step _ (h m hm b)

/-- **A diagonalisable subgroup acting trivially on the Lie algebra is central.** Let
`H = Spec B` be a connected group (`B` a Hopf domain of finite type) and `φ : B → k[M]` the
comorphism of a homomorphism from the diagonalisable group with character group `M` to `H`. If
all components of nonzero weight on `Lie H` vanish, so do all components of nonzero weight on
`B`. -/
theorem diagConjCoeff_eq_zero_of_forall_pdDiagWeightProj_eq_zero [IsDomain B]
    [Algebra.FiniteType k B] (φ : B →ₐc[k] AddMonoidAlgebra k M)
    (h : ∀ m : M, m ≠ 0 → ∀ D : PointDerivation k B, pdDiagWeightProj φ m D = 0)
    {m : M} (hm : m ≠ 0) (b : B) : diagConjCoeff φ m b = 0 := by
  classical
  have _ : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have hpow : ∀ j : ℕ, ∀ m : M, m ≠ 0 → ∀ b : B,
      diagConjCoeff φ m b ∈ RingHom.ker (Bialgebra.counitAlgHom k B : B →+* k) ^ (j + 2) := by
    intro j
    induction j with
    | zero =>
      intro m hm b
      refine mem_ker_counit_sq_of_forall_pointDerivation ?_ fun D => ?_
      · rw [counit_diagConjCoeff, ite_eq_right hm]
      · change pdDiagWeightProj φ m D b = 0
        rw [h m hm D]; rfl
    | succ j ih => exact fun m hm b => diagConjCoeff_mem_pow_succ φ j ih hm b
  have htop : RingHom.ker (Bialgebra.counitAlgHom k B : B →+* k) ≠ ⊤ := RingHom.ker_ne_top _
  have hbot := Ideal.iInf_pow_eq_bot_of_isDomain _ htop
  have hmem : diagConjCoeff φ m b ∈ ⨅ i : ℕ, RingHom.ker (Bialgebra.counitAlgHom k B : B →+* k) ^ i := by
    rw [Ideal.mem_iInf]
    intro i
    exact Ideal.pow_le_pow_right (Nat.le_add_right i 2) (hpow i m hm b)
  rw [hbot] at hmem
  exact hmem

end TrivialOnLie

/-! ### Conjugation by a rational point on points with values in an algebra -/

section ConjPoints

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- Composition of an `R`-valued point `h` with left translation by `g ∈ G(k)` is `g * h`. -/
lemma comp_leftTransAlgHom_of_algebra {R : Type u} [CommRing R] [Algebra k R]
    (h : WithConv (A →ₐ[k] R)) (g : WithConv (A →ₐ[k] k)) :
    h.ofConv.comp (leftTransAlgHom g) = (convPost k A (Algebra.ofId k R) g * h).ofConv := by
  have hg : convPost k A (Algebra.ofId k R) g =
      WithConv.toConv ((Algebra.ofId k R).comp g.ofConv) := by
    rcases g with ⟨g⟩
    rw [convPost_apply]
  rw [hg]
  ext a
  have h2 : (h.ofConv.toLinearMap ∘ₗ (TensorProduct.lid k A).toLinearMap) ∘ₗ
        g.ofConv.toLinearMap.rTensor A =
      (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
        TensorProduct.map ((Algebra.ofId k R).comp g.ofConv).toLinearMap
          h.ofConv.toLinearMap := by
    apply TensorProduct.ext'; intro a₁ a₂
    simp [TensorProduct.lid_tmul, Algebra.smul_def]
  have h1 : (h.ofConv.comp (leftTransAlgHom g)).toLinearMap =
      ((Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
        TensorProduct.map ((Algebra.ofId k R).comp g.ofConv).toLinearMap
          h.ofConv.toLinearMap) ∘ₗ
        Coalgebra.comul (R := k) (A := A) := by
    rw [AlgHom.comp_toLinearMap, leftTransAlgHom_toLinearMap,
      ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, h2]
  exact LinearMap.congr_fun h1 a

/-- Composition of an `R`-valued point `h` with right translation by `g ∈ G(k)` is `h * g`. -/
lemma comp_rightTransAlgHom_of_algebra {R : Type u} [CommRing R] [Algebra k R]
    (h : WithConv (A →ₐ[k] R)) (g : WithConv (A →ₐ[k] k)) :
    h.ofConv.comp (rightTransAlgHom g) = (h * convPost k A (Algebra.ofId k R) g).ofConv := by
  have hg : convPost k A (Algebra.ofId k R) g =
      WithConv.toConv ((Algebra.ofId k R).comp g.ofConv) := by
    rcases g with ⟨g⟩
    rw [convPost_apply]
  rw [hg]
  ext a
  have h2 : (h.ofConv.toLinearMap ∘ₗ (TensorProduct.rid k A).toLinearMap) ∘ₗ
        g.ofConv.toLinearMap.lTensor A =
      (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
        TensorProduct.map h.ofConv.toLinearMap
          ((Algebra.ofId k R).comp g.ofConv).toLinearMap := by
    apply TensorProduct.ext'; intro a₁ a₂
    simp [TensorProduct.rid_tmul, Algebra.smul_def, mul_comm]
  have h1 : (h.ofConv.comp (rightTransAlgHom g)).toLinearMap =
      ((Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
        TensorProduct.map h.ofConv.toLinearMap
          ((Algebra.ofId k R).comp g.ofConv).toLinearMap) ∘ₗ
        Coalgebra.comul (R := k) (A := A) := by
    rw [AlgHom.comp_toLinearMap, rightTransAlgHom_toLinearMap,
      ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, h2]
  exact LinearMap.congr_fun h1 a

/-- Composition of an `R`-valued point `h` with conjugation by `g ∈ G(k)` is `g * h * g⁻¹`. -/
lemma comp_conjAlgEquiv_of_algebra {R : Type u} [CommRing R] [Algebra k R]
    (h : WithConv (A →ₐ[k] R)) (g : WithConv (A →ₐ[k] k)) :
    h.ofConv.comp (conjAlgEquiv g).toAlgHom =
      (convPost k A (Algebra.ofId k R) g * h * (convPost k A (Algebra.ofId k R) g)⁻¹).ofConv := by
  change (h.ofConv.comp (leftTransAlgHom g)).comp (rightTransAlgHom g⁻¹) = _
  rw [comp_leftTransAlgHom_of_algebra, comp_rightTransAlgHom_of_algebra, map_inv]

end ConjPoints

/-! ### The kernel of a root is central in the corresponding Levi subgroup -/

section KerRoot

variable [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable {M : Type u} [AddCommGroup M]

/-- For a homomorphism `π : X(T) → M`, the composite `A → k[X(T)] → k[M]` of the comorphism of
the inclusion of the torus `T = Spec (A ⧸ I)` in `G` with the map induced by `π`. For `π`
surjective it is the comorphism of the inclusion in `G` of the subgroup of `T` on which the
characters in `ker π` are trivial; for `π` the quotient map by `ℤ α`, this is the kernel of
`α`. -/
noncomputable def kerCharHom (hT : IsTorus k (Spec[k] (A ⧸ I)))
    (π : CharLattice k I →+ M) : A →ₐc[k] AddMonoidAlgebra k M :=
  (AddMonoidAlgebra.mapDomainBialgHom k π).comp (torusChar I hT)

omit [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
lemma kerCharHom_apply (hT : IsTorus k (Spec[k] (A ⧸ I)))
    (π : CharLattice k I →+ M) (a : A) :
    kerCharHom I hT π a = AddMonoidAlgebra.mapDomainAlgHom k k π (torusChar I hT a) := rfl

omit [IsDomain A] [IsDomain (A ⧸ I)] in
/-- If the weights of `T` on a vector `D` of `Lie G` lie in `ker π`, the components of `D` of
nonzero weight for `kerCharHom I hT π` vanish. -/
lemma pdDiagWeightProj_kerCharHom_eq_zero (hT : IsTorus k (Spec[k] (A ⧸ I)))
    (π : CharLattice k I →+ M) {D : PointDerivation k A}
    (hD : ∀ χ : CharLattice k I, π χ ≠ 0 → torusWeightProj I hT χ D = 0)
    {ψ : M} (hψ : ψ ≠ 0) :
    pdDiagWeightProj (M := M) (kerCharHom I hT π) ψ D = 0 := by
  classical
  have hE : ∀ χ : CharLattice k I,
      torusWeightProj I hT χ (pdDiagWeightProj (M := M) (kerCharHom I hT π) ψ D) = 0 := by
    intro χ
    refine (pdDiagWeightProj_mapDomain_comp (M := CharLattice k I) (N := M) (torusChar I hT) π
      (kerCharHom I hT π) (kerCharHom_apply I hT π) χ ψ D).trans ?_
    split_ifs with hχ
    · exact hD χ (hχ ▸ hψ)
    · rfl
  obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I hT
  have hsum := torusWeightProj_sum I hT hS (pdDiagWeightProj (M := M) (kerCharHom I hT π) ψ D)
  rw [← hsum]
  exact Finset.sum_eq_zero fun χ _ => hE χ

omit [IsDomain A] in
omit [IsDomain (A ⧸ I)] in
/-- **The kernel of `α` is central.** Let `H = Spec (A ⧸ J)` be a connected closed subgroup of
`G` containing the torus `T`, and `π : X(T) → M` a homomorphism such that the weights of `T` on
`Lie H` lie in `ker π`. Then the components of nonzero weight on `A` for `kerCharHom I hT π` lie
in `J`. For `π` the quotient map by `ℤ α`: if the weights of `T` on `Lie H` lie in `ℤ α`, the
kernel of `α` in `T` centralises `H`. -/
theorem diagConjCoeff_kerCharHom_mem (hT : IsTorus k (Spec[k] (A ⧸ I)))
    (π : CharLattice k I →+ M) (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)] (hJI : J ≤ I)
    (hLie : ∀ D ∈ pointDerivationKill (k := k) J, ∀ χ : CharLattice k I,
      π χ ≠ 0 → torusWeightProj I hT χ D = 0)
    {ψ : M} (hψ : ψ ≠ 0) (a : A) :
    diagConjCoeff (kerCharHom I hT π) ψ a ∈ J := by
  have _ : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  have h0 : ∀ a ∈ J, kerCharHom I hT π a = 0 := fun a ha => by
    rw [kerCharHom_apply, (torusChar_eq_zero_iff I hT a).mpr (hJI ha), map_zero]
  obtain ⟨φB, hφB⟩ : ∃ φB : (A ⧸ J) →ₐc[k] AddMonoidAlgebra k M,
      φB.comp (Bialgebra.Quotient.mkBialgHom (R := k) J) = kerCharHom I hT π :=
    ⟨quotLiftBialgHom J (kerCharHom I hT π) h0, BialgHom.ext fun _ => rfl⟩
  have hmk : ∀ (ψ : M) (a : A),
      Ideal.Quotient.mk J (diagConjCoeff (kerCharHom I hT π) ψ a) =
        diagConjCoeff φB ψ (Ideal.Quotient.mk J a) := fun ψ a => by
    have h := map_diagConjCoeff_comp (Bialgebra.Quotient.mkBialgHom (R := k) J) φB ψ a
    rw [hφB] at h
    exact h
  have hLieB : ∀ m : M, m ≠ 0 →
      ∀ D : PointDerivation k (A ⧸ J), pdDiagWeightProj φB m D = 0 := by
    intro m hm D
    ext b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    change D (diagConjCoeff φB m (Ideal.Quotient.mk J a)) = 0
    rw [← hmk]
    have h := pdDiagWeightProj_kerCharHom_eq_zero I hT π (D := pdRestrict J D)
      (hLie (pdRestrict J D) (pdRestrict_mem J D)) (ψ := m) hm
    exact DFunLike.congr_fun h a
  rw [← Ideal.Quotient.eq_zero_iff_mem, hmk]
  exact diagConjCoeff_eq_zero_of_forall_pdDiagWeightProj_eq_zero φB hLieB hψ _

/-- Let `π : X(T) → M` be a homomorphism and `n ∈ N_G(T)(k)` a point of a closed subgroup
`H = Spec (A ⧸ J)` of `G` such that the components of nonzero weight on `A` for
`kerCharHom I hT π` lie in `J`. Then the class `w` of `n` in `W(G, T)` satisfies
`π (w⁻¹ • x) = π x` for all `x ∈ X(T)`. -/
theorem map_inv_smul_eq_of_diagConjCoeff_kerCharHom_mem
    (hT : IsTorus k (Spec[k] (A ⧸ I)))
    (π : CharLattice k I →+ M) (J : Ideal A) [J.IsHopfIdeal k]
    (hC : ∀ ψ : M, ψ ≠ 0 → ∀ a : A, diagConjCoeff (kerCharHom I hT π) ψ a ∈ J)
    (n : normaliserPoints k I) (hn : n.1 ∈ killSubgroup (k := k) J) (x : CharLattice k I) :
    π ((QuotientGroup.mk n : WeylGroup k I)⁻¹ • x) = π x := by
  have hkill : KillsIdeal k A (diagCentraliserIdeal k A (kerCharHom I hT π)) n.1 := by
    rw [diagCentraliserIdeal, killsIdeal_span_iff]
    rintro _ ⟨a, ψ, hψ, rfl⟩
    exact (mem_killSubgroup_iff J n.1).mp hn _ (hC ψ hψ a)
  have hcomm := (killsIdeal_diagCentraliserIdeal_iff k (kerCharHom I hT π) n.1).mp hkill
  have hsz : (AddMonoidAlgebra.singleZeroAlgHom : k →ₐ[k] AddMonoidAlgebra k M) =
      Algebra.ofId k _ := Subsingleton.elim _ _
  rw [hsz] at hcomm
  change diagCharT k (kerCharHom I hT π) * convPost k A (Algebra.ofId k _) n.1 *
    (diagCharT k (kerCharHom I hT π))⁻¹ = convPost k A (Algebra.ofId k _) n.1 at hcomm
  have hconj := comp_conjAlgEquiv_of_algebra (diagCharT k (kerCharHom I hT π)) n.1
  have hd : convPost k A (Algebra.ofId k _) n.1 * diagCharT k (kerCharHom I hT π) *
      (convPost k A (Algebra.ofId k _) n.1)⁻¹ = diagCharT k (kerCharHom I hT π) := by
    rw [mul_inv_eq_iff_eq_mul] at hcomm
    rw [← hcomm, mul_inv_cancel_right]
  rw [hd] at hconj
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective x.toMul.val
  have hf1 : torusChar I hT f = AddMonoidAlgebra.single x (1 : k) := by
    rw [torusChar_apply, hf]
    exact torusCharEquiv_groupLike I hT x.toMul
  have hf2 : torusChar I hT (conjAlgEquiv n.1 f) =
      AddMonoidAlgebra.single ((QuotientGroup.mk n : WeylGroup k I)⁻¹ • x) (1 : k) := by
    rw [torusChar_conjAlgEquiv I hT n f, hf1, AddMonoidAlgebra.mapDomainAlgHom_apply,
      AddMonoidAlgebra.mapDomain_single]
    rfl
  have h1 := AlgHom.congr_fun hconj f
  change AddMonoidAlgebra.mapAlgHom _ (Algebra.ofId k k)
      (kerCharHom I hT π (conjAlgEquiv n.1 f)) =
    AddMonoidAlgebra.mapAlgHom _ (Algebra.ofId k k) (kerCharHom I hT π f) at h1
  rw [kerCharHom_apply, kerCharHom_apply, hf1, hf2, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
    AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapAlgHom_single,
    AddMonoidAlgebra.mapAlgHom_single] at h1
  exact (AddMonoidAlgebra.single_left_inj (by
    rw [Algebra.ofId_apply, map_one]; exact one_ne_zero)).mp h1

end KerRoot

/-! ### Reflections -/

section Reflections

variable [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

/-- **The negative of a root is a root**, for a connected reductive group `G` and a maximal
torus `T`. -/
theorem neg_mem_rootSet (hred : IsReductive k (Spec[k] A))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    -α ∈ rootSet I hT.isTorus := by
  obtain ⟨s, _, _, hsα, _⟩ := exists_weyl_reflection I hred hT α hα
  rw [← hsα]
  exact smul_mem_rootSet I hT.isTorus s hα

/-- **The only rational multiples of a root that are roots are `± α`.** Let `α` and `β` be roots
of the connected reductive group `G` with respect to the maximal torus `T`. If `m β = n α` with
`m ≠ 0`, then `β = α` or `β = -α`. -/
theorem eq_or_eq_neg_of_mem_rootSet_of_zsmul_eq'
    (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
    {α β : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) (hβ : β ∈ rootSet I hT.isTorus)
    {m n : ℤ} (hm : m ≠ 0) (h : m • β = n • α) : β = α ∨ β = -α :=
  eq_or_eq_neg_of_mem_rootSet_of_zsmul_eq I hred hT α hα (neg_mem_rootSet I hred hT hα) hβ hm h

/-- Let `α` be a root and `H = Spec (A ⧸ J)` a closed subgroup of `G` whose Lie algebra is the
sum of the weight spaces of `T` for the weights with a nonzero multiple in `ℤ α`. Then the
weights of `T` on `Lie H` lie in `ℤ α`. -/
lemma torusWeightProj_eq_zero_of_notMem_zmultiples
    (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
    {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) (J : Ideal A) [J.IsHopfIdeal k]
    (hLie : pointDerivationKill (k := k) J =
      ⨆ β, ⨆ (_ : ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α), pdWeightSpace I hT.isTorus β)
    {D : PointDerivation k A} (hD : D ∈ pointDerivationKill (k := k) J)
    {χ : CharLattice k I} (hχ : χ ∉ AddSubgroup.zmultiples α) :
    torusWeightProj I hT.isTorus χ D = 0 := by
  by_contra hne
  rw [hLie] at hD
  have hq : ∃ m n : ℤ, m ≠ 0 ∧ m • χ = n • α := by
    by_contra hq
    exact hne ((mem_iSup_pdWeightSpace_iff I hT.isTorus _ D).mp hD χ hq)
  have hχ0 : χ ≠ 0 := fun h => hχ (h ▸ zero_mem _)
  have hχr : χ ∈ rootSet I hT.isTorus := ⟨hχ0, fun hbot => hne (by
    have h := torusWeightProj_mem_pdWeightSpace I hT.isTorus χ D
    rw [hbot] at h
    exact (Submodule.mem_bot k).mp h)⟩
  obtain ⟨m, n, hm, hmn⟩ := hq
  rcases eq_or_eq_neg_of_mem_rootSet_of_zsmul_eq' I hred hT hα hχr hm hmn with h | h
  · exact hχ (h ▸ AddSubgroup.mem_zmultiples α)
  · exact hχ (h ▸ neg_mem (AddSubgroup.mem_zmultiples α))

omit [IsAlgClosed k] in
/-- The quotient of an additive group `X` by `ℤ α`, as a homomorphism with kernel `ℤ α`. -/
lemma exists_addMonoidHom_eq_zero_iff_mem_zmultiples {X : Type u} [AddCommGroup X] (α : X) :
    ∃ (M : Type u) (_ : AddCommGroup M) (π : X →+ M),
      ∀ χ : X, π χ = 0 ↔ χ ∈ AddSubgroup.zmultiples α :=
  ⟨X ⧸ AddSubgroup.zmultiples α, inferInstance, QuotientAddGroup.mk' _,
    fun χ => QuotientAddGroup.eq_zero_iff χ⟩

/-- For a root `α` and `cα` a cocharacter through `T` as in
`exists_cochar_forall_rootSet_eq_zero_iff`, the reflection of `exists_weyl_reflection` can be
taken in `W(L_G(cα), T)`. -/
theorem exists_mem_leviWeyl_smul_eq_neg
    (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
    (α : CharLattice k I) (hα : α ∈ rootSet I hT.isTorus)
    (cα : Cocharacter k (Spec[k] A)) (hcα : CocharFactorsThrough I cα)
    (hroot : ∀ β ∈ rootSet I hT.isTorus, cocharLatticeOf I cα hcα β = 0 →
      ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α)
    (hLie : pointDerivationKill (k := k) (dynamicLeviIdeal k A cα) =
      ⨆ β, ⨆ (_ : ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α), pdWeightSpace I hT.isTorus β) :
    ∃ s ∈ leviWeyl k I (dynamicLeviIdeal k A cα), s • α = -α := by
  obtain ⟨s₀, hs₀, hs₀1⟩ := exists_ne_one_mem_leviWeyl I hred hT α hα cα hcα hroot hLie
  obtain ⟨s, hs1, _, hsα, hfix, _, _⟩ := exists_weyl_reflection I hred hT α hα
  have _ : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
  have _ : FaithfulSMul (WeylGroup k I) (CocharLattice k I) :=
    faithfulSMul_weylGroup_cocharLattice I hT.isTorus
  let ev : CocharLattice k I →+ ℤ :=
    { toFun := fun y => y α, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have htf : ∀ (n : ℕ) (y : CocharLattice k I), n ≠ 0 → n • y = 0 → y = 0 := by
    intro n y hn h
    ext x
    have h1 : n • y x = 0 := DFunLike.congr_fun h x
    rw [nsmul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hn)
  let S : Subgroup (WeylGroup k I) :=
    ⨅ y : {y : CocharLattice k I // ev y = 0}, MulAction.stabilizer (WeylGroup k I) y.1
  have hS : ∀ w ∈ S, ∀ y : CocharLattice k I, ev y = 0 → w • y = y := fun w hw y hy =>
    MulAction.mem_stabilizer_iff.mp (Subgroup.mem_iInf.mp hw ⟨y, hy⟩)
  have hsS : s ∈ S := Subgroup.mem_iInf.mpr fun y =>
    MulAction.mem_stabilizer_iff.mpr (hfix y.1 y.2)
  have hs₀S : s₀ ∈ S := Subgroup.mem_iInf.mpr fun y =>
    MulAction.mem_stabilizer_iff.mpr
      (smul_eq_self_of_mem_leviWeyl I hT.isTorus α cα hcα hroot hs₀ y.1 y.2)
  rcases eq_one_or_eq_one_or_eq_of_fix_ker ev htf S hS hsS hs₀S with h | h | h
  · exact absurd h hs1
  · exact absurd h hs₀1
  · exact ⟨s, h ▸ hs₀, hsα⟩

/-- For a root `α`, `cα` as in `exists_cochar_forall_rootSet_eq_zero_iff` and
`w ∈ W(L_G(cα), T)`: `x - w • x ∈ ℤ α` for all `x ∈ X(T)`. -/
theorem exists_sub_smul_eq_zsmul_of_mem_leviWeyl
    (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
    (α : CharLattice k I) (hα : α ∈ rootSet I hT.isTorus)
    (cα : Cocharacter k (Spec[k] A)) (hcα : CocharFactorsThrough I cα)
    (hLie : pointDerivationKill (k := k) (dynamicLeviIdeal k A cα) =
      ⨆ β, ⨆ (_ : ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α), pdWeightSpace I hT.isTorus β)
    {w : WeylGroup k I} (hw : w ∈ leviWeyl k I (dynamicLeviIdeal k A cα))
    (x : CharLattice k I) : ∃ j : ℤ, x - w • x = j • α := by
  have hJ_dom : IsDomain (A ⧸ dynamicLeviIdeal k A cα) := (isReductive_dynamicLevi hred cα).1
  have hJI : dynamicLeviIdeal k A cα ≤ I :=
    dynamicLeviIdeal_le_of_cocharFactorsThrough hT.toIsTorusIdeal hcα
  obtain ⟨M, _, π, hπ⟩ := exists_addMonoidHom_eq_zero_iff_mem_zmultiples α
  have hC : ∀ ψ : M, ψ ≠ 0 → ∀ a : A,
      diagConjCoeff (kerCharHom I hT.isTorus π) ψ a ∈ dynamicLeviIdeal k A cα :=
    fun ψ hψ a => diagConjCoeff_kerCharHom_mem I hT.isTorus π (dynamicLeviIdeal k A cα) hJI
      (fun D hD χ hχ => torusWeightProj_eq_zero_of_notMem_zmultiples I hred hT hα
        (dynamicLeviIdeal k A cα) hLie hD (fun hmem => hχ ((hπ χ).mpr hmem))) hψ a
  obtain ⟨n, hn, rfl⟩ := hw
  have hnJ : n.1 ∈ killSubgroup (k := k) (dynamicLeviIdeal k A cα) :=
    Subgroup.mem_subgroupOf.mp hn
  have h := map_inv_smul_eq_of_diagConjCoeff_kerCharHom_mem I hT.isTorus π
    (dynamicLeviIdeal k A cα) hC n hnJ ((QuotientGroup.mk n : WeylGroup k I) • x)
  rw [inv_smul_smul] at h
  have h0 : π (x - (QuotientGroup.mk n : WeylGroup k I) • x) = 0 := by
    rw [map_sub, h, sub_self]
  obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.mp ((hπ _).mp h0)
  exact ⟨j, hj.symm⟩

/-- **Every root has a reflection in the Weyl group.** Let `G = Spec A` be a connected reductive
group over the algebraically closed field `k` and `T = Spec (A ⧸ I)` a maximal torus. For every
root `α` there are `s ∈ W(G, T)` and an additive `a : X(T) → ℤ` with `a(α) = 2` and
`s • x = x - a(x) α` for all `x ∈ X(T)`. -/
theorem hasReflections
    {k : Type u} [Field k] [IsAlgClosed k]
    {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k (Spec[k] A))
    (hT : IsMaxTorusIdeal k A I) : HasReflections I hT.isTorus := by
  intro α hα
  obtain ⟨cα, hcα, _, hroot, hLie⟩ := exists_cochar_forall_rootSet_eq_zero_iff I hT.isTorus α
  obtain ⟨s, hs, hsα⟩ := exists_mem_leviWeyl_smul_eq_neg I hred hT α hα cα hcα
    (fun β hβ h => (hroot β hβ).mp h) hLie
  exact ⟨s, exists_coroot_of_forall_sub_smul_eq_zsmul I hT.isTorus hα.1 s hsα fun x =>
    exists_sub_smul_eq_zsmul_of_mem_leviWeyl I hred hT α hα cα hcα hLie hs x⟩

/-- The reflection datum of a connected reductive group `G` with maximal torus `T`: the Weyl
group `W(G, T)` acting on `X(T)`, the roots of `G` with respect to `T`, and for each root a
reflection in `W(G, T)` and a coroot, chosen using `hasReflections`. -/
noncomputable abbrev weylRootDatum (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I) :
    ReflectionParabolic.LatticeReflectionDatum (WeylGroup k I) (CharLattice k I) :=
  rootDatum I hred hT (hasReflections I hred hT)

end Reflections

end GroupScheme
end AlgebraicGeometry
