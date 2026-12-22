import AlgGroups.Structure.Luna
import AlgGroups.Structure.Radical

/-!
# Levi subgroups and maximal tori

Throughout, `k` is an algebraically closed field and `G = Spec A` for a commutative Hopf algebra
`A` over `k`; closed subgroups are given by Hopf ideals. A *Levi subgroup* of `G` is a subgroup
`L_G(c) = Spec (A ⧸ dynamicLeviIdeal k A c)` for a cocharacter `c` of `G`.

## Main definitions

* `IsTorusIdeal k A I`, `IsMaxTorusIdeal k A I`: `Spec (A ⧸ I)` is a torus, respectively a
  maximal torus, of `G` (`isMaxTorusIdeal_iff`, `isMaxTorusIdeal_iff_isMaximalTorus` compare
  with the unbundled and the closed subgroup scheme forms).
* `IsLeviIdeal k A I`: `I = dynamicLeviIdeal k A c` for some cocharacter `c`.
* `CocharFactorsThrough I c`: the cocharacter `c` of `G` factors through `Spec (A ⧸ I)`.
* `normalizerPoints k I`, `centralizerPoints k I`, `WeylGroup k I`: `N_G(T)(k)`, `C_G(T)(k)` and
  `W(G, T) = N_G(T)(k) / C_G(T)(k)` for `T = Spec (A ⧸ I)`.
* `CharLattice k I`, `CocharLattice k I`: the lattices `X(T)` (group-like elements of `A ⧸ I`,
  written additively) and `Y(T) = Hom(X(T), ℤ)`, with their `WeylGroup k I`-actions;
  `cocharLatticeOf I c hc` is the class in `Y(T)` of a cocharacter `c` factoring through `T`.
* `leviWeyl k I J`: the image in `W(G, T)` of `N_G(T)(k) ∩ H(k)`, `H = Spec (A ⧸ J)`.

## Main results

* `exists_isMaxTorusIdeal_dynamicLeviIdeal_le`, `IsMaxTorusIdeal.comap_levi`: every Levi
  subgroup of a connected group contains a maximal torus of the group; every maximal torus of
  the Levi subgroup is a maximal torus of the group.
* `cocharFactorsThrough_of_dynamicLeviIdeal_le`: if `L_G(c)` contains the maximal torus `T`, then
  `c` factors through `T`.
* `finite_weylGroup`, `faithfulSMul_weylGroup_cocharLattice`: `W(G, T)` is finite and acts
  faithfully on `Y(T)`.
* `cocharLatticeOf_injective`, `exists_cocharLatticeOf_eq`: `Y(T)` is the set of cocharacters of
  `G` factoring through `T`.
* `leviWeyl_dynamicLeviIdeal_eq_stabilizer`, `leviWeyl_eq_stabilizer_of_le`: `W_L` is the
  stabiliser of `c` in `W(G, T)`, for `L = L_G(c)`.
* `centralizerPoints_eq_killSubgroup_of_isReductive`: `C_G(T)(k) = T(k)` for `G` reductive.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### General lemmas on Hopf ideals and `k`-points -/

section Helpers

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- If `A ⧸ J` is reduced and every `k`-point of `Spec (A ⧸ J)` lies in `Spec (A ⧸ I)`, then
`I ≤ J`. -/
lemma le_of_forall_killsIdeal [Algebra.FiniteType k A] (I J : Ideal A)
    [_root_.IsReduced (A ⧸ J)]
    (h : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A J g → KillsIdeal k A I g) : I ≤ J := by
  intro a ha
  have _ : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  have hnil : IsNilpotent (Ideal.Quotient.mk J a) :=
    isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => by
      let s : WithConv (A →ₐ[k] k) := WithConv.toConv (φ.comp (Ideal.Quotient.mkₐ k J))
      have hs : KillsIdeal k A J s := fun u hu => by
        change φ (Ideal.Quotient.mk J u) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hu, map_zero]
      exact h s hs a ha
  exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero

omit [IsAlgClosed k] in
/-- A surjective bialgebra homomorphism `φ : A → B` with kernel `I` induces a bialgebra
isomorphism `A ⧸ I ≃ B`. -/
noncomputable def quotBialgEquivOfSurjective {B : Type u} [CommRing B] [HopfAlgebra k B]
    (I : Ideal A) [I.IsHopfIdeal k] (φ : A →ₐc[k] B) (hφ : Function.Surjective φ)
    (hker : ∀ a, φ a = 0 ↔ a ∈ I) : (A ⧸ I) ≃ₐc[k] B :=
  let e : (A ⧸ I) ≃ₐ[k] B :=
    AlgEquiv.ofBijective (Ideal.Quotient.liftₐ I φ.toAlgHom fun a ha => (hker a).mpr ha)
      ⟨by
        intro x y hxy
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        apply Ideal.Quotient.eq.mpr
        apply (hker _).mp
        rw [map_sub, sub_eq_zero]
        exact hxy,
       fun b => by
        obtain ⟨a, rfl⟩ := hφ b
        exact ⟨Ideal.Quotient.mk I a, rfl⟩⟩
  { __ := e
    map_smul' := map_smul e
    counit_comp := by
      apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      change Coalgebra.counit (R := k) (φ a) = Coalgebra.counit (R := k) (Ideal.Quotient.mk I a)
      rw [Bialgebra.Quotient.counit_mk]; exact LinearMap.congr_fun φ.counit_comp a
    map_comp_comul := by
      apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      simp only [LinearMap.comp_apply]
      change TensorProduct.map e.toLinearMap e.toLinearMap
          (Coalgebra.comul (R := k) (Ideal.Quotient.mk I a)) = Coalgebra.comul (R := k) (φ a)
      rw [Bialgebra.Quotient.comul_mk]
      have hc : TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k I).toLinearMap
            (Ideal.Quotient.mkₐ k I).toLinearMap =
          TensorProduct.map φ.toLinearMap φ.toLinearMap := by
        apply TensorProduct.ext'; intro x y; rfl
      change (TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k I).toLinearMap
            (Ideal.Quotient.mkₐ k I).toLinearMap) (Coalgebra.comul (R := k) a) = _
      rw [hc]
      exact LinearMap.congr_fun φ.map_comp_comul a }

omit [IsAlgClosed k] in
@[simp]
lemma quotBialgEquivOfSurjective_mk {B : Type u} [CommRing B] [HopfAlgebra k B]
    (I : Ideal A) [I.IsHopfIdeal k] (φ : A →ₐc[k] B) (hφ : Function.Surjective φ)
    (hker : ∀ a, φ a = 0 ↔ a ∈ I) (a : A) :
    quotBialgEquivOfSurjective I φ hφ hker (Ideal.Quotient.mk I a) = φ a := rfl

omit [IsAlgClosed k] in
/-- The image in `A ⧸ I` of a Hopf ideal of `A` is a Hopf ideal. -/
lemma isHopfIdeal_map_mk (I J : Ideal A) [I.IsHopfIdeal k] [J.IsHopfIdeal k] :
    (J.map (Ideal.Quotient.mk I)).IsHopfIdeal k := by
  let K : Ideal (A ⧸ I) := J.map (Ideal.Quotient.mk I)
  let ψ : (A ⧸ J) →ₐ[k] ((A ⧸ I) ⧸ K) :=
    Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ k K).comp (Ideal.Quotient.mkₐ k I)) fun a ha =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  refine { counit_eq_zero := fun y hy => ?_, map_mkQ_comul_eq_zero := fun y hy => ?_,
           antipode_mem := fun y hy => ?_ }
  · change y ∈ Ideal.map (Ideal.Quotient.mk I) J at hy
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    rw [Bialgebra.Quotient.counit_mk]
    exact Submodule.IsCoideal.counit_eq_zero (I := J.restrictScalars k) ha
  · change y ∈ Ideal.map (Ideal.Quotient.mk I) J at hy
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    change TensorProduct.map (Ideal.Quotient.mkₐ k K).toLinearMap
      (Ideal.Quotient.mkₐ k K).toLinearMap
      (Coalgebra.comul (R := k) (Ideal.Quotient.mk I a)) = 0
    rw [Bialgebra.Quotient.comul_mk]
    have h1 : TensorProduct.map (Ideal.Quotient.mkₐ k J).toLinearMap
        (Ideal.Quotient.mkₐ k J).toLinearMap (Coalgebra.comul (R := k) a) = 0 :=
      Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := J.restrictScalars k) ha
    have hcomp : TensorProduct.map (Ideal.Quotient.mkₐ k K).toLinearMap
          (Ideal.Quotient.mkₐ k K).toLinearMap ∘ₗ
        TensorProduct.map (Ideal.Quotient.mkₐ k I).toLinearMap
          (Ideal.Quotient.mkₐ k I).toLinearMap =
        TensorProduct.map ψ.toLinearMap ψ.toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k J).toLinearMap
            (Ideal.Quotient.mkₐ k J).toLinearMap := by
      apply TensorProduct.ext'; intro x y; rfl
    change (TensorProduct.map (Ideal.Quotient.mkₐ k K).toLinearMap
          (Ideal.Quotient.mkₐ k K).toLinearMap ∘ₗ
        TensorProduct.map (Ideal.Quotient.mkₐ k I).toLinearMap
          (Ideal.Quotient.mkₐ k I).toLinearMap) (Coalgebra.comul (R := k) a) = 0
    rw [hcomp, LinearMap.comp_apply, h1, map_zero]
  · change y ∈ Ideal.map (Ideal.Quotient.mk I) J at hy
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    rw [HopfAlgebra.Quotient.antipode_mk]
    exact Ideal.mem_map_of_mem _ (Ideal.IsHopfIdeal.antipode_mem (R := k) ha)

omit [IsAlgClosed k] in
/-- `A ⧸ comap mk K ≃ (A ⧸ I) ⧸ K` as bialgebras, for a Hopf ideal `K` of `A ⧸ I`. -/
noncomputable def quotComapBialgEquiv (I : Ideal A) [I.IsHopfIdeal k] (K : Ideal (A ⧸ I))
    [K.IsHopfIdeal k] :
    haveI := isHopfIdeal_comap_mk (k := k) I K
    (A ⧸ Ideal.comap (Ideal.Quotient.mk I) K) ≃ₐc[k] ((A ⧸ I) ⧸ K) :=
  haveI := isHopfIdeal_comap_mk (k := k) I K
  quotBialgEquivOfSurjective _
    ((Bialgebra.Quotient.mkBialgHom (R := k) K).comp (Bialgebra.Quotient.mkBialgHom (R := k) I))
    (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
    (fun _ => Ideal.Quotient.eq_zero_iff_mem)

omit [IsAlgClosed k] in
lemma comap_map_mk_of_le {I J : Ideal A} (h : I ≤ J) :
    Ideal.comap (Ideal.Quotient.mk I) (J.map (Ideal.Quotient.mk I)) = J := by
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker]
  exact sup_eq_left.mpr h

/-- Semisimplicity of a `k`-point is reflected by pullback along a surjective bialgebra map. -/
lemma isSemisimplePoint_of_kPointsPullHom {B : Type u} [CommRing B] [HopfAlgebra k B]
    (f : B →ₐc[k] A) (hf : Function.Surjective f) {y : WithConv (A →ₐ[k] k)}
    (h : IsSemisimplePoint (kPointsPullHom (k := k) f y)) : IsSemisimplePoint y := by
  have hmap := (jordan_map_bialgHom f y).1
  have heq : kPointsPullHom (k := k) f y = kPointsPullHom (k := k) f (jordanSemisimple y) :=
    Eq.trans h hmap
  change y = jordanSemisimple y
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
  obtain ⟨b, rfl⟩ := hf z
  exact AlgHom.congr_fun (congrArg WithConv.ofConv heq) b

/-- `Spec B` is a torus iff `B` is isomorphic as a bialgebra to a group algebra `k[ℤ^r]`. -/
lemma isTorus_iff_exists_bialgEquiv {B : Type u} [CommRing B] [HopfAlgebra k B] :
    IsTorus k ((Spec ↧B).asOver (Spec ↧k)) ↔
      ∃ r : ℕ, Nonempty (B ≃ₐc[k] DiagHopf k (DiagM.{u} r)) :=
  ⟨exists_bialgEquiv_diagHopf_of_isTorus, fun ⟨_, ⟨e⟩⟩ =>
    (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM e)⟩

/-- Being a torus is invariant under bialgebra isomorphism. -/
lemma isTorus_of_bialgEquiv {B B' : Type u} [CommRing B] [HopfAlgebra k B] [CommRing B']
    [HopfAlgebra k B'] (e : B ≃ₐc[k] B') (h : IsTorus k ((Spec ↧B').asOver (Spec ↧k))) :
    IsTorus k ((Spec ↧B).asOver (Spec ↧k)) := by
  obtain ⟨r, ⟨e'⟩⟩ := isTorus_iff_exists_bialgEquiv.mp h
  exact isTorus_iff_exists_bialgEquiv.mpr ⟨r, ⟨e.trans e'⟩⟩

omit [IsAlgClosed k] in
/-- The `T`-points of a diagonalisable group commute. -/
lemma mul_comm_of_bialgEquiv_diagHopf {B M T : Type u} [CommRing B] [HopfAlgebra k B]
    [AddCommGroup M] [CommRing T] [Algebra k T] (e : B ≃ₐc[k] DiagHopf k M)
    (x y : WithConv (B →ₐ[k] T)) : x * y = y * x := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
  rw [← e.symm_apply_apply z]; generalize e z = f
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
    have hcom : Coalgebra.comul (R := k) (e.symm (AddMonoidAlgebra.single v r)) =
        r • (e.symm (AddMonoidAlgebra.single v (1 : k)) ⊗ₜ[k]
          e.symm (AddMonoidAlgebra.single v (1 : k))) := by
      have h1 := LinearMap.congr_fun e.symm.toBialgHom.map_comp_comul (AddMonoidAlgebra.single v r)
      simp only [LinearMap.comp_apply] at h1
      change TensorProduct.map e.symm.toBialgHom.toLinearMap e.symm.toBialgHom.toLinearMap
        (Coalgebra.comul (R := k) (AddMonoidAlgebra.single v r)) =
        Coalgebra.comul (R := k) (e.symm (AddMonoidAlgebra.single v r)) at h1
      rw [← h1, hcom_f, map_smul, TensorProduct.map_tmul]; rfl
    change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x.ofConv y.ofConv)
      (Coalgebra.comul (R := k) (e.symm (AddMonoidAlgebra.single v r)))) =
      (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map y.ofConv x.ofConv)
      (Coalgebra.comul (R := k) (e.symm (AddMonoidAlgebra.single v r))))
    rw [hcom, map_smul, map_smul, map_smul, map_smul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
      Algebra.TensorProduct.lmul'_apply_tmul, mul_comm]

/-- The `k`-points of a torus `Spec (A ⧸ I)` of `G` commute. -/
lemma mul_comm_of_killsIdeal_isTorus (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) {x y : WithConv (A →ₐ[k] k)}
    (hx : KillsIdeal k A I x) (hy : KillsIdeal k A I y) : x * y = y * x := by
  obtain ⟨r, ⟨e⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT
  obtain ⟨x', rfl⟩ := exists_kPointsPullHom_mk_eq I hx
  obtain ⟨y', rfl⟩ := exists_kPointsPullHom_mk_eq I hy
  rw [← map_mul, ← map_mul, mul_comm_of_bialgEquiv_diagHopf e x' y']

end Helpers

/-! ### Torus ideals and maximal torus ideals -/

section TorusIdeals

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

variable (k A) in
/-- `I` is a Hopf ideal of `A` with `A ⧸ I` a domain and `Spec (A ⧸ I)` a torus. -/
structure IsTorusIdeal (I : Ideal A) : Prop where
  isHopfIdeal : I.IsHopfIdeal k
  isDomain : IsDomain (A ⧸ I)
  isTorus : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))

variable (k A) in
/-- `Spec (A ⧸ I)` is a maximal torus of `Spec A`: `I` is a torus ideal, and it is minimal among
torus ideals. -/
structure IsMaxTorusIdeal (I : Ideal A) : Prop extends IsTorusIdeal k A I where
  eq_of_le : ∀ J : Ideal A, IsTorusIdeal k A J → J ≤ I → J = I

omit [IsAlgClosed k] in
/-- `IsMaxTorusIdeal` in terms of the unbundled hypotheses used elsewhere in the library. -/
lemma isMaxTorusIdeal_iff (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] :
    IsMaxTorusIdeal k A I ↔
      IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)) ∧
      ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
        IsTorus k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) → J ≤ I → J = I :=
  ⟨fun h => ⟨h.isTorus, fun J _ _ hJ hle => h.eq_of_le J ⟨inferInstance, inferInstance, hJ⟩ hle⟩,
    fun ⟨hT, hmax⟩ => ⟨⟨inferInstance, inferInstance, hT⟩, fun J hJ hle => by
      obtain ⟨_, _, hJT⟩ := hJ
      exact hmax J hJT hle⟩⟩

omit [IsAlgClosed k] in
/-- The maximality clause of `IsMaxTorusIdeal`, in unbundled form. -/
lemma IsMaxTorusIdeal.forall_eq {I : Ideal A} (h : IsMaxTorusIdeal k A I) :
    ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
      IsTorus k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) → J ≤ I → J = I :=
  fun J _ _ hJ hle => h.eq_of_le J ⟨inferInstance, inferInstance, hJ⟩ hle

/-- The preimage in `A` of a torus ideal of `A ⧸ I` is a torus ideal. -/
lemma IsTorusIdeal.comap_mk (I : Ideal A) [I.IsHopfIdeal k] {K : Ideal (A ⧸ I)}
    (hK : IsTorusIdeal k (A ⧸ I) K) :
    IsTorusIdeal k A (K.comap (Ideal.Quotient.mk I)) := by
  obtain ⟨_, _, hT⟩ := hK
  have _ := isHopfIdeal_comap_mk (k := k) I K
  let e := quotComapBialgEquiv (k := k) I K
  exact ⟨inferInstance, Function.Injective.isDomain e.toAlgEquiv.toRingEquiv.toRingHom e.injective,
    isTorus_of_bialgEquiv e hT⟩

/-- The image in `A ⧸ I` of a torus ideal `J ≥ I` of `A` is a torus ideal. -/
lemma IsTorusIdeal.map_mk (I : Ideal A) [I.IsHopfIdeal k] {J : Ideal A}
    (hJ : IsTorusIdeal k A J) (hle : I ≤ J) :
    IsTorusIdeal k (A ⧸ I) (J.map (Ideal.Quotient.mk I)) := by
  obtain ⟨_, _, hT⟩ := hJ
  have _ := isHopfIdeal_map_mk (k := k) I J
  let e : (A ⧸ J) ≃ₐc[k] ((A ⧸ I) ⧸ J.map (Ideal.Quotient.mk I)) :=
    quotBialgEquivOfSurjective J
      ((Bialgebra.Quotient.mkBialgHom (R := k) (J.map (Ideal.Quotient.mk I))).comp
        (Bialgebra.Quotient.mkBialgHom (R := k) I))
      (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
      (fun a => Ideal.Quotient.eq_zero_iff_mem.trans (by
        change a ∈ Ideal.comap (Ideal.Quotient.mk I) (J.map (Ideal.Quotient.mk I)) ↔ a ∈ J
        rw [comap_map_mk_of_le hle]))
  exact ⟨inferInstance,
    Function.Injective.isDomain e.symm.toAlgEquiv.toRingEquiv.toRingHom e.symm.injective,
    isTorus_of_bialgEquiv e.symm hT⟩

/-- A maximal torus of `G` contained in the closed subgroup `H = Spec (A ⧸ I)` is a maximal torus
of `H`. -/
lemma IsMaxTorusIdeal.map_mk (I : Ideal A) [I.IsHopfIdeal k] {J : Ideal A}
    (hJ : IsMaxTorusIdeal k A J) (hle : I ≤ J) :
    IsMaxTorusIdeal k (A ⧸ I) (J.map (Ideal.Quotient.mk I)) := by
  refine ⟨hJ.toIsTorusIdeal.map_mk I hle, fun K hK hKle => ?_⟩
  have h1 : K.comap (Ideal.Quotient.mk I) ≤ J := by
    rw [← comap_map_mk_of_le hle]
    exact Ideal.comap_mono hKle
  have h2 := hJ.eq_of_le _ (hK.comap_mk I) h1
  rw [← h2, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

/-- Every connected group has a maximal torus. -/
lemma exists_isMaxTorusIdeal (B : Type u) [CommRing B] [IsDomain B] [HopfAlgebra k B]
    [Algebra.FiniteType k B] : ∃ K : Ideal B, IsMaxTorusIdeal k B K := by
  obtain ⟨K, hH, hD, hT, _, hmax⟩ :=
    exists_maximalTorus_mem_of_isSemisimple (k := k) (A := B) 1 isSemisimplePoint_one
  exact ⟨K, (isMaxTorusIdeal_iff K).mpr ⟨hT, hmax⟩⟩

/-- In a connected group, every central semisimple element lies in every maximal torus. -/
private lemma killsIdeal_of_central_isSemisimple [IsDomain A] [Algebra.FiniteType k A]
    (s : WithConv (A →ₐ[k] k)) (hs : IsSemisimplePoint s)
    (hcent : ∀ x : WithConv (A →ₐ[k] k), s * x = x * s)
    {I_T : Ideal A} (hT : IsMaxTorusIdeal k A I_T) :
    KillsIdeal k A I_T s := by
  have hH := hT.isHopfIdeal
  have hD := hT.isDomain
  exact mem_maximalTorus_of_central_isSemisimple s hs hcent I_T hT.isTorus hT.forall_eq

end TorusIdeals

/-! ### Levi subgroups and maximal tori -/

section Levi

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

variable (k A) in
/-- `I` cuts out a Levi subgroup `L_G(c)` of `G = Spec A`, for some cocharacter `c` of `G`. -/
def IsLeviIdeal (I : Ideal A) : Prop :=
  ∃ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)), I = dynamicLeviIdeal k A c

/-- The cocharacter `c` of `G = Spec A` factors through the closed subscheme `Spec (A ⧸ I)`. -/
def CocharFactorsThrough (I : Ideal A) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) : Prop :=
  ∀ a ∈ I, cocharAlg k c a = 0

omit [IsAlgClosed k] in
lemma convPost_laurentEvalT_laurentConst {T : Type u} [CommRing T] [Algebra k T] (lam : kˣ)
    (g : WithConv (A →ₐ[k] T)) :
    convPost k A (laurentEvalT (k := k) T lam) (convPost k A (laurentConst k T) g) = g := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
  rw [convPost_ofConv_apply, convPost_ofConv_apply]
  change laurentEvalT (k := k) T lam (AddMonoidAlgebra.single (0 : ℤ) (g.ofConv x)) = g.ofConv x
  rw [laurentEvalT_single, zpow_zero, one_smul]

omit [IsAlgClosed k] in
/-- Evaluating the orbit map of `c` at `t = lam` gives conjugation by `c(lam)`. -/
lemma convPost_laurentEvalT_orbitHom (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (lam : kˣ)
    (g : WithConv (A →ₐ[k] k)) :
    convPost k A (laurentEvalT (k := k) k lam) (orbitHom k k c g) =
      cocharEval (k := k) c lam * g * (cocharEval (k := k) c lam)⁻¹ := by
  have h1 : convPost k A (laurentEvalT (k := k) k lam) (cocharT k k c) =
      cocharEval (k := k) c lam := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
    rw [convPost_ofConv_apply]
    change laurentEvalT (k := k) k lam (laurentMap k (Algebra.ofId k k) (cocharAlg k c x)) =
      laurentEvalT (k := k) k lam (cocharAlg k c x)
    generalize cocharAlg k c x = f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single n r =>
      change laurentEvalT (k := k) k lam
        (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k k) (AddMonoidAlgebra.single n r)) = _
      rw [AddMonoidAlgebra.mapAlgHom_single]; rfl
  change convPost k A (laurentEvalT (k := k) k lam)
    (cocharT k k c * convPost k A (laurentConst k k) g * (cocharT k k c)⁻¹) = _
  rw [map_mul, map_mul, map_inv, h1, convPost_laurentEvalT_laurentConst]

/-- A `k`-point of `G` lies in `L_G(c)` iff it commutes with `c(lam)` for all `lam ∈ kˣ`. -/
theorem killsIdeal_dynamicLeviIdeal_iff_commute (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (g : WithConv (A →ₐ[k] k)) :
    KillsIdeal k A (dynamicLeviIdeal k A c) g ↔
      ∀ lam : kˣ, cocharEval (k := k) c lam * g = g * cocharEval (k := k) c lam := by
  rw [killsIdeal_levi_iff]
  constructor
  · intro hg lam
    have h1 : orbitHom k k c g = convPost k A (laurentConst k k) g := hg
    have h2 := convPost_laurentEvalT_orbitHom c lam g
    rw [h1, convPost_laurentEvalT_laurentConst] at h2
    exact (eq_mul_inv_iff_mul_eq.mp h2).symm
  · intro hcomm
    rw [mem_leviSubgroup_iff]
    intro a n hn
    obtain ⟨lam, hlam⟩ := exists_unit_avoiding_finset_zpow (k := k) {n}
    have h1 := cocharEval_conj_dynCoeff (k := k) (T := k) c lam n a g
    have hid : convPost k A (Algebra.ofId k k) (cocharEval (k := k) c lam) =
        cocharEval (k := k) c lam := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
      rw [convPost_ofConv_apply]; rfl
    rw [hid, hcomm lam, mul_inv_cancel_right, smul_eq_mul] at h1
    have h2 : (1 - (lam : k) ^ n) * g.ofConv (dynCoeff k c n a) = 0 := by
      rw [sub_mul, one_mul, ← h1, sub_self]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd (sub_eq_zero.mp h3).symm (hlam n (Finset.mem_singleton_self n) hn)
    · exact h3

omit [IsAlgClosed k] in
lemma cocharEval_apply (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (lam : kˣ) (a : A) :
    (cocharEval (k := k) c lam).ofConv a = laurentEvalT (k := k) k lam (cocharAlg k c a) := rfl

/-- A Laurent polynomial over `k` vanishing at every `lam ∈ kˣ` is zero. -/
lemma eq_zero_of_forall_laurentEvalT_eq_zero (f : GmHopf k)
    (h : ∀ lam : kˣ, laurentEvalT (k := k) k lam f = 0) : f = 0 := by
  have _ : Infinite k := infinite_of_isAlgClosed (k := k)
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow f
  have hev : ∀ lam : kˣ, p.eval (lam : k) = 0 := by
    intro lam
    have h1 : (laurentEvalT (k := k) k lam).comp (Polynomial.toLaurentAlg (R := k)) =
        Polynomial.aeval (lam : k) := by
      apply Polynomial.algHom_ext
      rw [AlgHom.comp_apply, Polynomial.aeval_X]
      change laurentEvalT (k := k) k lam (Polynomial.toLaurent Polynomial.X) = _
      rw [Polynomial.toLaurent_X]
      change laurentEvalT (k := k) k lam (AddMonoidAlgebra.single (1 : ℤ) (1 : k)) = _
      rw [laurentEvalT_single, zpow_one, smul_eq_mul, mul_one]
    have h2 := AlgHom.congr_fun h1 p
    rw [AlgHom.comp_apply] at h2
    change laurentEvalT (k := k) k lam (Polynomial.toLaurent p) = _ at h2
    rw [hp, map_mul, h lam, zero_mul] at h2
    rw [← Polynomial.coe_aeval_eq_eval]; exact h2.symm
  have hp0 : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := {(0 : k)}ᶜ) ?_ (Set.finite_singleton 0).infinite_compl
    intro x hx
    exact hev (Units.mk0 x hx)
  rw [hp0, map_zero] at hp
  have hf : f = f * LaurentPolynomial.T (n : ℤ) * LaurentPolynomial.T (-(n : ℤ)) := by
    rw [mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
  rw [hf, ← hp, zero_mul]

/-- `c` factors through `Spec (A ⧸ I)` iff `c(lam)` lies in `Spec (A ⧸ I)` for all `lam ∈ kˣ`. -/
lemma cocharFactorsThrough_iff_forall_cocharEval (I : Ideal A)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    CocharFactorsThrough I c ↔ ∀ lam : kˣ, KillsIdeal k A I (cocharEval (k := k) c lam) := by
  constructor
  · intro h lam a ha
    rw [cocharEval_apply, h a ha, map_zero]
  · intro h a ha
    exact eq_zero_of_forall_laurentEvalT_eq_zero _ fun lam => h lam a ha

/-- If the cocharacter `c` factors through the torus `T = Spec (A ⧸ I)`, then `T ≤ L_G(c)`. -/
theorem dynamicLeviIdeal_le_of_cocharFactorsThrough [Algebra.FiniteType k A] {I : Ideal A}
    (hI : IsTorusIdeal k A I) {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (hc : CocharFactorsThrough I c) : dynamicLeviIdeal k A c ≤ I := by
  obtain ⟨_, _, hT⟩ := hI
  refine le_of_forall_killsIdeal (k := k) _ I fun g hg => ?_
  exact (killsIdeal_dynamicLeviIdeal_iff_commute c g).mpr fun lam =>
    mul_comm_of_killsIdeal_isTorus I hT
      ((cocharFactorsThrough_iff_forall_cocharEval I c).mp hc lam) hg

/-- For a connected group `G` and a maximal torus `K` of `L = L_G(c)`, the point `c(lam)` lies in
(the image in `G` of) `K`. -/
lemma killsIdeal_cocharEval_of_isMaxTorusIdeal_levi [IsDomain A] [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    {K : Ideal (A ⧸ dynamicLeviIdeal k A c)}
    (hK : IsMaxTorusIdeal k (A ⧸ dynamicLeviIdeal k A c) K) (lam : kˣ) :
    KillsIdeal k A (K.comap (Ideal.Quotient.mk (dynamicLeviIdeal k A c)))
      (cocharEval (k := k) c lam) := by
  have _ : IsDomain (A ⧸ dynamicLeviIdeal k A c) := isDomain_dynamicLevi c
  have _ : Algebra.FiniteType k (A ⧸ dynamicLeviIdeal k A c) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have hsL : KillsIdeal k A (dynamicLeviIdeal k A c) (cocharEval (k := k) c lam) :=
    (killsIdeal_levi_iff k _).mpr (mem_leviSubgroup_cocharEval c lam)
  obtain ⟨s', hs'⟩ := exists_kPointsPullHom_mk_eq _ hsL
  have hs'_ss : IsSemisimplePoint s' :=
    isSemisimplePoint_of_kPointsPullHom
      (Bialgebra.Quotient.mkBialgHom (R := k) (dynamicLeviIdeal k A c))
      Ideal.Quotient.mk_surjective (hs' ▸ isSemisimplePoint_cocharEval c lam)
  have hs'_cent : ∀ x : WithConv ((A ⧸ dynamicLeviIdeal k A c) →ₐ[k] k), s' * x = x * s' := by
    intro x
    apply kPointsPullHom_mk_injective (dynamicLeviIdeal k A c)
    rw [map_mul, map_mul, hs']
    exact (killsIdeal_dynamicLeviIdeal_iff_commute c _).mp (killsIdeal_kPointsPullHom_mk _ x) lam
  have h := killsIdeal_of_central_isSemisimple s' hs'_ss hs'_cent hK
  intro a ha
  rw [← hs']
  exact h (Ideal.Quotient.mk _ a) ha

/-- **Maximal tori of a Levi subgroup are maximal tori of the group**: for a connected group
`G = Spec A`, a cocharacter `c` and a maximal torus `K` of `L_G(c)`, the image of `K` in `G` is a
maximal torus of `G`. -/
theorem IsMaxTorusIdeal.comap_levi [IsDomain A] [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    {K : Ideal (A ⧸ dynamicLeviIdeal k A c)}
    (hK : IsMaxTorusIdeal k (A ⧸ dynamicLeviIdeal k A c) K) :
    IsMaxTorusIdeal k A (K.comap (Ideal.Quotient.mk (dynamicLeviIdeal k A c))) := by
  refine ⟨hK.toIsTorusIdeal.comap_mk _, fun J hJ hle => ?_⟩
  have hc : ∀ lam : kˣ, KillsIdeal k A J (cocharEval (k := k) c lam) := fun lam a ha =>
    killsIdeal_cocharEval_of_isMaxTorusIdeal_levi c hK lam a (hle ha)
  have hLJ : dynamicLeviIdeal k A c ≤ J :=
    dynamicLeviIdeal_le_of_cocharFactorsThrough hJ
      ((cocharFactorsThrough_iff_forall_cocharEval J c).mpr hc)
  have h1 := hK.eq_of_le _ (hJ.map_mk _ hLJ) (Ideal.map_le_iff_le_comap.mpr hle)
  rw [← h1, comap_map_mk_of_le hLJ]

/-- **Every Levi subgroup of a connected group contains a maximal torus of the group.** -/
theorem exists_isMaxTorusIdeal_dynamicLeviIdeal_le [IsDomain A] [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    ∃ I_T : Ideal A, IsMaxTorusIdeal k A I_T ∧ dynamicLeviIdeal k A c ≤ I_T := by
  have _ : IsDomain (A ⧸ dynamicLeviIdeal k A c) := isDomain_dynamicLevi c
  have _ : Algebra.FiniteType k (A ⧸ dynamicLeviIdeal k A c) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  obtain ⟨K, hK⟩ := exists_isMaxTorusIdeal (k := k) (A ⧸ dynamicLeviIdeal k A c)
  refine ⟨_, hK.comap_levi c, fun a ha => ?_⟩
  rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  exact K.zero_mem

/-- Every Levi subgroup of a connected group contains a maximal torus of the group. -/
theorem IsLeviIdeal.exists_isMaxTorusIdeal_le [IsDomain A] [Algebra.FiniteType k A] {I : Ideal A}
    (hI : IsLeviIdeal k A I) : ∃ I_T : Ideal A, IsMaxTorusIdeal k A I_T ∧ I ≤ I_T := by
  obtain ⟨c, rfl⟩ := hI
  exact exists_isMaxTorusIdeal_dynamicLeviIdeal_le c

/-- **A cocharacter whose Levi subgroup contains a maximal torus factors through it**: if
`T ≤ L_G(c)` for a maximal torus `T` of the connected group `G`, then `c` factors through `T`. -/
theorem cocharFactorsThrough_of_dynamicLeviIdeal_le [IsDomain A] [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) {I_T : Ideal A}
    (hT : IsMaxTorusIdeal k A I_T) (hle : dynamicLeviIdeal k A c ≤ I_T) :
    CocharFactorsThrough I_T c := by
  rw [cocharFactorsThrough_iff_forall_cocharEval]
  intro lam
  have h := killsIdeal_cocharEval_of_isMaxTorusIdeal_levi c (hT.map_mk _ hle) lam
  rwa [comap_map_mk_of_le hle] at h

/-- For a maximal torus `T` of a connected group `G`: `T ≤ L_G(c)` iff `c` factors through `T`. -/
theorem dynamicLeviIdeal_le_iff_cocharFactorsThrough [IsDomain A] [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) {I_T : Ideal A}
    (hT : IsMaxTorusIdeal k A I_T) :
    dynamicLeviIdeal k A c ≤ I_T ↔ CocharFactorsThrough I_T c :=
  ⟨cocharFactorsThrough_of_dynamicLeviIdeal_le c hT,
    dynamicLeviIdeal_le_of_cocharFactorsThrough hT.toIsTorusIdeal⟩

end Levi

/-! ### The Weyl group `W(G, T) = N_G(T)(k) / C_G(T)(k)` and its action on `X(T)`, `Y(T)` -/

section Weyl

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

omit [IsAlgClosed k] in
/-- A bialgebra homomorphism `φ : A → B` vanishing on the Hopf ideal `I` descends to
`A ⧸ I → B`. -/
noncomputable def quotLiftBialgHom {B : Type u} [CommRing B] [HopfAlgebra k B]
    (I : Ideal A) [I.IsHopfIdeal k] (φ : A →ₐc[k] B) (h : ∀ a ∈ I, φ a = 0) :
    (A ⧸ I) →ₐc[k] B :=
  let f : (A ⧸ I) →ₐ[k] B := Ideal.Quotient.liftₐ I φ.toAlgHom h
  { __ := f
    map_smul' := map_smul f
    counit_comp := by
      apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      change Coalgebra.counit (R := k) (φ a) = Coalgebra.counit (R := k) (Ideal.Quotient.mk I a)
      rw [Bialgebra.Quotient.counit_mk]; exact LinearMap.congr_fun φ.counit_comp a
    map_comp_comul := by
      apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      simp only [LinearMap.comp_apply]
      change TensorProduct.map f.toLinearMap f.toLinearMap
          (Coalgebra.comul (R := k) (Ideal.Quotient.mk I a)) = Coalgebra.comul (R := k) (φ a)
      rw [Bialgebra.Quotient.comul_mk]
      have hc : TensorProduct.map f.toLinearMap f.toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k I).toLinearMap
            (Ideal.Quotient.mkₐ k I).toLinearMap =
          TensorProduct.map φ.toLinearMap φ.toLinearMap := by
        apply TensorProduct.ext'; intro x y; rfl
      change (TensorProduct.map f.toLinearMap f.toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k I).toLinearMap
            (Ideal.Quotient.mkₐ k I).toLinearMap) (Coalgebra.comul (R := k) a) = _
      rw [hc]
      exact LinearMap.congr_fun φ.map_comp_comul a }

omit [IsAlgClosed k] in
@[simp]
lemma quotLiftBialgHom_mk {B : Type u} [CommRing B] [HopfAlgebra k B]
    (I : Ideal A) [I.IsHopfIdeal k] (φ : A →ₐc[k] B) (h : ∀ a ∈ I, φ a = 0) (a : A) :
    quotLiftBialgHom I φ h (Ideal.Quotient.mk I a) = φ a := rfl

omit [IsAlgClosed k] in
/-- The map on group-like elements induced by a bialgebra homomorphism. -/
def groupLikeMap {B B' : Type u} [CommRing B] [HopfAlgebra k B] [CommRing B'] [HopfAlgebra k B']
    (φ : B →ₐc[k] B') : GroupLike k B →* GroupLike k B' where
  toFun x := ⟨φ x.val, x.isGroupLikeElem_val.map φ⟩
  map_one' := GroupLike.val_injective (by change φ (1 : B) = 1; exact map_one φ)
  map_mul' x y := GroupLike.val_injective (by
    change φ (x.val * y.val) = φ x.val * φ y.val; exact map_mul φ _ _)

omit [IsAlgClosed k] in
@[simp]
lemma groupLikeMap_val {B B' : Type u} [CommRing B] [HopfAlgebra k B] [CommRing B']
    [HopfAlgebra k B'] (φ : B →ₐc[k] B') (x : GroupLike k B) :
    (groupLikeMap φ x).val = φ x.val := rfl

/-- If `A ⧸ I` is reduced, an element of `A` vanishing at every `k`-point of `Spec (A ⧸ I)` lies
in `I`. -/
lemma mem_of_forall_killsIdeal [Algebra.FiniteType k A] (I : Ideal A) [_root_.IsReduced (A ⧸ I)]
    {a : A} (h : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I g → g.ofConv a = 0) : a ∈ I := by
  have _ : Algebra.FiniteType k (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  have hnil : IsNilpotent (Ideal.Quotient.mk I a) :=
    isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => by
      let s : WithConv (A →ₐ[k] k) := WithConv.toConv (φ.comp (Ideal.Quotient.mkₐ k I))
      have hs : KillsIdeal k A I s := fun u hu => by
        change φ (Ideal.Quotient.mk I u) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hu, map_zero]
      exact h s hs
  exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero

variable (k) in
/-- The group `N_G(H)(k)` of `k`-points of the normaliser of `H = Spec (A ⧸ I)` in `G`. -/
noncomputable def normalizerPoints (I : Ideal A) : Subgroup (WithConv (A →ₐ[k] k)) :=
  killSubgroup (k := k) (normalizerIdeal k A I)

variable (k) in
/-- The group `C_G(H)(k)` of `k`-points of the centraliser of `H = Spec (A ⧸ I)` in `G`. -/
noncomputable def centralizerPoints (I : Ideal A) : Subgroup (WithConv (A →ₐ[k] k)) :=
  killSubgroup (k := k) (centralizerIdeal k A I)

variable [Algebra.FiniteType k A]

lemma mem_normalizerPoints_iff (I : Ideal A) [_root_.IsReduced (A ⧸ I)]
    (g : WithConv (A →ₐ[k] k)) :
    g ∈ normalizerPoints k I ↔ ∀ h : WithConv (A →ₐ[k] k), KillsIdeal k A I h →
      KillsIdeal k A I (g * h * g⁻¹) ∧ KillsIdeal k A I (g⁻¹ * h * g) :=
  (mem_killSubgroup_iff _ g).trans (killsIdeal_normalizerIdeal_kPoints_iff k A I g)

lemma mem_centralizerPoints_iff (I : Ideal A) [_root_.IsReduced (A ⧸ I)]
    (g : WithConv (A →ₐ[k] k)) :
    g ∈ centralizerPoints k I ↔ ∀ h : WithConv (A →ₐ[k] k), KillsIdeal k A I h →
      g * h * g⁻¹ = h :=
  (mem_killSubgroup_iff _ g).trans (killsIdeal_centralizerIdeal_kPoints_iff k A I g)

instance normal_centralizerPoints_subgroupOf (I : Ideal A) [_root_.IsReduced (A ⧸ I)] :
    ((centralizerPoints k I).subgroupOf (normalizerPoints k I)).Normal := by
  constructor
  rintro ⟨z, hzN⟩ hz ⟨n, hn⟩
  rw [Subgroup.mem_subgroupOf] at hz ⊢
  change z ∈ centralizerPoints k I at hz
  change n * z * n⁻¹ ∈ centralizerPoints k I
  rw [mem_centralizerPoints_iff] at hz ⊢
  intro h hh
  have h1 := ((mem_normalizerPoints_iff I n).mp hn h hh).2
  have h2 := hz _ h1
  calc n * z * n⁻¹ * h * (n * z * n⁻¹)⁻¹ = n * (z * (n⁻¹ * h * n) * z⁻¹) * n⁻¹ := by group
    _ = h := by rw [h2]; group

variable (k) in
/-- The Weyl group `W(G, H) = N_G(H)(k) / C_G(H)(k)` of `H = Spec (A ⧸ I)` in `G = Spec A`
(used for `H` a torus). -/
abbrev WeylGroup (I : Ideal A) [_root_.IsReduced (A ⧸ I)] : Type u :=
  normalizerPoints k I ⧸ (centralizerPoints k I).subgroupOf (normalizerPoints k I)

/-- The Weyl group of a torus is finite. -/
theorem finite_weylGroup (I : Ideal A) [I.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I)]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) : Finite (WeylGroup k I) := by
  obtain ⟨r, ⟨e⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT
  let E := affinePointsEquiv (R := k) (A := A) (T := k)
  let Npts := (normalizerScheme k A I).pointsSubgroup (baseSpec k)
  let Cpts := (centralizerScheme k A I).pointsSubgroup (baseSpec k)
  have hfin : Finite (Npts ⧸ Cpts.subgroupOf Npts) := finite_normalizer_quot_centralizer I e
  let f : WeylGroup k I → Npts ⧸ Cpts.subgroupOf Npts := fun q =>
    Quotient.liftOn' q (fun n => (QuotientGroup.mk ⟨E n.1, n.2⟩ : Npts ⧸ Cpts.subgroupOf Npts))
      (fun x y hxy => by
        apply QuotientGroup.eq.mpr
        have hmem := QuotientGroup.leftRel_apply.mp hxy
        rw [Subgroup.mem_subgroupOf] at hmem ⊢
        change (E x.1)⁻¹ * E y.1 ∈ Cpts
        rw [← map_inv, ← map_mul]; exact hmem)
  have hf : Function.Injective f := by
    intro q₁ q₂
    induction q₁ using QuotientGroup.induction_on with | _ x => ?_
    induction q₂ using QuotientGroup.induction_on with | _ y => ?_
    intro h
    have h' := QuotientGroup.eq.mp h
    apply QuotientGroup.eq.mpr
    rw [Subgroup.mem_subgroupOf] at h' ⊢
    change (E x.1)⁻¹ * E y.1 ∈ Cpts at h'
    rw [← map_inv, ← map_mul] at h'; exact h'
  exact Finite.of_injective f hf

variable [_root_.IsReduced A]

omit [_root_.IsReduced A] in
lemma conjAlgEquiv_mem_of_mem_normalizerPoints (I : Ideal A) [_root_.IsReduced (A ⧸ I)]
    {n : WithConv (A →ₐ[k] k)} (hn : n ∈ normalizerPoints k I) {a : A} (ha : a ∈ I) :
    conjAlgEquiv n a ∈ I := by
  refine mem_of_forall_killsIdeal (k := k) I fun h hh => ?_
  have h1 := AlgHom.congr_fun (comp_conjAlgEquiv h n) a
  change h.ofConv (conjAlgEquiv n a) = (n * h * n⁻¹).ofConv a at h1
  rw [h1]
  exact ((mem_normalizerPoints_iff I n).mp hn h hh).1 a ha

omit [_root_.IsReduced A] in
lemma conjAlgEquiv_sub_mem_of_mem_centralizerPoints (I : Ideal A) [_root_.IsReduced (A ⧸ I)]
    {n : WithConv (A →ₐ[k] k)} (hn : n ∈ centralizerPoints k I) (a : A) :
    conjAlgEquiv n a - a ∈ I := by
  refine mem_of_forall_killsIdeal (k := k) I fun h hh => ?_
  have h1 := AlgHom.congr_fun (comp_conjAlgEquiv h n) a
  change h.ofConv (conjAlgEquiv n a) = (n * h * n⁻¹).ofConv a at h1
  rw [map_sub, h1, (mem_centralizerPoints_iff I n).mp hn h hh, sub_self]

lemma conjAlgEquiv_one (a : A) : conjAlgEquiv (1 : WithConv (A →ₐ[k] k)) a = a := by
  have h := conjAlgEquiv_mul (1 : WithConv (A →ₐ[k] k)) 1 a
  rw [one_mul] at h
  exact ((conjAlgEquiv (1 : WithConv (A →ₐ[k] k))).injective h).symm

variable (I : Ideal A) [I.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I)]

/-- Conjugation by `n ∈ N_G(H)(k)` on the coordinate ring `A ⧸ I` of `H`; on `k`-points it is
`h ↦ n h n⁻¹`. -/
noncomputable def quotConj (n : normalizerPoints k I) : (A ⧸ I) →ₐc[k] (A ⧸ I) :=
  quotLiftBialgHom I
    ((Bialgebra.Quotient.mkBialgHom (R := k) I).comp (conjBialgEquiv n.1).toBialgHom)
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr
      (conjAlgEquiv_mem_of_mem_normalizerPoints I n.2 ha))

lemma quotConj_mk (n : normalizerPoints k I) (a : A) :
    quotConj I n (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (conjAlgEquiv n.1 a) := rfl

lemma quotConj_mul (m n : normalizerPoints k I) (x : A ⧸ I) :
    quotConj I (m * n) x = quotConj I n (quotConj I m x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotConj_mk, quotConj_mk, quotConj_mk]
  exact congrArg _ (conjAlgEquiv_mul m.1 n.1 a)

lemma quotConj_one (x : A ⧸ I) : quotConj I (1 : normalizerPoints k I) x = x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotConj_mk]
  exact congrArg _ (conjAlgEquiv_one a)

lemma quotConj_eq_self_of_mem_centralizerPoints (n : normalizerPoints k I)
    (hn : n.1 ∈ centralizerPoints k I) (x : A ⧸ I) : quotConj I n x = x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotConj_mk]
  exact Ideal.Quotient.eq.mpr (conjAlgEquiv_sub_mem_of_mem_centralizerPoints I hn a)

/-- The action of `N_G(T)(k)` on the group-like elements (characters) of `A ⧸ I`:
`n` sends `χ` to `χ ∘ Ad(n⁻¹)`. -/
noncomputable def normalizerRep : normalizerPoints k I →* MulAut (GroupLike k (A ⧸ I)) where
  toFun n :=
    { toFun := groupLikeMap (quotConj I n⁻¹)
      invFun := groupLikeMap (quotConj I n)
      left_inv := fun x => GroupLike.val_injective (by
        change quotConj I n (quotConj I n⁻¹ x.val) = x.val
        rw [← quotConj_mul, inv_mul_cancel, quotConj_one])
      right_inv := fun x => GroupLike.val_injective (by
        change quotConj I n⁻¹ (quotConj I n x.val) = x.val
        rw [← quotConj_mul, mul_inv_cancel, quotConj_one])
      map_mul' := map_mul _ }
  map_one' := MulEquiv.ext fun x => GroupLike.val_injective (by
    change quotConj I (1 : normalizerPoints k I)⁻¹ x.val = x.val
    rw [inv_one, quotConj_one])
  map_mul' m n := MulEquiv.ext fun x => GroupLike.val_injective (by
    change quotConj I (m * n)⁻¹ x.val = quotConj I m⁻¹ (quotConj I n⁻¹ x.val)
    rw [mul_inv_rev, quotConj_mul])

/-- The action of the Weyl group `W(G, T)` on the group-like elements of `A ⧸ I`. -/
noncomputable def weylRep : WeylGroup k I →* MulAut (GroupLike k (A ⧸ I)) :=
  QuotientGroup.lift _ (normalizerRep I) fun n hn =>
    MonoidHom.mem_ker.mpr (MulEquiv.ext fun x => GroupLike.val_injective
      (quotConj_eq_self_of_mem_centralizerPoints I n⁻¹
        (inv_mem (Subgroup.mem_subgroupOf.mp hn)) x.val))

noncomputable instance instMulDistribMulActionWeylGroupLike :
    MulDistribMulAction (WeylGroup k I) (GroupLike k (A ⧸ I)) :=
  MulDistribMulAction.compHom _ (weylRep I)

lemma weylGroup_mk_smul_val (n : normalizerPoints k I) (x : GroupLike k (A ⧸ I)) :
    ((QuotientGroup.mk n : WeylGroup k I) • x).val = quotConj I n⁻¹ x.val := rfl

variable (k) in
/-- The character lattice `X(T)` of `T = Spec (A ⧸ I)`: the group-like elements of `A ⧸ I`,
written additively. The Weyl group acts by `w • χ = χ ∘ Ad(w⁻¹)`. -/
abbrev CharLattice (I : Ideal A) [I.IsHopfIdeal k] : Type u := Additive (GroupLike k (A ⧸ I))

variable (k) in
/-- The cocharacter lattice `Y(T) = Hom(X(T), ℤ)` of `T = Spec (A ⧸ I)`; the pairing
`X(T) × Y(T) → ℤ` is evaluation. See `cocharLatticeOf` for the class of a cocharacter. -/
abbrev CocharLattice (I : Ideal A) [I.IsHopfIdeal k] : Type u := CharLattice k I →+ ℤ

/-- The action of the Weyl group on `X(T)`: `w • χ = χ ∘ Ad(w⁻¹)`. -/
noncomputable instance instDistribMulActionWeylCharLattice :
    DistribMulAction (WeylGroup k I) (CharLattice k I) where
  smul w x := Additive.ofMul (w • x.toMul)
  one_smul x := congrArg Additive.ofMul (one_smul _ x.toMul)
  mul_smul a b x := congrArg Additive.ofMul (mul_smul a b x.toMul)
  smul_zero w := congrArg Additive.ofMul (smul_one w)
  smul_add w x y := congrArg Additive.ofMul (MulDistribMulAction.smul_mul w x.toMul y.toMul)

lemma weylGroup_smul_charLattice (w : WeylGroup k I) (x : CharLattice k I) :
    w • x = Additive.ofMul (w • x.toMul) := rfl

/-- The action of the Weyl group on `Y(T)`: `(w • y)(χ) = y(w⁻¹ • χ)`. -/
noncomputable instance instDistribMulActionWeylCocharLattice :
    DistribMulAction (WeylGroup k I) (CocharLattice k I) where
  smul w y := y.comp (DistribSMul.toAddMonoidHom (CharLattice k I) w⁻¹)
  one_smul y := AddMonoidHom.ext fun x => by
    change y ((1 : WeylGroup k I)⁻¹ • x) = y x
    rw [inv_one, one_smul]
  mul_smul w₁ w₂ y := AddMonoidHom.ext fun x => by
    change y ((w₁ * w₂)⁻¹ • x) = y (w₂⁻¹ • w₁⁻¹ • x)
    rw [mul_inv_rev, mul_smul]
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

lemma weylGroup_smul_cocharLattice_apply (w : WeylGroup k I) (y : CocharLattice k I)
    (x : CharLattice k I) : (w • y) x = y (w⁻¹ • x) := rfl

end Weyl

/-! ### Lattices of a torus, faithfulness of the Weyl group action, and `W_L` -/

section Lattices

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

omit [IsAlgClosed k] in
/-- The coordinate ring of a diagonalisable group is spanned by its group-like elements. -/
lemma span_groupLike_eq_top_of_bialgEquiv {B M : Type u} [CommRing B] [HopfAlgebra k B]
    [AddCommGroup M] (e : B ≃ₐc[k] DiagHopf k M) :
    Submodule.span k (Set.range (GroupLike.val : GroupLike k B → B)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  rw [← e.symm_apply_apply z]; generalize e z = f
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | single v r =>
    have hgl : IsGroupLikeElem k (AddMonoidAlgebra.single v (1 : k) : DiagHopf k M) :=
      ⟨by simp, by rw [AddMonoidAlgebra.comul_single]; simp⟩
    have hsr : (AddMonoidAlgebra.single v r : DiagHopf k M) =
        r • AddMonoidAlgebra.single v (1 : k) := by
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsr, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hgl.map e.symm⟩, rfl⟩)

omit [IsAlgClosed k] in
/-- Algebra homomorphisms out of the coordinate ring of a diagonalisable group agree if they
agree on group-like elements. -/
lemma algHom_ext_groupLike {B C M : Type u} [CommRing B] [HopfAlgebra k B] [CommRing C]
    [Algebra k C] [AddCommGroup M] (e : B ≃ₐc[k] DiagHopf k M) (f g : B →ₐ[k] C)
    (h : ∀ x : GroupLike k B, f x.val = g x.val) : f = g := by
  apply AlgHom.toLinearMap_injective
  apply LinearMap.ext_on (span_groupLike_eq_top_of_bialgEquiv e)
  rintro _ ⟨x, rfl⟩
  exact h x

omit [IsAlgClosed k] in
/-- A bialgebra isomorphism induces an isomorphism of groups of group-like elements. -/
noncomputable def groupLikeMulEquiv {B B' : Type u} [CommRing B] [HopfAlgebra k B] [CommRing B']
    [HopfAlgebra k B'] (e : B ≃ₐc[k] B') : GroupLike k B ≃* GroupLike k B' :=
  { groupLikeMap e.toBialgHom with
    invFun := groupLikeMap e.symm.toBialgHom
    left_inv := fun x => GroupLike.val_injective (e.symm_apply_apply x.val)
    right_inv := fun x => GroupLike.val_injective (e.apply_symm_apply x.val) }

/-- The character lattice of a torus is free of finite rank. -/
theorem exists_charLattice_addEquiv (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) :
    ∃ r : ℕ, Nonempty (CharLattice k I ≃+ (Fin r → ℤ)) := by
  obtain ⟨r, ⟨e⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT
  let m : GroupLike k (A ⧸ I) ≃* Multiplicative (DiagM.{u} r) :=
    (groupLikeMulEquiv e).trans (groupLikeAddMonoidAlgebraEquiv k (DiagM.{u} r))
  exact ⟨r, ⟨(MulEquiv.toAdditiveLeft m).trans AddEquiv.ulift⟩⟩

/-- `Y(T) = Hom(X(T), ℤ)` separates the points of `X(T)`, for a torus `T`. -/
lemma exists_cocharLattice_apply_ne_zero (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) {x : CharLattice k I} (hx : x ≠ 0) :
    ∃ y : CocharLattice k I, y x ≠ 0 := by
  obtain ⟨r, ⟨φ⟩⟩ := exists_charLattice_addEquiv I hT
  have h1 : φ x ≠ 0 := fun h => hx (φ.map_eq_zero_iff.mp h)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h1
  exact ⟨(Pi.evalAddMonoidHom (fun _ => ℤ) i).comp φ.toAddMonoidHom, hi⟩

variable [Algebra.FiniteType k A] [_root_.IsReduced A]
variable (I : Ideal A) [I.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I)]

/-- The Weyl group of a torus acts faithfully on its characters. -/
theorem weylRep_injective (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) :
    Function.Injective (weylRep (k := k) I) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  induction w using QuotientGroup.induction_on with | _ n => ?_
  have hx : ∀ x : GroupLike k (A ⧸ I), quotConj I n⁻¹ x.val = x.val := fun x =>
    congrArg GroupLike.val (DFunLike.congr_fun hw x)
  obtain ⟨r, ⟨e⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT
  have hid : (quotConj I n⁻¹).toAlgHom = AlgHom.id k (A ⧸ I) := algHom_ext_groupLike e _ _ hx
  have hn : (n⁻¹).1 ∈ centralizerPoints k I := by
    rw [mem_centralizerPoints_iff]
    intro h hh
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    have h1 := AlgHom.congr_fun (comp_conjAlgEquiv h (n⁻¹).1) a
    change h.ofConv (conjAlgEquiv (n⁻¹).1 a) = _ at h1
    rw [← h1]
    have h2 : conjAlgEquiv (n⁻¹).1 a - a ∈ I := Ideal.Quotient.eq.mp (by
      rw [← quotConj_mk]; exact AlgHom.congr_fun hid (Ideal.Quotient.mk I a))
    have h3 := hh _ h2
    rw [map_sub] at h3
    exact sub_eq_zero.mp h3
  have hn' := inv_mem hn
  rw [Subgroup.coe_inv, inv_inv] at hn'
  exact (QuotientGroup.eq_one_iff n).mpr (Subgroup.mem_subgroupOf.mpr hn')

/-- **The Weyl group of a torus acts faithfully on the cocharacter lattice.** -/
theorem faithfulSMul_weylGroup_cocharLattice
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) :
    FaithfulSMul (WeylGroup k I) (CocharLattice k I) := by
  refine ⟨fun {w₁ w₂} h => ?_⟩
  have hx : ∀ x : CharLattice k I, w₁⁻¹ • x = w₂⁻¹ • x := by
    intro x
    by_contra hne
    obtain ⟨y, hy⟩ := exists_cocharLattice_apply_ne_zero I hT (sub_ne_zero.mpr hne)
    apply hy
    rw [map_sub, sub_eq_zero]
    exact DFunLike.congr_fun (h y) x
  have h1 : w₁⁻¹ = w₂⁻¹ := weylRep_injective I hT
    (MulEquiv.ext fun x => congrArg Additive.toMul (hx (Additive.ofMul x)))
  exact inv_injective h1

omit [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A] [_root_.IsReduced (A ⧸ I)]
  [I.IsHopfIdeal k] in
variable {I} in
lemma cocharBialgHom_eq_zero_of_cocharFactorsThrough
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hc : CocharFactorsThrough I c) :
    ∀ a ∈ I, cocharBialgHom c a = 0 := fun a ha =>
  (AlgHom.congr_fun (cocharBialgHom_toAlgHom c) a).trans (hc a ha)

omit [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A] [_root_.IsReduced (A ⧸ I)] in
/-- The comorphism `A ⧸ I → k[t, t⁻¹]` of a cocharacter of `G` factoring through
`Spec (A ⧸ I)`. -/
noncomputable def cocharQuot (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I c) : (A ⧸ I) →ₐc[k] GmHopf k :=
  quotLiftBialgHom I (cocharBialgHom c) (cocharBialgHom_eq_zero_of_cocharFactorsThrough hc)

omit [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A] [_root_.IsReduced (A ⧸ I)] in
lemma cocharQuot_mk (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I c) (a : A) :
    cocharQuot I c hc (Ideal.Quotient.mk I a) = cocharAlg k c a :=
  AlgHom.congr_fun (cocharBialgHom_toAlgHom c) a

omit [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A] [_root_.IsReduced (A ⧸ I)] in
/-- The class in `Y(T) = Hom(X(T), ℤ)` of a cocharacter `c` of `G` factoring through
`T = Spec (A ⧸ I)`: it sends a character `χ` to the integer `⟨χ, c⟩` with
`χ(c(t)) = t ^ ⟨χ, c⟩`. -/
noncomputable def cocharLatticeOf (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I c) : CocharLattice k I :=
  MonoidHom.toAdditiveLeft ((groupLikeAddMonoidAlgebraEquiv k ℤ).toMonoidHom.comp
    (groupLikeMap (cocharQuot I c hc)))

omit [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A] [_root_.IsReduced (A ⧸ I)] in
/-- The defining property of `cocharLatticeOf`: `c` pulls the character `χ` back to
`t ^ ⟨χ, c⟩`. -/
lemma cocharQuot_groupLike (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I c) (x : GroupLike k (A ⧸ I)) :
    cocharQuot I c hc x.val =
      AddMonoidAlgebra.single (cocharLatticeOf I c hc (Additive.ofMul x)) (1 : k) := by
  have h := (groupLikeAddMonoidAlgebraEquiv k ℤ).symm_apply_apply
    (groupLikeMap (cocharQuot I c hc) x)
  exact (congrArg GroupLike.val h).symm

/-- For `n ∈ N_G(T)(k)` and a cocharacter `c` factoring through the torus `T`: the class of `n`
in `W(G, T)` fixes the class of `c` in `Y(T)` iff `n ∈ L_G(c)(k)`. -/
theorem mk_smul_cocharLatticeOf_eq_iff (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (n : normalizerPoints k I) :
    (QuotientGroup.mk n : WeylGroup k I) • cocharLatticeOf I c hc = cocharLatticeOf I c hc ↔
      KillsIdeal k A (dynamicLeviIdeal k A c) n.1 := by
  have key : ∀ (lam : kˣ) (a : A),
      laurentEvalT (k := k) k lam (cocharQuot I c hc (quotConj I n (Ideal.Quotient.mk I a))) =
        (n.1 * cocharEval (k := k) c lam * n.1⁻¹).ofConv a := by
    intro lam a
    rw [quotConj_mk, cocharQuot_mk, ← cocharEval_apply]
    exact AlgHom.congr_fun (comp_conjAlgEquiv (cocharEval (k := k) c lam) n.1) a
  rw [killsIdeal_dynamicLeviIdeal_iff_commute]
  constructor
  · intro h lam
    have hx : ∀ x : GroupLike k (A ⧸ I),
        cocharQuot I c hc (quotConj I n x.val) = cocharQuot I c hc x.val := by
      intro x
      have h1 := DFunLike.congr_fun h (Additive.ofMul x)
      change cocharLatticeOf I c hc (Additive.ofMul (groupLikeMap (quotConj I n⁻¹⁻¹) x)) = _ at h1
      rw [inv_inv] at h1
      rw [← groupLikeMap_val (quotConj I n) x, cocharQuot_groupLike, cocharQuot_groupLike, h1]
    obtain ⟨r, ⟨e⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT
    have hcomp : (cocharQuot I c hc).toAlgHom.comp (quotConj I n).toAlgHom =
        (cocharQuot I c hc).toAlgHom := algHom_ext_groupLike e _ _ hx
    have h2 : n.1 * cocharEval (k := k) c lam * n.1⁻¹ = cocharEval (k := k) c lam := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      rw [← key lam a]
      have h3 := AlgHom.congr_fun hcomp (Ideal.Quotient.mk I a)
      change cocharQuot I c hc (quotConj I n (Ideal.Quotient.mk I a)) =
        cocharQuot I c hc (Ideal.Quotient.mk I a) at h3
      rw [h3, cocharQuot_mk, cocharEval_apply]
    exact (mul_inv_eq_iff_eq_mul.mp h2).symm
  · intro hcomm
    have hz : ∀ z : A ⧸ I, cocharQuot I c hc (quotConj I n z) = cocharQuot I c hc z := by
      intro z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      apply sub_eq_zero.mp
      apply eq_zero_of_forall_laurentEvalT_eq_zero
      intro lam
      rw [map_sub, key lam a, cocharQuot_mk, ← cocharEval_apply, ← hcomm lam,
        mul_inv_cancel_right, sub_self]
    apply AddMonoidHom.ext; intro x
    change cocharLatticeOf I c hc
      (Additive.ofMul (groupLikeMap (quotConj I n⁻¹⁻¹) x.toMul)) = cocharLatticeOf I c hc x
    rw [inv_inv]
    change Multiplicative.toAdd (groupLikeAddMonoidAlgebraEquiv k ℤ
        (groupLikeMap (cocharQuot I c hc) (groupLikeMap (quotConj I n) x.toMul))) =
      Multiplicative.toAdd (groupLikeAddMonoidAlgebraEquiv k ℤ
        (groupLikeMap (cocharQuot I c hc) x.toMul))
    congr 2
    exact GroupLike.val_injective (hz _)

omit [Algebra.FiniteType k A] [_root_.IsReduced A] [_root_.IsReduced (A ⧸ I)] in
/-- A cocharacter factoring through the torus `T` is determined by its class in `Y(T)`. -/
theorem cocharLatticeOf_injective (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    {c c' : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hc : CocharFactorsThrough I c)
    (hc' : CocharFactorsThrough I c') (h : cocharLatticeOf I c hc = cocharLatticeOf I c' hc') :
    c = c' := by
  obtain ⟨r, ⟨e⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT
  have h1 : (cocharQuot I c hc).toAlgHom = (cocharQuot I c' hc').toAlgHom :=
    algHom_ext_groupLike e _ _ fun x => by
      change cocharQuot I c hc x.val = cocharQuot I c' hc' x.val
      rw [cocharQuot_groupLike, cocharQuot_groupLike, h]
  have halg : cocharAlg k c = cocharAlg k c' := AlgHom.ext fun a => by
    rw [← cocharQuot_mk I c hc, ← cocharQuot_mk I c' hc']
    exact AlgHom.congr_fun h1 (Ideal.Quotient.mk I a)
  apply Cocharacter.ext k
  rw [← mapMulEquiv_cocharAlg k c, ← mapMulEquiv_cocharAlg k c', halg]

omit [Algebra.FiniteType k A] [_root_.IsReduced A] [_root_.IsReduced (A ⧸ I)] in
/-- Every element of `Y(T)` is the class of a cocharacter of `G` factoring through the torus
`T`. -/
theorem exists_cocharLatticeOf_eq (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (y : CocharLattice k I) :
    ∃ (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c),
      cocharLatticeOf I c hc = y := by
  obtain ⟨r, ⟨e⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT
  let m : GroupLike k (A ⧸ I) ≃* Multiplicative (DiagM.{u} r) :=
    (groupLikeMulEquiv e).trans (groupLikeAddMonoidAlgebraEquiv k (DiagM.{u} r))
  let y' : DiagM.{u} r →+ ℤ := y.comp (MulEquiv.toAdditiveLeft m).symm.toAddMonoidHom
  let ψ : DiagHopf k (DiagM.{u} r) →ₐc[k] GmHopf k := AddMonoidAlgebra.mapDomainBialgHom k y'
  let φ : A →ₐc[k] GmHopf k :=
    (ψ.comp e.toBialgHom).comp (Bialgebra.Quotient.mkBialgHom (R := k) I)
  let c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) :=
    ⟨hopfSpecHom k (CommHopfAlgCat.ofHom φ)⟩
  have hcb : cocharBialgHom c = φ := by
    change (hopfSpecPreimage k (hopfSpecHom k (CommHopfAlgCat.ofHom φ))).hom = φ
    rw [hopfSpecPreimage_map]; rfl
  have halg : ∀ a, cocharAlg k c a = φ a := fun a => by
    rw [← cocharBialgHom_toAlgHom, hcb]; rfl
  have hc : CocharFactorsThrough I c := fun a ha => by
    rw [halg]
    change ψ (e (Ideal.Quotient.mk I a)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero, map_zero]
  refine ⟨c, hc, AddMonoidHom.ext fun x => ?_⟩
  have h1 := cocharQuot_groupLike I c hc x.toMul
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x.toMul.val
  have h2 : cocharQuot I c hc x.toMul.val = ψ (e x.toMul.val) := by
    rw [← ha, cocharQuot_mk, halg]; rfl
  have h3 : e x.toMul.val =
      AddMonoidAlgebra.single (Multiplicative.toAdd (m x.toMul)) (1 : k) := by
    have h := (groupLikeAddMonoidAlgebraEquiv k (DiagM.{u} r)).symm_apply_apply
      (groupLikeMulEquiv e x.toMul)
    exact (congrArg GroupLike.val h).symm
  have h4 : ψ (AddMonoidAlgebra.single (Multiplicative.toAdd (m x.toMul)) (1 : k)) =
      AddMonoidAlgebra.single (y' (Multiplicative.toAdd (m x.toMul))) (1 : k) := by
    simp [ψ]
  rw [h3, h4, h1] at h2
  have h5 := (AddMonoidAlgebra.single_left_inj (one_ne_zero (α := k))).mp h2
  exact h5.trans (congrArg y ((MulEquiv.toAdditiveLeft m).symm_apply_apply x))

variable (k) in
/-- The image `W_H` in `W(G, T)` of `N_G(T)(k) ∩ H(k)`, for a closed subgroup `H = Spec (A ⧸ J)`
of `G`; when `H` is a Levi subgroup containing `T` this is the Weyl group `W(H, T)`. -/
noncomputable def leviWeyl (J : Ideal A) [J.IsHopfIdeal k] : Subgroup (WeylGroup k I) :=
  ((killSubgroup (k := k) J).subgroupOf (normalizerPoints k I)).map (QuotientGroup.mk' _)

omit [_root_.IsReduced A] [I.IsHopfIdeal k] in
/-- `leviWeyl` is monotone in the subgroup (antitone in the ideal). -/
lemma leviWeyl_mono {J₁ J₂ : Ideal A} [J₁.IsHopfIdeal k] [J₂.IsHopfIdeal k] (h : J₁ ≤ J₂) :
    leviWeyl k I J₂ ≤ leviWeyl k I J₁ :=
  Subgroup.map_mono fun n hn =>
    Subgroup.mem_subgroupOf.mpr ((mem_killSubgroup_iff J₁ n.1).mpr fun a ha =>
      (mem_killSubgroup_iff J₂ n.1).mp (Subgroup.mem_subgroupOf.mp hn) a (h ha))

/-- **`W_L` is the stabiliser of `c`**: for a torus `T` of `G` and a cocharacter `c` factoring
through `T`, the image in `W(G, T)` of `N_G(T)(k) ∩ L_G(c)(k)` is the stabiliser of the class of
`c` in `Y(T)`. -/
theorem leviWeyl_dynamicLeviIdeal_eq_stabilizer
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c) :
    leviWeyl k I (dynamicLeviIdeal k A c) =
      MulAction.stabilizer (WeylGroup k I) (cocharLatticeOf I c hc) := by
  ext w
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact (mk_smul_cocharLatticeOf_eq_iff I hT c hc m).mpr
      ((mem_killSubgroup_iff _ m.1).mp (Subgroup.mem_subgroupOf.mp hm))
  · induction w using QuotientGroup.induction_on with | _ n => ?_
    intro h
    exact ⟨n, Subgroup.mem_subgroupOf.mpr ((mem_killSubgroup_iff _ n.1).mpr
      ((mk_smul_cocharLatticeOf_eq_iff I hT c hc n).mp h)), rfl⟩

end Lattices

/-! ### Closed subgroup scheme forms, and maximal tori of connected groups -/

section SchemeForms

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

omit [IsAlgClosed k] in
/-- Mutually contained closed subgroup schemes of `Spec A` have isomorphic group-scheme carriers
and the same `T`-points. -/
private lemma closedSubgroupScheme_iso_of_le_of_le {A : Type u} [CommRing A] [HopfAlgebra k A]
    {H₁ H₂ : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))}
    (h12 : H₁ ≤ H₂) (h21 : H₂ ≤ H₁) :
    ∃ (e : H₁.carrier ≅ H₂.carrier), IsMonHom e.hom ∧ IsMonHom e.inv ∧
      (∀ T, H₁.pointsSubgroup T = H₂.pointsSubgroup T) := by
  let e : H₁.carrier ≅ H₂.carrier :=
    { hom := ClosedSubgroupScheme.factor h12
      inv := ClosedSubgroupScheme.factor h21
      hom_inv_id := by
        have : Mono H₁.incl.left := inferInstance
        ext1; apply (cancel_mono H₁.incl.left).mp
        simp only [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp]
        have h1 := congrArg Over.Hom.left (ClosedSubgroupScheme.factor_comp_incl h21)
        have h2 := congrArg Over.Hom.left (ClosedSubgroupScheme.factor_comp_incl h12)
        rw [Over.comp_left] at h1 h2
        rw [h1, h2]
      inv_hom_id := by
        have : Mono H₂.incl.left := inferInstance
        ext1; apply (cancel_mono H₂.incl.left).mp
        simp only [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp]
        have h1 := congrArg Over.Hom.left (ClosedSubgroupScheme.factor_comp_incl h12)
        have h2 := congrArg Over.Hom.left (ClosedSubgroupScheme.factor_comp_incl h21)
        rw [Over.comp_left] at h1 h2
        rw [h1, h2] }
  refine ⟨e, inferInstance, inferInstance, fun T => ?_⟩
  ext p; constructor
  · rintro ⟨q, rfl⟩
    refine ⟨q ≫ e.hom, ?_⟩
    change (q ≫ e.hom) ≫ H₂.incl = q ≫ H₁.incl
    rw [Category.assoc, ClosedSubgroupScheme.factor_comp_incl h12]
  · rintro ⟨q, rfl⟩
    refine ⟨q ≫ e.inv, ?_⟩
    change (q ≫ e.inv) ≫ H₁.incl = q ≫ H₂.incl
    rw [Category.assoc, ClosedSubgroupScheme.factor_comp_incl h21]

/-- `IsMaxTorusIdeal k A I` holds iff the closed subgroup scheme `Spec (A ⧸ I)` of `Spec A` is a
maximal torus in the sense of `ClosedSubgroupScheme.IsMaximalTorus`. -/
theorem isMaxTorusIdeal_iff_isMaximalTorus (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] :
    IsMaxTorusIdeal k A I ↔ (ClosedSubgroupScheme.ofHopfIdeal k A I).IsMaximalTorus k := by
  constructor
  · intro h
    refine ⟨h.isTorus, fun T' hT' hle => ?_⟩
    obtain ⟨I', hI', hTI, hIT⟩ := ClosedSubgroupScheme.exists_ofHopfIdeal_equiv T'
    obtain ⟨e, he_hom, he_inv, -⟩ := closedSubgroupScheme_iso_of_le_of_le hTI hIT
    have hI'_split : IsSplitTorus k ((Spec ↧(A ⧸ I')).asOver (Spec ↧k)) := by
      obtain ⟨r, eT, heT⟩ := (isTorus_iff_isSplitTorus_of_isAlgClosed T'.carrier).mp hT'
      have : IsMonHom eT.hom := heT
      refine ⟨r, e.symm ≪≫ eT, ?_⟩
      change IsMonHom (e.inv ≫ eT.hom); infer_instance
    have hI'_tor : IsTorus k ((Spec ↧(A ⧸ I')).asOver (Spec ↧k)) :=
      (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hI'_split
    obtain ⟨r, ⟨eD⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hI'_tor
    have hI'_dom : IsDomain (A ⧸ I') :=
      Function.Injective.isDomain eD.toAlgEquiv.toRingEquiv.toRingHom eD.injective
    have hle' : I' ≤ I :=
      (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff I I').mp (hle.trans hTI)
    have heq : I' = I := h.eq_of_le I' ⟨hI', hI'_dom, hI'_tor⟩ hle'
    subst heq
    exact hTI
  · rintro ⟨hT, hmax⟩
    refine ⟨⟨inferInstance, inferInstance, hT⟩, fun J hJ hle => ?_⟩
    obtain ⟨_, _, hJT⟩ := hJ
    have h1 := hmax (ClosedSubgroupScheme.ofHopfIdeal k A J) hJT
      ((ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff I J).mpr hle)
    exact le_antisymm hle ((ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff J I).mp h1)

/-- **Every Levi subgroup of a connected group contains a maximal torus of the group**
(closed subgroup scheme form). -/
theorem exists_isMaximalTorus_le_dynamicLeviScheme [IsDomain A] [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    ∃ T : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)),
      T.IsMaximalTorus k ∧ T ≤ ClosedSubgroupScheme.ofHopfIdeal k A (dynamicLeviIdeal k A c) := by
  obtain ⟨I_T, hT, hle⟩ := exists_isMaxTorusIdeal_dynamicLeviIdeal_le c
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  exact ⟨_, (isMaxTorusIdeal_iff_isMaximalTorus I_T).mp hT,
    (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).mpr hle⟩

/-- **Every Levi subgroup `L ≤ G(k)` of a connected group contains the `k`-points of a maximal
torus of the group.** -/
theorem IsRLevi.exists_isMaximalTorus_pointsSubgroup_le [IsDomain A] [Algebra.FiniteType k A]
    {L : Subgroup (Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k))} (hL : IsRLevi k A L) :
    ∃ T : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)),
      T.IsMaximalTorus k ∧ T.pointsSubgroup (baseSpec k) ≤ L := by
  obtain ⟨c, rfl⟩ := hL
  obtain ⟨T, hT, hle⟩ := exists_isMaximalTorus_le_dynamicLeviScheme c
  refine ⟨T, hT, ?_⟩
  rw [← dynamicLeviScheme_pointsSubgroup]
  exact ClosedSubgroupScheme.pointsSubgroup_mono hle (baseSpec k)

variable [IsDomain A] [Algebra.FiniteType k A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

/-- **`W_L = Stab_W(c)` for a Levi subgroup containing a maximal torus**: if `L_G(c)` contains
the maximal torus `T` of the connected group `G`, then `c` factors through `T` and the image of
`N_G(T)(k) ∩ L_G(c)(k)` in `W(G, T)` is the stabiliser of the class of `c` in `Y(T)`. -/
theorem leviWeyl_eq_stabilizer_of_le (hT : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hle : dynamicLeviIdeal k A c ≤ I) :
    leviWeyl k I (dynamicLeviIdeal k A c) =
      MulAction.stabilizer (WeylGroup k I)
        (cocharLatticeOf I c (cocharFactorsThrough_of_dynamicLeviIdeal_le c hT hle)) :=
  leviWeyl_dynamicLeviIdeal_eq_stabilizer I hT.isTorus c _

/-- In a connected reductive group, `C_G(T)(k) = T(k)` for a maximal torus `T`, so that
`W(G, T) = N_G(T)(k) / T(k)`. -/
theorem centralizerPoints_eq_killSubgroup_of_isReductive
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I) :
    centralizerPoints k I = killSubgroup (k := k) I := by
  ext g
  rw [mem_centralizerPoints_iff, mem_killSubgroup_iff,
    ← centralizer_maximalTorus_kPoints_eq_self hred I hT.isTorus hT.forall_eq g]
  exact forall₂_congr fun t _ => mul_inv_eq_iff_eq_mul

end SchemeForms

/-! ### Cocharacters factoring through a torus -/

section FactorsThrough

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- A cocharacter through `S ≤ T` factors through `T`. -/
lemma CocharFactorsThrough.mono {I_T I_S : Ideal A} (hle : I_T ≤ I_S)
    {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hγ : CocharFactorsThrough I_S γ) :
    CocharFactorsThrough I_T γ :=
  fun a ha => hγ a (hle ha)

lemma cocharLatticeOf_eq_of_eq {B : Type u} [CommRing B] [HopfAlgebra k B] (I : Ideal B)
    [I.IsHopfIdeal k] {c c' : Cocharacter k ((Spec ↧B).asOver (Spec ↧k))} (h : c = c')
    (hc : CocharFactorsThrough I c) (hc' : CocharFactorsThrough I c') :
    cocharLatticeOf I c hc = cocharLatticeOf I c' hc' := by
  subst h; rfl

section Centralising

variable [IsAlgClosed k]

/-- If `γ₁` and `c` both factor through a torus `S`, then `c` factors through the Levi
subgroup `L_G(γ₁)`. -/
lemma cocharFactorsThrough_dynamicLeviIdeal_of_torus (I : Ideal A) [I.IsHopfIdeal k]
    (hS : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    {γ₁ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hγ₁ : CocharFactorsThrough I γ₁)
    (hc : CocharFactorsThrough I c) :
    CocharFactorsThrough (dynamicLeviIdeal k A γ₁) c := by
  rw [cocharFactorsThrough_iff_forall_cocharEval]
  intro lam
  rw [killsIdeal_dynamicLeviIdeal_iff_commute]
  intro mu
  exact mul_comm_of_killsIdeal_isTorus I hS
    ((cocharFactorsThrough_iff_forall_cocharEval I γ₁).mp hγ₁ mu)
    ((cocharFactorsThrough_iff_forall_cocharEval I c).mp hc lam)

/-- A cocharacter through a torus `S` centralising `J` has `J ≤ L_G(γ)`. -/
lemma le_leviSubgroup_of_cocharFactorsThrough {I_S : Ideal A} [I_S.IsHopfIdeal k]
    {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hSJ : ∀ s, KillsIdeal k A I_S s → ∀ x ∈ J, Commute x s)
    {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hγ : CocharFactorsThrough I_S γ) :
    J ≤ leviSubgroup k k γ := fun x hx =>
  (killsIdeal_levi_iff k x).mp ((killsIdeal_dynamicLeviIdeal_iff_commute γ x).mpr fun lam =>
    (hSJ _ ((cocharFactorsThrough_iff_forall_cocharEval I_S γ).mp hγ lam) x hx).eq.symm)

end Centralising

end FactorsThrough

/-! ### Tori lie in maximal tori -/

section MaxTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]

omit [IsAlgClosed k] in
/-- Every torus `S` of the connected group `G` lies in a maximal torus `T`. -/
theorem exists_isMaxTorusIdeal_le_of_isTorusIdeal [IsDomain A] [Algebra.FiniteType k A]
    {I_S : Ideal A} (hS : IsTorusIdeal k A I_S) :
    ∃ I_T : Ideal A, IsMaxTorusIdeal k A I_T ∧ I_T ≤ I_S := by
  have _ := hS.isHopfIdeal
  have _ := hS.isDomain
  obtain ⟨I_T, _, _, hT, hle, hmax⟩ := exists_maximalTorus_le (k := k) (A := A) I_S hS.isTorus
  exact ⟨I_T, (isMaxTorusIdeal_iff I_T).mpr ⟨hT, hmax⟩, hle⟩

end MaxTorus

end GroupScheme
end AlgebraicGeometry
