import CompleteReducibility.Structure.Luna
import CompleteReducibility.Structure.Radical
import CompleteReducibility.Structure.LeviTorus

/-!
# Centralizers of tori and Borel subgroups

`k` is an algebraically closed field and `G = Spec A` a connected affine algebraic group
(`A` a commutative Hopf domain of finite type).

* `isBorelIdeal_map_centralizerIdeal`: for a torus `S` and a Borel subgroup `B ⊇ S`, the image of
  `I_B` in `k[C_G(S)]` is a Borel ideal, i.e. `B ∩ C_G(S)` is a Borel subgroup of `C_G(S)`
  (Borel, *Linear Algebraic Groups*, 11.15; Humphreys, *Linear Algebraic Groups*, 22.4).

  Its `k`-points are described by `killsIdeal_map_mk_iff`.
* `isReductive_centralizer_of_isTorus`: if `G` is reductive, `C_G(S)` is connected reductive.
* `exists_torus_centralizerIdeal_eq_dynamicLeviIdeal`, `isReductive_dynamicLevi`: a Levi subgroup
  `L_G(c)` is the centralizer of a torus, hence connected reductive when `G` is.
* `exists_normalizerPoints_conj_borel`: `N_G(T)(k)` acts transitively on the Borel subgroups
  containing a maximal torus `T`.
* `conj_eq_self_of_killsIdeal_solvable_of_normalizes`: `N_B(T)(k) = C_B(T)(k)` for a torus `T` in a
  connected solvable group `B`.

The proof of the first result does not use rigidity on a parameter variety.  It realises `G/B` as a
closed orbit in a projective space in such a way that the `C_G(S)`-orbit of the base point is cut
out of `G/B` by linear equations, and then applies the Borel fixed point theorem.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### Quotients of Hopf algebras by Hopf ideals -/

section QuotientTools

omit [IsAlgClosed k] in
/-- A surjective bialgebra homomorphism `φ : A → B` with kernel the Hopf ideal `I` induces a
bialgebra isomorphism `A ⧸ I ≃ B`. -/
noncomputable def quotBialgEquivOfKerEq {A B : Type u} [CommRing A] [HopfAlgebra k A]
    [CommRing B] [HopfAlgebra k B] (φ : A →ₐc[k] B) (hφ : Function.Surjective φ)
    (I : Ideal A) [I.IsHopfIdeal k] (hker : RingHom.ker φ.toAlgHom.toRingHom = I) :
    (A ⧸ I) ≃ₐc[k] B :=
  let eAlg : (A ⧸ I) ≃ₐ[k] B :=
    (Ideal.quotientEquivAlgOfEq k hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := φ.toAlgHom) hφ)
  { __ := eAlg
    map_smul' := map_smul eAlg
    counit_comp := by
      apply LinearMap.ext; intro z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      change Coalgebra.counit (R := k) (φ a) = Coalgebra.counit (R := k) (Ideal.Quotient.mk I a)
      rw [Bialgebra.Quotient.counit_mk]
      exact LinearMap.congr_fun φ.counit_comp a
    map_comp_comul := by
      apply LinearMap.ext; intro z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      simp only [LinearMap.comp_apply]
      change TensorProduct.map eAlg.toLinearMap eAlg.toLinearMap
          (Coalgebra.comul (R := k) (Ideal.Quotient.mk I a)) = Coalgebra.comul (R := k) (φ a)
      rw [Bialgebra.Quotient.comul_mk]
      have hc : TensorProduct.map eAlg.toLinearMap eAlg.toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k I).toLinearMap (Ideal.Quotient.mkₐ k I).toLinearMap =
          TensorProduct.map φ.toLinearMap φ.toLinearMap := by
        apply TensorProduct.ext'; intro x y; rfl
      exact (LinearMap.congr_fun hc (Coalgebra.comul (R := k) a)).trans
        (LinearMap.congr_fun φ.map_comp_comul a) }

omit [IsAlgClosed k] in
@[simp] lemma quotBialgEquivOfKerEq_mk {A B : Type u} [CommRing A] [HopfAlgebra k A]
    [CommRing B] [HopfAlgebra k B] (φ : A →ₐc[k] B) (hφ : Function.Surjective φ)
    (I : Ideal A) [I.IsHopfIdeal k] (hker : RingHom.ker φ.toAlgHom.toRingHom = I) (a : A) :
    quotBialgEquivOfKerEq φ hφ I hker (Ideal.Quotient.mk I a) = φ a := rfl

omit [IsAlgClosed k] in
/-- Solvability of the group of `k`-points is invariant under bialgebra isomorphisms. -/
lemma isSolvable_of_bialgEquiv {C D : Type u} [CommRing C] [HopfAlgebra k C]
    [CommRing D] [HopfAlgebra k D] (e : C ≃ₐc[k] D)
    (h : Group.IsSolvable (WithConv (D →ₐ[k] k))) : Group.IsSolvable (WithConv (C →ₐ[k] k)) := by
  have hsurj : Function.Surjective (kPointsPullHom (k := k) e.toBialgHom) := fun y =>
    ⟨kPointsPullHom (k := k) e.symm.toBialgHom y, by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
      change y.ofConv (e.symm (e z)) = y.ofConv z; rw [e.symm_apply_apply]⟩
  exact Group.isSolvable_of_surjective hsurj

omit [IsAlgClosed k] in
/-- The `k`-point of `Spec (A ⧸ I)` defined by a `k`-point of `Spec A` killing `I`. -/
noncomputable def kPointLift {A : Type u} [CommRing A] [HopfAlgebra k A] (I : Ideal A)
    [I.IsHopfIdeal k] (g : WithConv (A →ₐ[k] k)) (hg : KillsIdeal k A I g) :
    WithConv ((A ⧸ I) →ₐ[k] k) :=
  WithConv.toConv (Ideal.Quotient.liftₐ I g.ofConv hg)

omit [IsAlgClosed k] in
lemma kPointsPullHom_kPointLift {A : Type u} [CommRing A] [HopfAlgebra k A] (I : Ideal A)
    [I.IsHopfIdeal k] (g : WithConv (A →ₐ[k] k)) (hg : KillsIdeal k A I g) :
    kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I) (kPointLift I g hg) = g := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl

omit [IsAlgClosed k] in
/-- A `k`-point of `Spec (A ⧸ I)` kills the image of `J` iff its image in `G(k)` kills `J`. -/
lemma killsIdeal_map_mk_iff {A : Type u} [CommRing A] [HopfAlgebra k A] (I J : Ideal A)
    [I.IsHopfIdeal k] (x : WithConv ((A ⧸ I) →ₐ[k] k)) :
    KillsIdeal k (A ⧸ I) (Ideal.map (Ideal.Quotient.mk I) J) x ↔
      KillsIdeal k A J (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I) x) := by
  constructor
  · intro h a ha
    exact h _ (Ideal.mem_map_of_mem _ ha)
  · intro h z hz
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hz
    exact h a ha

omit [IsAlgClosed k] in
/-- For Hopf ideals `I ≤ J` of `A`, the image of `J` in `A ⧸ I` is a Hopf ideal, with quotient
isomorphic to `A ⧸ J` compatibly with the projections from `A`. -/
lemma map_mk_hopfIdeal_properties {A : Type u} [CommRing A] [HopfAlgebra k A] (I J : Ideal A)
    [I.IsHopfIdeal k] [J.IsHopfIdeal k] (hIJ : I ≤ J) :
    ∃ (_ : (Ideal.map (Ideal.Quotient.mk I) J).IsHopfIdeal k)
      (e : ((A ⧸ I) ⧸ Ideal.map (Ideal.Quotient.mk I) J) ≃ₐc[k] (A ⧸ J)),
      ∀ a : A, e (Ideal.Quotient.mk _ (Ideal.Quotient.mk I a)) = Ideal.Quotient.mk J a := by
  let π_alg : (A ⧸ I) →ₐ[k] (A ⧸ J) := Ideal.Quotient.factorₐ k hIJ
  let π : (A ⧸ I) →ₐc[k] (A ⧸ J) :=
    { __ := π_alg
      map_smul' := map_smul π_alg
      counit_comp := by
        apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Coalgebra.counit (R := k) (Ideal.Quotient.mk J a) =
          Coalgebra.counit (R := k) (Ideal.Quotient.mk I a)
        rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
      map_comp_comul := by
        apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        simp only [LinearMap.comp_apply]
        change TensorProduct.map π_alg.toLinearMap π_alg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk I a)) =
          Coalgebra.comul (R := k) (Ideal.Quotient.mk J a)
        rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
        have hc : TensorProduct.map π_alg.toLinearMap π_alg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I).toLinearMap (Ideal.Quotient.mkₐ k I).toLinearMap =
            TensorProduct.map (Ideal.Quotient.mkₐ k J).toLinearMap (Ideal.Quotient.mkₐ k J).toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
  have hker : RingHom.ker π.toAlgHom.toRingHom = Ideal.map (Ideal.Quotient.mk I) J := by
    ext z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk J a = 0 ↔ Ideal.Quotient.mk I a ∈ Ideal.map (Ideal.Quotient.mk I) J
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · intro ha; exact ⟨a, ha, rfl⟩
    · rintro ⟨a', ha', heq⟩
      have hsub : a - a' ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, heq, sub_self])
      simpa using Ideal.add_mem J (hIJ hsub) ha'
  have hhopf : (Ideal.map (Ideal.Quotient.mk I) J).IsHopfIdeal k := hker ▸ isHopfIdeal_ker_bialgHom π
  exact ⟨hhopf, quotBialgEquivOfKerEq π (Ideal.Quotient.factor_surjective hIJ) _ hker,
    fun a => rfl⟩

omit [IsAlgClosed k] in
/-- For a Hopf ideal `K` of `A ⧸ I`, its preimage in `A` is a Hopf ideal with the same quotient. -/
lemma comap_mk_hopfIdeal_properties {A : Type u} [CommRing A] [HopfAlgebra k A] (I : Ideal A)
    [I.IsHopfIdeal k] (K : Ideal (A ⧸ I)) [K.IsHopfIdeal k] :
    ∃ (_ : (Ideal.comap (Ideal.Quotient.mk I) K).IsHopfIdeal k)
      (e : (A ⧸ Ideal.comap (Ideal.Quotient.mk I) K) ≃ₐc[k] ((A ⧸ I) ⧸ K)),
      ∀ a : A, e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk K (Ideal.Quotient.mk I a) := by
  let φ : A →ₐc[k] ((A ⧸ I) ⧸ K) :=
    (Bialgebra.Quotient.mkBialgHom K).comp (Bialgebra.Quotient.mkBialgHom I)
  have hker : RingHom.ker φ.toAlgHom.toRingHom = Ideal.comap (Ideal.Quotient.mk I) K := by
    ext a; exact Ideal.Quotient.eq_zero_iff_mem
  have hhopf : (Ideal.comap (Ideal.Quotient.mk I) K).IsHopfIdeal k :=
    hker ▸ isHopfIdeal_ker_bialgHom φ
  exact ⟨hhopf, quotBialgEquivOfKerEq φ
    (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective) _ hker, fun a => rfl⟩

end QuotientTools

/-! ### Representations detecting the unipotent elements of a connected solvable subgroup -/

section EigenReps

omit [IsAlgClosed k] in
/-- Evaluating the matrix coefficients of a comodule at a `k`-point gives the matrix of the
action of that point. -/
lemma eval_matrixCoeff_eq_toMatrix {A V : Type u} [CommRing A] [HopfAlgebra k A]
    [AddCommGroup V] [Module k V] {n : ℕ} (ρ : Comodule k A V) (b : Module.Basis (Fin n) k V)
    (g : WithConv (A →ₐ[k] k)) (i j : Fin n) :
    g.ofConv (ρ.matrixCoeff b i j) = LinearMap.toMatrix b b (ρ.toAutHom g).toLinearMap i j := by
  have hbj : ρ.toAutHom g (b j) = ∑ l : Fin n, g.ofConv (ρ.matrixCoeff b l j) • b l := by
    change (TensorProduct.rid k V) (g.ofConv.toLinearMap.lTensor V (ρ.coact (b j))) = _
    rw [ρ.coact_basis b j, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [TensorProduct.rid_tmul]
  rw [LinearMap.toMatrix_apply, LinearEquiv.coe_coe, hbj, map_sum, Finset.sum_apply',
    Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, b.repr_self,
      Finsupp.single_eq_of_ne hli.symm, smul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

omit [IsAlgClosed k] in
/-- An automorphism whose matrix in some basis is upper triangular with diagonal entries `1` is
unipotent. -/
lemma isUnipotentElem_of_upperTriangular_of_diag_eq_one {V : Type u} [AddCommGroup V] [Module k V]
    {n : ℕ} (b : Module.Basis (Fin n) k V) (f : V ≃ₗ[k] V)
    (htri : ∀ i j : Fin n, j < i → LinearMap.toMatrix b b f.toLinearMap i j = 0)
    (hdiag : ∀ i : Fin n, LinearMap.toMatrix b b f.toLinearMap i i = 1) : IsUnipotentElem f := by
  classical
  let M : Matrix (Fin n) (Fin n) k := LinearMap.toMatrix b b f.toLinearMap
  have hM : M.BlockTriangular id := fun i j hij => htri i j hij
  have hchar : M.charpoly = (Polynomial.X - Polynomial.C 1) ^ n := by
    rw [Matrix.charpoly_of_upperTriangular M hM]
    have h1 : ∀ i : Fin n, M i i = 1 := hdiag
    simp [h1]
  have hpow : (M - 1) ^ n = 0 := by
    have h := Matrix.aeval_self_charpoly M
    rw [hchar] at h
    simpa using h
  refine ⟨n, ?_⟩
  apply (LinearMap.toMatrixAlgEquiv (R := k) b).injective
  rw [map_pow, map_sub, map_one, map_zero]
  exact hpow

/-- The initial segment `{0, …, d - 1}` of `Fin n`, as a `d`-element subset. -/
def initSeg (n d : ℕ) (h : d ≤ n) : PowCard n d :=
  ⟨Finset.univ.map (Fin.castLEEmb h), by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩

lemma initSeg_emb (n d : ℕ) (h : d ≤ n) (r : Fin d) : (initSeg n d h).emb r = Fin.castLE h r := by
  have h1 := Finset.orderEmbOfFin_unique (initSeg n d h).2 (f := Fin.castLE h)
    (fun x => Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩) (fun a b hab => hab)
  exact (congrFun h1 r).symm

omit [IsAlgClosed k] in
/-- The column of the `d`-th compound matrix of an upper triangular matrix indexed by the initial
segment has a single nonzero entry, the product of the first `d` diagonal entries. -/
lemma compoundMatrix_upperTriangular_initSeg {n d : ℕ} (h : d ≤ n) (U : Matrix (Fin n) (Fin n) k)
    (hU : ∀ i j : Fin n, j < i → U i j = 0) (I : PowCard n d) :
    compoundMatrix k d U I (initSeg n d h) =
      if I = initSeg n d h then ∏ r : Fin d, U (Fin.castLE h r) (Fin.castLE h r) else 0 := by
  classical
  rw [compoundMatrix_apply]
  split_ifs with hI
  · subst hI
    have htri : (U.submatrix (initSeg n d h).emb (initSeg n d h).emb).BlockTriangular id := by
      intro i j hij
      simp only [Matrix.submatrix_apply, initSeg_emb]
      exact hU _ _ hij
    rw [Matrix.det_of_isUpperTriangular htri]
    simp [initSeg_emb]
  · obtain ⟨r, hr⟩ : ∃ r : Fin d, d ≤ (I.emb r).1 := by
      by_contra hcon
      push Not at hcon
      apply hI
      apply Subtype.ext
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rw [← I.range_emb] at hx
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
        simp only [initSeg, Finset.mem_map, Finset.mem_univ, true_and]
        exact ⟨⟨(I.emb r).1, hcon r⟩, Fin.ext rfl⟩
      · rw [I.2, (initSeg n d h).2]
    apply Matrix.det_eq_zero_of_row_eq_zero r
    intro c
    simp only [Matrix.submatrix_apply, initSeg_emb]
    exact hU _ _ (show (Fin.castLE h c).1 < (I.emb r).1 from lt_of_lt_of_le c.2 hr)

/-- Reindexing of a coordinate comodule on `κ → k` by `Fin (card κ)`. -/
noncomputable def comoduleFin {A : Type u} [CommRing A] [HopfAlgebra k A]
    {κ : Type} [Fintype κ] [DecidableEq κ] (σ : Comodule k A (κ → k)) :
    Comodule k A (Fin (Fintype.card κ) → k) :=
  let eIdx := Fintype.equivFin κ
  let C : Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card κ)) A :=
    Matrix.of fun i j => σ.matrixCoeff (Pi.basisFun k κ) (eIdx.symm i) (eIdx.symm j)
  comoduleOfMatrix C
    (fun i j => by
      simp only [C, Matrix.of_apply, Matrix.one_apply]
      rw [σ.counit_matrixCoeff]
      by_cases h : i = j
      · subst h; simp
      · simp [h, eIdx.symm.injective.ne h])
    (fun i j => by
      simp only [C, Matrix.of_apply]
      rw [σ.comul_matrixCoeff]
      exact (Equiv.sum_comp eIdx.symm fun f =>
        σ.matrixCoeff (Pi.basisFun k κ) (eIdx.symm i) f ⊗ₜ[k]
          σ.matrixCoeff (Pi.basisFun k κ) f (eIdx.symm j)).symm)

omit [IsAlgClosed k] in
lemma comoduleFin_toAutHom_apply {A : Type u} [CommRing A] [HopfAlgebra k A]
    {κ : Type} [Fintype κ] [DecidableEq κ] (σ : Comodule k A (κ → k))
    (g : WithConv (A →ₐ[k] k)) (x : Fin (Fintype.card κ) → k) (i : Fin (Fintype.card κ)) :
    (comoduleFin σ).toAutHom g x i =
      ∑ j, g.ofConv (σ.matrixCoeff (Pi.basisFun k κ) ((Fintype.equivFin κ).symm i)
        ((Fintype.equivFin κ).symm j)) * x j := by
  rw [comoduleFin, comoduleOfMatrix_toAutHom_apply]
  rfl

/-- **Representations detecting unipotent elements.**  Let `B = Spec (A ⧸ I_B)` be a connected
solvable closed subgroup of `G = Spec A`.  There are finitely many rational representations
`τ d` of `G`, each with a nonzero vector `w d` spanning a `B(k)`-stable line, such that an element
of `B(k)` fixing every `w d` is unipotent.  (The `τ d` are the exterior powers of a faithful
representation, and `w d` is the `d`-th exterior power of the `d`-th step of a `B`-stable flag.) -/
theorem exists_eigen_reps_detecting_unipotent {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I_B : Ideal A) [I_B.IsHopfIdeal k] [IsDomain (A ⧸ I_B)]
    (hsolv : Group.IsSolvable (WithConv ((A ⧸ I_B) →ₐ[k] k))) :
    ∃ (n : ℕ) (N : Fin (n + 1) → ℕ) (τ : ∀ d, Comodule k A (Fin (N d) → k))
      (w : ∀ d, Fin (N d) → k),
      (∀ d, w d ≠ 0) ∧
      (∀ d (g : WithConv (A →ₐ[k] k)), KillsIdeal k A I_B g → g ∈ stabLineSubgroup (τ d) (w d)) ∧
      (∀ x : WithConv ((A ⧸ I_B) →ₐ[k] k),
        (∀ d, (τ d).toAutHom
          (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) x) (w d) = w d) →
        IsUnipotentPoint x) := by
  classical
  obtain ⟨m, ρ, hfaith⟩ := exists_faithful_fin_comodule (k := k) (A := A)
  have _ : Algebra.FiniteType k (A ⧸ I_B) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_B) Ideal.Quotient.mk_surjective
  let π : A →ₐc[k] (A ⧸ I_B) := Bialgebra.Quotient.mkBialgHom I_B
  let σ : Comodule k (A ⧸ I_B) (Fin m → k) := comoduleMap ρ π
  have hσ : ∀ x, σ.toAutHom x = ρ.toAutHom (kPointsPullHom (k := k) π x) := fun x =>
    LinearEquiv.ext fun v => comoduleMap_toAutHom ρ π x v
  obtain ⟨b, hb⟩ := lie_kolchin_upperTriangular_basis hsolv σ
  let n := Module.finrank k (Fin m → k)
  let M : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => ρ.matrixCoeff b i j
  let U : WithConv (A →ₐ[k] k) → Matrix (Fin n) (Fin n) k := fun g => M.map g.ofConv.toRingHom
  have hU_eq : ∀ g i j, U g i j = LinearMap.toMatrix b b (ρ.toAutHom g).toLinearMap i j :=
    fun g i j => eval_matrixCoeff_eq_toMatrix ρ b g i j
  have hU_tri : ∀ g, KillsIdeal k A I_B g → ∀ i j, j < i → U g i j = 0 := by
    intro g hg i j hij
    rw [hU_eq, ← kPointsPullHom_kPointLift I_B g hg, ← hσ]
    exact hb _ i j hij
  have hd : ∀ d : Fin (n + 1), d.1 ≤ n := fun d => Nat.lt_succ_iff.mp d.2
  let e : ∀ d : Fin (n + 1), PowCard n d.1 ≃ Fin (Fintype.card (PowCard n d.1)) :=
    fun d => Fintype.equivFin _
  let τ : ∀ d : Fin (n + 1), Comodule k A (Fin (Fintype.card (PowCard n d.1)) → k) :=
    fun d => comoduleFin (extPowComodule ρ b d.1)
  let w : ∀ d : Fin (n + 1), Fin (Fintype.card (PowCard n d.1)) → k :=
    fun d => Pi.single (e d (initSeg n d.1 (hd d))) 1
  have hw1 : ∀ d, w d (e d (initSeg n d.1 (hd d))) = 1 := fun d => by simp [w]
  have hw : ∀ d, w d ≠ 0 := fun d h0 => by
    have := hw1 d; rw [h0] at this; exact zero_ne_one this
  have hact : ∀ d g i, (τ d).toAutHom g (w d) i =
      compoundMatrix k d.1 (U g) ((e d).symm i) (initSeg n d.1 (hd d)) := by
    intro d g i
    rw [comoduleFin_toAutHom_apply, Finset.sum_eq_single (e d (initSeg n d.1 (hd d)))]
    · rw [hw1, mul_one, Equiv.symm_apply_apply, extPowComodule_matrixCoeff]
      exact congrFun (congrFun (compoundMatrix_map g.ofConv.toRingHom d.1 M) _) _
    · intro j _ hj; simp [w, hj]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  let c : ∀ (g : WithConv (A →ₐ[k] k)) (d : ℕ) (h : d ≤ n), k := fun g d h =>
    ∏ r : Fin d, U g (Fin.castLE h r) (Fin.castLE h r)
  have heig : ∀ d g, KillsIdeal k A I_B g → (τ d).toAutHom g (w d) = c g d.1 (hd d) • w d := by
    intro d g hg
    ext i
    rw [hact, compoundMatrix_upperTriangular_initSeg (hd d) (U g) (hU_tri g hg), Pi.smul_apply,
      smul_eq_mul]
    by_cases hi : i = e d (initSeg n d.1 (hd d))
    · rw [hi, Equiv.symm_apply_apply, hw1, mul_one]; simp only [↓reduceIte]; rfl
    · have hi' : ¬ (e d).symm i = initSeg n d.1 (hd d) := fun h => hi (by rw [← h, Equiv.apply_symm_apply])
      simp [w, hi, hi']
  refine ⟨n, fun d => Fintype.card (PowCard n d.1), τ, w, hw, ?_, ?_⟩
  · intro d g hg
    refine ⟨c g d.1 (hd d), fun h0 => ?_, heig d g hg⟩
    have h1 := heig d g hg
    rw [h0, zero_smul] at h1
    exact hw d (((τ d).toAutHom g).injective (h1.trans (map_zero _).symm))
  · intro x hx
    let g := kPointsPullHom (k := k) π x
    have hg : KillsIdeal k A I_B g := killsIdeal_kPointsPullHom_mk I_B x
    have hc1 : ∀ (d : ℕ) (h : d ≤ n), c g d h = 1 := by
      intro d h
      have h1 := heig ⟨d, Nat.lt_succ_iff.mpr h⟩ g hg
      rw [hx ⟨d, Nat.lt_succ_iff.mpr h⟩] at h1
      have h2 := congrFun h1 (e ⟨d, Nat.lt_succ_iff.mpr h⟩ (initSeg n d h))
      rw [Pi.smul_apply, smul_eq_mul] at h2
      have h3 := hw1 ⟨d, Nat.lt_succ_iff.mpr h⟩
      change w ⟨d, Nat.lt_succ_iff.mpr h⟩ (e ⟨d, Nat.lt_succ_iff.mpr h⟩ (initSeg n d h)) = 1 at h3
      rw [h3, mul_one] at h2
      exact h2.symm
    have hdiag : ∀ j : Fin n, U g j j = 1 := by
      intro j
      have h1 := hc1 (j.1 + 1) j.2
      have h2 := hc1 j.1 j.2.le
      change (∏ r : Fin (j.1 + 1), U g (Fin.castLE j.2 r) (Fin.castLE j.2 r)) = 1 at h1
      rw [Fin.prod_univ_castSucc] at h1
      have h3 : (∏ r : Fin j.1, U g (Fin.castLE j.2 r.castSucc) (Fin.castLE j.2 r.castSucc)) =
          c g j.1 j.2.le := rfl
      rw [h3, h2, one_mul] at h1
      exact h1
    have hσ_faith : Function.Injective σ.toAutHom := by
      intro x₁ x₂ h12
      rw [hσ, hσ] at h12
      exact kPointsPullHom_mk_injective I_B (hfaith h12)
    refine (isUnipotentPoint_iff_of_faithful σ hσ_faith x).mpr ?_
    refine isUnipotentElem_of_upperTriangular_of_diag_eq_one b (σ.toAutHom x) (hb x) (fun i => ?_)
    rw [hσ, ← hU_eq]
    exact hdiag i

end EigenReps

/-! ### Orbits cut out by linear equations -/

section LinCut

/-- `LinCut τ v 𝒢`: there is a set of linear forms on the space of the representation `τ` such
that, for `g ∈ G(k)`, the vector `τ(g) v` is a common zero of these forms iff `g ∈ 𝒢`. -/
def LinCut {A : Type u} [CommRing A] [HopfAlgebra k A] {m : ℕ} (τ : Comodule k A (Fin m → k))
    (v : Fin m → k) (𝒢 : Set (WithConv (A →ₐ[k] k))) : Prop :=
  ∃ Φ : Set ((Fin m → k) →ₗ[k] k), ∀ g, (∀ φ ∈ Φ, φ (τ.toAutHom g v) = 0) ↔ g ∈ 𝒢

omit [IsAlgClosed k] in
lemma linCut_univ {A : Type u} [CommRing A] [HopfAlgebra k A] {m : ℕ}
    (τ : Comodule k A (Fin m → k)) (v : Fin m → k) : LinCut τ v Set.univ :=
  ⟨∅, fun g => by simp⟩

omit [IsAlgClosed k] in
lemma linCut_iInter {A : Type u} [CommRing A] [HopfAlgebra k A] {m : ℕ}
    (τ : Comodule k A (Fin m → k)) (v : Fin m → k) {Idx : Type*}
    (𝒢 : Idx → Set (WithConv (A →ₐ[k] k))) (h : ∀ i, LinCut τ v (𝒢 i)) :
    LinCut τ v (⋂ i, 𝒢 i) := by
  choose Φ hΦ using h
  refine ⟨⋃ i, Φ i, fun g => ?_⟩
  simp only [Set.mem_iUnion, Set.mem_iInter]
  constructor
  · intro hg i; exact (hΦ i g).mp fun φ hφ => hg φ ⟨i, hφ⟩
  · rintro hg φ ⟨i, hφ⟩; exact (hΦ i g).mpr (hg i) φ hφ

omit [IsAlgClosed k] in
/-- If `s` stabilises the line through `v`, the condition `τ(s g) v = τ(g s) v` on `g` is cut out
by linear forms in `τ(g) v`. -/
lemma linCut_commute {A : Type u} [CommRing A] [HopfAlgebra k A] {m : ℕ}
    (τ : Comodule k A (Fin m → k)) (v : Fin m → k) (s : WithConv (A →ₐ[k] k))
    (hs : s ∈ stabLineSubgroup τ v) :
    LinCut τ v {g | τ.toAutHom (s * g) v = τ.toAutHom (g * s) v} := by
  obtain ⟨c, _, hc⟩ := hs
  let D : (Fin m → k) →ₗ[k] (Fin m → k) := (τ.toAutHom s).toLinearMap - c • LinearMap.id
  have key : ∀ g, D (τ.toAutHom g v) = τ.toAutHom (s * g) v - τ.toAutHom (g * s) v := by
    intro g
    have h1 : τ.toAutHom (s * g) v = τ.toAutHom s (τ.toAutHom g v) := by rw [map_mul]; rfl
    have h2 : τ.toAutHom (g * s) v = c • τ.toAutHom g v := by
      rw [map_mul]
      change τ.toAutHom g (τ.toAutHom s v) = _
      rw [hc, map_smul]
    rw [h1, h2]; rfl
  refine ⟨Set.range fun i : Fin m => (LinearMap.proj i : (Fin m → k) →ₗ[k] k).comp D, fun g => ?_⟩
  constructor
  · intro h
    change τ.toAutHom (s * g) v = τ.toAutHom (g * s) v
    refine sub_eq_zero.mp ?_
    rw [← key]
    funext i
    exact h _ ⟨i, rfl⟩
  · rintro h φ ⟨i, rfl⟩
    change τ.toAutHom (s * g) v = τ.toAutHom (g * s) v at h
    change D (τ.toAutHom g v) i = 0
    rw [key, h, sub_self]; rfl

omit [IsAlgClosed k] in
lemma linCut_tensor {A : Type u} [CommRing A] [HopfAlgebra k A] {m₁ m₂ : ℕ}
    (τ₁ : Comodule k A (Fin m₁ → k)) (τ₂ : Comodule k A (Fin m₂ → k))
    {v₁ : Fin m₁ → k} {v₂ : Fin m₂ → k} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    {𝒢₁ 𝒢₂ : Set (WithConv (A →ₐ[k] k))} (h₁ : LinCut τ₁ v₁ 𝒢₁) (h₂ : LinCut τ₂ v₂ 𝒢₂) :
    LinCut (tensorComoduleFin τ₁ τ₂) (tensorVecFin v₁ v₂) (𝒢₁ ∩ 𝒢₂) := by
  obtain ⟨Φ₁, hΦ₁⟩ := h₁
  obtain ⟨Φ₂, hΦ₂⟩ := h₂
  let L₁ : Fin m₂ → ((Fin (m₁ * m₂) → k) →ₗ[k] (Fin m₁ → k)) := fun j =>
    LinearMap.funLeft k k (fun i => finProdFinEquiv (i, j))
  let L₂ : Fin m₁ → ((Fin (m₁ * m₂) → k) →ₗ[k] (Fin m₂ → k)) := fun i =>
    LinearMap.funLeft k k (fun j => finProdFinEquiv (i, j))
  have hL₁ : ∀ j (a : Fin m₁ → k) (b : Fin m₂ → k), L₁ j (tensorVecFin a b) = b j • a := by
    intro j a b; ext i
    simp [L₁, LinearMap.funLeft, tensorVecFin, mul_comm]
  have hL₂ : ∀ i (a : Fin m₁ → k) (b : Fin m₂ → k), L₂ i (tensorVecFin a b) = a i • b := by
    intro i a b; ext j
    simp [L₂, LinearMap.funLeft, tensorVecFin]
  refine ⟨{ψ | ∃ φ ∈ Φ₁, ∃ j, ψ = φ.comp (L₁ j)} ∪ {ψ | ∃ φ ∈ Φ₂, ∃ i, ψ = φ.comp (L₂ i)},
    fun g => ?_⟩
  rw [tensorComoduleFin_toAutHom]
  have ha : τ₁.toAutHom g v₁ ≠ 0 := fun h0 =>
    hv₁ ((τ₁.toAutHom g).injective (h0.trans (map_zero _).symm))
  have hb : τ₂.toAutHom g v₂ ≠ 0 := fun h0 =>
    hv₂ ((τ₂.toAutHom g).injective (h0.trans (map_zero _).symm))
  obtain ⟨i₀, hi₀⟩ : ∃ i, τ₁.toAutHom g v₁ i ≠ 0 := by
    by_contra h; push Not at h; exact ha (funext h)
  obtain ⟨j₀, hj₀⟩ : ∃ j, τ₂.toAutHom g v₂ j ≠ 0 := by
    by_contra h; push Not at h; exact hb (funext h)
  constructor
  · intro h
    refine ⟨(hΦ₁ g).mp fun φ hφ => ?_, (hΦ₂ g).mp fun φ hφ => ?_⟩
    · have h1 := h (φ.comp (L₁ j₀)) (Or.inl ⟨φ, hφ, j₀, rfl⟩)
      rw [LinearMap.comp_apply, hL₁, map_smul, smul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left hj₀
    · have h1 := h (φ.comp (L₂ i₀)) (Or.inr ⟨φ, hφ, i₀, rfl⟩)
      rw [LinearMap.comp_apply, hL₂, map_smul, smul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left hi₀
  · rintro ⟨hg₁, hg₂⟩ ψ (⟨φ, hφ, j, rfl⟩ | ⟨φ, hφ, i, rfl⟩)
    · rw [LinearMap.comp_apply, hL₁, map_smul, (hΦ₁ g).mpr hg₁ φ hφ, smul_zero]
    · rw [LinearMap.comp_apply, hL₂, map_smul, (hΦ₂ g).mpr hg₂ φ hφ, smul_zero]

omit [IsAlgClosed k] in
/-- If the orbit cone of `u` is projectively closed and `𝒢 ∋ 1` is cut out by linear forms, then
the cone over `{ρ(g) u | g ∈ 𝒢}` is projectively closed. -/
lemma isProjectiveClosed_of_linCut {A : Type u} [CommRing A] [HopfAlgebra k A] {m : ℕ}
    (ρ : Comodule k A (Fin m → k)) (u : Fin m → k) {𝒢 : Set (WithConv (A →ₐ[k] k))}
    (hcut : LinCut ρ u 𝒢) (h1 : (1 : WithConv (A →ₐ[k] k)) ∈ 𝒢)
    (hO : IsProjectiveClosed
      {x | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ x = c • ρ.toAutHom g u}) :
    IsProjectiveClosed
      {x | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ g ∈ 𝒢 ∧ x = c • ρ.toAutHom g u} := by
  classical
  obtain ⟨Φ, hΦ⟩ := hcut
  obtain ⟨F, hF⟩ := hO.exists_polys
  let P : ((Fin m → k) →ₗ[k] k) → MvPolynomial (Fin m) k := fun φ =>
    ∑ i, MvPolynomial.C (φ fun j => if i = j then 1 else 0) * MvPolynomial.X i
  have hP : ∀ φ x, MvPolynomial.eval x (P φ) = φ x := by
    intro φ x
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rw [LinearMap.pi_apply_eq_sum_univ φ x]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  refine ⟨⟨_, 1, 1, one_ne_zero, h1, rfl⟩, ?_, ?_, ⟨F ∪ P '' Φ, fun x hx => ?_⟩⟩
  · rintro x ⟨c, g, hc, _, rfl⟩
    exact hO.ne_zero _ ⟨c, g, hc, rfl⟩
  · rintro c hc x ⟨c', g, hc', hg, rfl⟩
    exact ⟨c * c', g, mul_ne_zero hc hc', hg, by rw [smul_smul]⟩
  · constructor
    · rintro ⟨c, g, hc, hg, rfl⟩ f (hf | ⟨φ, hφ, rfl⟩)
      · exact (hF _ hx).mp ⟨c, g, hc, rfl⟩ f hf
      · rw [hP, map_smul, (hΦ g).mpr hg φ hφ, smul_zero]
    · intro hall
      obtain ⟨c, g, hc, rfl⟩ := (hF x hx).mpr fun f hf => hall f (Or.inl hf)
      refine ⟨c, g, hc, (hΦ g).mp fun φ hφ => ?_, rfl⟩
      have h2 := hall (P φ) (Or.inr ⟨φ, hφ, rfl⟩)
      rw [hP, map_smul, smul_eq_mul] at h2
      exact (mul_eq_zero.mp h2).resolve_left hc

/-- Given representations `τ d` with `B(k)`-stable lines `k · w d` and a subset `𝒮 ⊆ B(k)`, there
is a representation with a vector `w₀` whose line has stabiliser exactly `B(k)` and for which the
condition "`τ d (s g) (w d) = τ d (g s) (w d)` for all `d` and all `s ∈ 𝒮`" on `g` is cut out by
linear forms in `ρ₁(g) w₀`. -/
lemma exists_exact_rep_linCut {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I_B : Ideal A) [I_B.IsHopfIdeal k]
    {n : ℕ} {N : Fin (n + 1) → ℕ} (τ : ∀ d, Comodule k A (Fin (N d) → k))
    (w : ∀ d, Fin (N d) → k) (hw : ∀ d, w d ≠ 0)
    (hstab : ∀ d (g : WithConv (A →ₐ[k] k)), KillsIdeal k A I_B g →
      g ∈ stabLineSubgroup (τ d) (w d))
    (𝒮 : Set (WithConv (A →ₐ[k] k))) (h𝒮 : ∀ s ∈ 𝒮, KillsIdeal k A I_B s) :
    ∃ (m : ℕ) (ρ₁ : Comodule k A (Fin m → k)) (w₀ : Fin m → k), w₀ ≠ 0 ∧
      (∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I_B g ↔ g ∈ stabLineSubgroup ρ₁ w₀) ∧
      LinCut ρ₁ w₀ {g | ∀ d, ∀ s ∈ 𝒮,
        (τ d).toAutHom (s * g) (w d) = (τ d).toAutHom (g * s) (w d)} := by
  classical
  suffices h : ∀ j : ℕ, j ≤ n + 1 →
      ∃ (m : ℕ) (ρ₁ : Comodule k A (Fin m → k)) (w₀ : Fin m → k), w₀ ≠ 0 ∧
        (∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I_B g ↔ g ∈ stabLineSubgroup ρ₁ w₀) ∧
        LinCut ρ₁ w₀ {g | ∀ d : Fin (n + 1), d.1 < j → ∀ s ∈ 𝒮,
          (τ d).toAutHom (s * g) (w d) = (τ d).toAutHom (g * s) (w d)} by
    obtain ⟨m, ρ₁, w₀, h1, h2, h3⟩ := h (n + 1) le_rfl
    refine ⟨m, ρ₁, w₀, h1, h2, ?_⟩
    convert h3 using 1
    ext g
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h d _ => h d, fun h d => h d d.2⟩
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨N₁, ρ₁, _, hchevk⟩ := chevalley_semi_invariant (k := k) (A := A) I_B
    let w₀ : Fin (N₁ + 1) → k := Pi.single (0 : Fin (N₁ + 1)) (1 : k)
    have hw₀_ne : w₀ ≠ 0 := fun h => one_ne_zero (α := k) (by simpa [w₀] using congrFun h 0)
    refine ⟨N₁ + 1, ρ₁, w₀, hw₀_ne, fun g => ?_, ?_⟩
    · rw [hchevk g]
      change _ ↔ ∃ c : k, c ≠ 0 ∧ ρ₁.toAutHom g w₀ = c • w₀
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨c, ?_, hc⟩
        intro hc0; rw [hc0, zero_smul] at hc
        exact hw₀_ne ((ρ₁.toAutHom g).injective (hc.trans (map_zero _).symm))
      · rintro ⟨c, _, hc⟩; exact ⟨c, hc⟩
    · convert linCut_univ ρ₁ w₀ using 1
      ext g; simp
  | succ j ih =>
    intro hj
    obtain ⟨m, ρ₁, w₀, h1, h2, h3⟩ := ih (by omega)
    let d₀ : Fin (n + 1) := ⟨j, by omega⟩
    have hcut : LinCut (τ d₀) (w d₀) (⋂ s : 𝒮,
        {g | (τ d₀).toAutHom (s.1 * g) (w d₀) = (τ d₀).toAutHom (g * s.1) (w d₀)}) :=
      linCut_iInter _ _ _ fun s => linCut_commute _ _ s.1 (hstab d₀ s.1 (h𝒮 s.1 s.2))
    refine ⟨m * N d₀, tensorComoduleFin ρ₁ (τ d₀), tensorVecFin w₀ (w d₀),
      tensorVecFin_ne_zero h1 (hw d₀), fun g => ?_, ?_⟩
    · rw [stabLineSubgroup_tensorVecFin ρ₁ (τ d₀) h1 (hw d₀), Subgroup.mem_inf]
      exact ⟨fun hg => ⟨(h2 g).mp hg, hstab d₀ g hg⟩, fun hg => (h2 g).mpr hg.1⟩
    · convert linCut_tensor ρ₁ (τ d₀) h1 (hw d₀) h3 hcut using 1
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]
      constructor
      · intro h
        exact ⟨fun d hd => h d (by omega), fun s hs => h d₀ (Nat.lt_succ_self j) s hs⟩
      · rintro ⟨ha, hb⟩ d hd s hs
        rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | heq
        · exact ha d hlt s hs
        · obtain rfl : d = d₀ := Fin.ext heq
          exact hb s hs

end LinCut

/-! ### Tori of a connected solvable group that agree modulo unipotent elements -/

section TwistedTori

open scoped commutatorElement

omit [IsAlgClosed k] in
lemma killsIdeal_mul_inv {A : Type u} [CommRing A] [HopfAlgebra k A] (I : Ideal A)
    [I.IsHopfIdeal k] {x y : WithConv (A →ₐ[k] k)} (hx : KillsIdeal k A I x)
    (hy : KillsIdeal k A I y) : KillsIdeal k A I (x * y⁻¹) := by
  have h := killsIdeal_kPointsPullHom_mk I (kPointLift I x hx * (kPointLift I y hy)⁻¹)
  rwa [map_mul, map_inv, kPointsPullHom_kPointLift, kPointsPullHom_kPointLift] at h

/-- Let `S` be a torus in a connected solvable subgroup `B` of `G`, and `g ∈ G(k)` such that
`g⁻¹ S g ⊆ B` and `g⁻¹ s g s⁻¹` is a unipotent element of `B` for every `s ∈ S(k)`.  Then some
`b ∈ B(k)` satisfies `b g⁻¹ s g b⁻¹ = s` for all `s ∈ S(k)`. -/
theorem exists_conj_eq_of_unipotent_twist {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A]
    (I_S : Ideal A) [I_S.IsHopfIdeal k] [IsDomain (A ⧸ I_S)]
    (hS : IsTorus k ((Spec ↧(A ⧸ I_S)).asOver (Spec ↧k)))
    (I_B : Ideal A) [I_B.IsHopfIdeal k] [IsDomain (A ⧸ I_B)]
    (hsolv : Group.IsSolvable (WithConv ((A ⧸ I_B) →ₐ[k] k))) (hBS : I_B ≤ I_S)
    (g : WithConv (A →ₐ[k] k))
    (hgB : ∀ s, KillsIdeal k A I_S s → KillsIdeal k A I_B (g⁻¹ * s * g))
    (hgU : ∀ x y : WithConv ((A ⧸ I_B) →ₐ[k] k),
      KillsIdeal k A I_S (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) y) →
      kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) x =
        g⁻¹ * kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) y * g →
      IsUnipotentPoint (x * y⁻¹)) :
    ∃ b : WithConv (A →ₐ[k] k), KillsIdeal k A I_B b ∧
      ∀ s, KillsIdeal k A I_S s → b * (g⁻¹ * s * g) * b⁻¹ = s := by
  classical
  have _ : Algebra.FiniteType k (A ⧸ I_B) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_B) Ideal.Quotient.mk_surjective
  obtain ⟨hS1_hopf, e1, _⟩ := map_mk_hopfIdeal_properties (k := k) I_B I_S hBS
  have hS1_tor : IsTorus k ((Spec ↧((A ⧸ I_B) ⧸ Ideal.map (Ideal.Quotient.mk I_B) I_S)).asOver
      (Spec ↧k)) := isTorus_of_bialgEquiv e1 hS
  obtain ⟨hS'_hopf, hS'_dom, _, hS'_kills, _, hS'_tor⟩ := conj_hopfIdeal_properties g⁻¹ I_S
  have hBS' : I_B ≤ Ideal.comap (conjAlgEquiv g⁻¹).toRingHom I_S := by
    refine le_of_forall_killsIdeal (k := k) I_B _ fun x hx => ?_
    have h2 := hgB _ ((hS'_kills x).mp hx)
    have h3 : g⁻¹ * (g⁻¹⁻¹ * x * g⁻¹) * g = x := by group
    rwa [h3] at h2
  obtain ⟨hS2_hopf, e2, _⟩ := map_mk_hopfIdeal_properties (k := k) I_B
    (Ideal.comap (conjAlgEquiv g⁻¹).toRingHom I_S) hBS'
  have hS2_tor := isTorus_of_bialgEquiv e2 (hS'_tor hS)
  obtain ⟨J₁, hJ1_hopf, hJ1_dom, hJ1_split, hJ1_le, hJ1_dim⟩ :=
    exists_maximalTorus_le_of_solvable_torus hsolv _ hS1_tor
  obtain ⟨J₂, hJ2_hopf, hJ2_dom, hJ2_split, hJ2_le, hJ2_dim⟩ :=
    exists_maximalTorus_le_of_solvable_torus hsolv _ hS2_tor
  have hJ1_tor := (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hJ1_split
  have hJ2_tor := (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hJ2_split
  obtain ⟨u, _, hu⟩ := maximalTori_conjugate_in_solvable hsolv J₁ hJ1_tor hJ1_dim J₂ hJ2_tor hJ2_dim
  have hu_kills : ∀ x : WithConv ((A ⧸ I_B) →ₐ[k] k),
      KillsIdeal k (A ⧸ I_B) J₁ x ↔ KillsIdeal k (A ⧸ I_B) J₂ (u⁻¹ * x * u) := fun x => by
    rw [← hu]; exact (conj_hopfIdeal_properties u J₂).2.2.2.1 x
  obtain ⟨_, _, _, hmul, _, _, hcomm⟩ :=
    unipotentPartIdeal_properties_of_solvable (k := k) (A := A ⧸ I_B) hsolv
  refine ⟨kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) u,
    killsIdeal_kPointsPullHom_mk I_B u, fun s hs => ?_⟩
  have hsB : KillsIdeal k A I_B s := fun a ha => hs a (hBS ha)
  obtain ⟨sb, hsb_pull⟩ : ∃ sb, kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) sb = s :=
    ⟨kPointLift I_B s hsB, kPointsPullHom_kPointLift I_B s hsB⟩
  obtain ⟨sb', hsb'_pull⟩ : ∃ sb', kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) sb' =
      g⁻¹ * s * g :=
    ⟨kPointLift I_B _ (hgB s hs), kPointsPullHom_kPointLift I_B _ (hgB s hs)⟩
  have hsb : KillsIdeal k (A ⧸ I_B) J₁ sb := fun a ha =>
    (killsIdeal_map_mk_iff I_B I_S sb).mpr (by rw [hsb_pull]; exact hs) a (hJ1_le ha)
  have hsb' : KillsIdeal k (A ⧸ I_B) J₂ sb' := fun a ha =>
    (killsIdeal_map_mk_iff I_B _ sb').mpr (by
      rw [hsb'_pull]
      refine (hS'_kills _).mpr ?_
      have h3 : g⁻¹⁻¹ * (g⁻¹ * s * g) * g⁻¹ = s := by group
      rw [h3]; exact hs) a (hJ2_le ha)
  have ht : KillsIdeal k (A ⧸ I_B) J₁ (u * sb' * u⁻¹) := (hu_kills _).mpr (by
    have h3 : u⁻¹ * (u * sb' * u⁻¹) * u = sb' := by group
    rw [h3]; exact hsb')
  have hx_ss : IsSemisimplePoint (u * sb' * u⁻¹ * sb⁻¹) :=
    isSemisimplePoint_of_killsIdeal_isTorus J₁ hJ1_tor (killsIdeal_mul_inv J₁ ht hsb)
  have hx_un : IsUnipotentPoint (u * sb' * u⁻¹ * sb⁻¹) := by
    have h3 : u * sb' * u⁻¹ * sb⁻¹ = ⁅u, sb'⁆ * (sb' * sb⁻¹) := by
      rw [commutatorElement_def]; group
    rw [h3]
    exact hmul _ _ (hcomm u sb') (hgU sb' sb (by rw [hsb_pull]; exact hs) (by rw [hsb'_pull, hsb_pull]))
  have h1 := eq_one_of_isSemisimplePoint_of_isUnipotentPoint hx_ss hx_un
  have h2 : u * sb' * u⁻¹ = sb := by rwa [mul_inv_eq_one] at h1
  have h3 := congrArg (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B)) h2
  rw [map_mul, map_mul, map_inv, hsb'_pull, hsb_pull] at h3
  exact h3

end TwistedTori

/-! ### `B ∩ C_G(S)` is a Borel subgroup of `C_G(S)` -/

section TorusCentralizerBorel

/-- **Key step.**  Let `S ⊆ B` be a torus in a Borel subgroup of `G`, and `Q` a connected solvable
subgroup with `S ⊆ Q ⊆ C_G(S)`.  Then some `l ∈ C_G(S)(k)` satisfies `l⁻¹ Q(k) l ⊆ B(k)`. -/
theorem exists_centralizer_conj_into_borel {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (I_S : Ideal A) [I_S.IsHopfIdeal k] [IsDomain (A ⧸ I_S)]
    (hS : IsTorus k ((Spec ↧(A ⧸ I_S)).asOver (Spec ↧k)))
    (I_B : Ideal A) (hB : IsBorelIdeal k A I_B) (hBS : I_B ≤ I_S)
    (I_Q : Ideal A) [I_Q.IsHopfIdeal k] [IsDomain (A ⧸ I_Q)]
    (hQ_solv : Group.IsSolvable (WithConv ((A ⧸ I_Q) →ₐ[k] k)))
    (hQL : centralizerIdeal k A I_S ≤ I_Q) (hQS : I_Q ≤ I_S) :
    ∃ l : WithConv (A →ₐ[k] k), KillsIdeal k A (centralizerIdeal k A I_S) l ∧
      ∀ x, KillsIdeal k A I_Q x → KillsIdeal k A I_B (l⁻¹ * x * l) := by
  classical
  obtain ⟨hB_hopf, hB_dom, hB_solv, _⟩ := id hB
  have _ : Algebra.FiniteType k (A ⧸ I_Q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Q) Ideal.Quotient.mk_surjective
  obtain ⟨n, N, τ, w, hw, hstab, hunip⟩ := exists_eigen_reps_detecting_unipotent I_B hB_solv
  let 𝒮 : Set (WithConv (A →ₐ[k] k)) := {s | KillsIdeal k A I_S s}
  have h𝒮 : ∀ s ∈ 𝒮, KillsIdeal k A I_B s := fun s hs a ha => hs a (hBS ha)
  obtain ⟨m, ρ₁, w₀, hw₀, hstab₁, hcut₁⟩ := exists_exact_rep_linCut I_B τ w hw hstab 𝒮 h𝒮
  obtain ⟨mF, _, ρF, v₀, hv₀, hstabX, hO⟩ :=
    exists_closed_orbit_tensor_with_borel I_B hB ρ₁ w₀ hw₀ hstab₁
  let ρX := tensorComoduleFin ρF ρ₁
  let u := tensorVecFin v₀ w₀
  let 𝒢 : Set (WithConv (A →ₐ[k] k)) := {g | ∀ d, ∀ s ∈ 𝒮,
    (τ d).toAutHom (s * g) (w d) = (τ d).toAutHom (g * s) (w d)}
  have hcut : LinCut ρX u 𝒢 := by
    have h := linCut_tensor ρF ρ₁ hv₀ hw₀ (linCut_univ ρF v₀) hcut₁
    rwa [Set.univ_inter] at h
  have h1 : (1 : WithConv (A →ₐ[k] k)) ∈ 𝒢 := fun d s _ => by rw [mul_one, one_mul]
  have hZ := isProjectiveClosed_of_linCut ρX u hcut h1 hO
  have hT : ∀ d (a b : WithConv (A →ₐ[k] k)) (v : Fin (N d) → k),
      (τ d).toAutHom (a * b) v = (τ d).toAutHom a ((τ d).toAutHom b v) := fun d a b v => by
    rw [map_mul]; rfl
  have hX : ∀ (a b : WithConv (A →ₐ[k] k)) (v : Fin (mF * m) → k),
      ρX.toAutHom (a * b) v = ρX.toAutHom a (ρX.toAutHom b v) := fun a b v => by
    rw [map_mul]; rfl
  have hcomm : ∀ q, KillsIdeal k A I_Q q → ∀ s ∈ 𝒮, q * s = s * q := by
    intro q hq s hs
    have hqL : KillsIdeal k A (centralizerIdeal k A I_S) q := fun a ha => hq a (hQL ha)
    have h := (killsIdeal_centralizerIdeal_kPoints_iff k A I_S q).mp hqL s hs
    calc q * s = (q * s * q⁻¹) * q := by group
      _ = s * q := by rw [h]
  have h𝒢 : ∀ q, KillsIdeal k A I_Q q → ∀ g ∈ 𝒢, q * g ∈ 𝒢 := by
    intro q hq g hg d s hs
    have e1 : s * (q * g) = q * (s * g) := by rw [← mul_assoc, ← hcomm q hq s hs, mul_assoc]
    rw [e1, hT, hg d s hs, ← hT, mul_assoc]
  let σ : Comodule k (A ⧸ I_Q) (Fin (mF * m) → k) :=
    comoduleMap ρX (Bialgebra.Quotient.mkBialgHom I_Q)
  have hσ : ∀ (y : WithConv ((A ⧸ I_Q) →ₐ[k] k)) (v : Fin (mF * m) → k), σ.toAutHom y v =
      ρX.toAutHom (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_Q) y) v :=
    fun y v => comoduleMap_toAutHom ρX _ y v
  have hZinv : ∀ (y : WithConv ((A ⧸ I_Q) →ₐ[k] k)) (x : Fin (mF * m) → k),
      x ∈ {x | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ g ∈ 𝒢 ∧ x = c • ρX.toAutHom g u} →
      σ.toAutHom y x ∈
        {x | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ g ∈ 𝒢 ∧ x = c • ρX.toAutHom g u} := by
    rintro y x ⟨c, g, hc, hg, rfl⟩
    refine ⟨c, kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_Q) y * g, hc,
      h𝒢 _ (killsIdeal_kPointsPullHom_mk I_Q y) g hg, ?_⟩
    rw [hσ, map_smul, hX]
  obtain ⟨x, ⟨c, g, hc, hg, rfl⟩, hfix⟩ := borel_fixed_point hQ_solv σ hZ hZinv
  have hgQ : ∀ q, KillsIdeal k A I_Q q → KillsIdeal k A I_B (g⁻¹ * q * g) := by
    intro q hq
    obtain ⟨y, hy⟩ := exists_kPointsPullHom_mk_eq I_Q hq
    obtain ⟨c', hc', h⟩ := hfix y
    rw [hσ, hy, map_smul] at h
    have h2 : ρX.toAutHom q (ρX.toAutHom g u) = c' • ρX.toAutHom g u :=
      smul_right_injective _ hc (by
        change c • ρX.toAutHom q (ρX.toAutHom g u) = c • c' • ρX.toAutHom g u
        rw [h, smul_comm])
    refine (hstabX _).mpr ⟨c', hc', ?_⟩
    change ρX.toAutHom (g⁻¹ * q * g) u = c' • u
    rw [mul_assoc, hX, hX, h2, map_smul, ← hX, inv_mul_cancel, map_one]; rfl
  obtain ⟨b, hb, hbs⟩ := exists_conj_eq_of_unipotent_twist I_S hS I_B hB_solv hBS g
    (fun s hs => hgQ s (fun a ha => hs a (hQS ha)))
    (by
      intro x y hy hxy
      apply hunip
      intro d
      have hs : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) y ∈ 𝒮 := hy
      obtain ⟨c1, _, hc1⟩ := (stabLineSubgroup (τ d) (w d)).inv_mem (hstab d _ (h𝒮 _ hs))
      have h3 : (τ d).toAutHom (g⁻¹ * kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) y * g)
          (w d) = (τ d).toAutHom (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) y)
          (w d) := by
        rw [mul_assoc, hT, hg d _ hs, ← hT, ← mul_assoc, inv_mul_cancel, one_mul]
      rw [map_mul, map_inv, hxy, hT, hc1, map_smul, h3, ← map_smul, ← hc1, ← hT, mul_inv_cancel,
        map_one]
      rfl)
  refine ⟨g * b⁻¹, ?_, fun x hx => ?_⟩
  · rw [killsIdeal_centralizerIdeal_kPoints_iff]
    intro s hs
    have h := hbs s hs
    conv_lhs => rw [← h]
    group
  · have h2 : (g * b⁻¹)⁻¹ * x * (g * b⁻¹) = b * (g⁻¹ * x * g) * b⁻¹ := by group
    rw [h2]
    exact killsIdeal_mul_inv I_B (killsIdeal_mul_of_isHopfIdeal I_B hb (hgQ x hx)) hb

omit [IsAlgClosed k] in
/-- Precomposition with a bialgebra homomorphism, as a group homomorphism on `T`-points. -/
noncomputable def tPointsPullHom {B A : Type u} [CommRing B] [HopfAlgebra k B]
    [CommRing A] [HopfAlgebra k A] (f : B →ₐc[k] A) (T : Type u) [CommRing T] [Algebra k T] :
    WithConv (A →ₐ[k] T) →* WithConv (B →ₐ[k] T) where
  toFun g := WithConv.toConv (g.ofConv.comp f.toAlgHom)
  map_one' := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
    change algebraMap k T (Coalgebra.counit (R := k) (f b)) =
      algebraMap k T (Coalgebra.counit (R := k) b)
    exact congrArg _ (LinearMap.congr_fun f.counit_comp b)
  map_mul' g₁ g₂ := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
    have h1 := LinearMap.congr_fun f.map_comp_comul b
    simp only [LinearMap.comp_apply] at h1
    change (TensorProduct.map f.toLinearMap f.toLinearMap) (Coalgebra.comul (R := k) b) =
      Coalgebra.comul (R := k) (f b) at h1
    change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map g₁.ofConv g₂.ofConv)
      (Coalgebra.comul (R := k) (f b))) =
      (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map (g₁.ofConv.comp f.toAlgHom)
        (g₂.ofConv.comp f.toAlgHom)) (Coalgebra.comul (R := k) b))
    rw [← h1]
    have h2 : (Algebra.TensorProduct.lmul' k (S := T)).toLinearMap ∘ₗ
        (TensorProduct.map g₁.ofConv.toLinearMap g₂.ofConv.toLinearMap ∘ₗ
          TensorProduct.map f.toLinearMap f.toLinearMap) =
        (Algebra.TensorProduct.lmul' k (S := T)).toLinearMap ∘ₗ
          TensorProduct.map (g₁.ofConv.comp f.toAlgHom).toLinearMap
            (g₂.ofConv.comp f.toAlgHom).toLinearMap := by
      apply TensorProduct.ext'; intro x y; rfl
    exact LinearMap.congr_fun h2 (Coalgebra.comul (R := k) b)

omit [IsAlgClosed k] in
/-- The scheme-theoretic centralizer of `S` in a closed subgroup `B ⊇ S` is `B ∩ C_G(S)`:
the image of the centralizer ideal of `I_S` in `A ⧸ I_B` is the centralizer ideal of the image. -/
lemma map_mk_centralizerIdeal {A : Type u} [CommRing A] [HopfAlgebra k A] (I_B I_S : Ideal A)
    [I_B.IsHopfIdeal k] (hBS : I_B ≤ I_S) :
    Ideal.map (Ideal.Quotient.mk I_B) (centralizerIdeal k A I_S) =
      centralizerIdeal k (A ⧸ I_B) (Ideal.map (Ideal.Quotient.mk I_B) I_S) := by
  let π : A →ₐc[k] (A ⧸ I_B) := Bialgebra.Quotient.mkBialgHom I_B
  have hpull_inj : ∀ (T : Type u) [CommRing T] [Algebra k T],
      Function.Injective (tPointsPullHom π T) := by
    intro T _ _ x y hxy
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact AlgHom.congr_fun (congrArg WithConv.ofConv hxy) a
  have hmapkill : ∀ (X : Ideal A) (T : Type u) [CommRing T] [Algebra k T]
      (g : WithConv ((A ⧸ I_B) →ₐ[k] T)),
      KillsIdeal k (A ⧸ I_B) (Ideal.map (Ideal.Quotient.mk I_B) X) g ↔
        KillsIdeal k A X (tPointsPullHom π T g) := by
    intro X T _ _ g
    constructor
    · intro h a ha; exact h _ (Ideal.mem_map_of_mem _ ha)
    · intro h z hz
      obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hz
      exact h a ha
  have key : ∀ (T : Type u) [CommRing T] [Algebra k T] (g : WithConv ((A ⧸ I_B) →ₐ[k] T)),
      KillsIdeal k (A ⧸ I_B) (Ideal.map (Ideal.Quotient.mk I_B) (centralizerIdeal k A I_S)) g ↔
      KillsIdeal k (A ⧸ I_B)
        (centralizerIdeal k (A ⧸ I_B) (Ideal.map (Ideal.Quotient.mk I_B) I_S)) g := by
    intro T _ _ g
    rw [hmapkill, killsIdeal_centralizerIdeal_iff, killsIdeal_centralizerIdeal_iff]
    constructor
    · intro h T' _ _ ψ hbar hh
      apply hpull_inj T'
      have h2 := h T' ψ (tPointsPullHom π T' hbar) ((hmapkill I_S T' hbar).mp hh)
      rw [map_mul, map_mul, map_inv]
      exact h2
    · intro h T' _ _ ψ h' hh'
      have hB' : KillsIdeal k A I_B h' := fun a ha => hh' a (hBS ha)
      let hbar : WithConv ((A ⧸ I_B) →ₐ[k] T') :=
        WithConv.toConv (Ideal.Quotient.liftₐ I_B h'.ofConv hB')
      have hpb : tPointsPullHom π T' hbar = h' := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
      have h2 := congrArg (tPointsPullHom π T')
        (h T' ψ hbar ((hmapkill I_S T' hbar).mpr (by rw [hpb]; exact hh')))
      rw [map_mul, map_mul, map_inv, hpb] at h2
      exact h2
  apply le_antisymm
  · intro z hz
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      ((key _ (WithConv.toConv (Ideal.Quotient.mkₐ k _))).mpr
        (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx) z hz)
  · intro z hz
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      ((key _ (WithConv.toConv (Ideal.Quotient.mkₐ k _))).mp
        (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx) z hz)

omit [IsAlgClosed k] in
lemma algDim_quotient_mono {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    {I J : Ideal A} (hIJ : I ≤ J) (hJ : J ≠ ⊤) : algDim (A ⧸ J) ≤ algDim (A ⧸ I) := by
  have _ : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top hJ hIJ)
  have _ : Algebra.FiniteType k (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  have hne : J.map (Ideal.Quotient.mk I) ≠ ⊤ := fun h => hJ (by
    have h1 := congrArg (Ideal.comap (Ideal.Quotient.mk I)) h
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, Ideal.comap_top, sup_eq_left.mpr hIJ] at h1
    exact h1)
  have h := algDim_quotient_le (k := k) (J.map (Ideal.Quotient.mk I)) hne
  rwa [algDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hIJ)] at h

omit [IsAlgClosed k] in
/-- Prime ideals `I ≤ J` with `dim A ⧸ I ≤ dim A ⧸ J` are equal. -/
lemma le_of_le_of_algDim_le {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    {I J : Ideal A} [IsDomain (A ⧸ I)] (hIJ : I ≤ J) (hJ : J ≠ ⊤)
    (hdim : algDim (A ⧸ I) ≤ algDim (A ⧸ J)) : J ≤ I := by
  have _ : Algebra.FiniteType k (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  have hne : J.map (Ideal.Quotient.mk I) ≠ ⊤ := fun h => hJ (by
    have h1 := congrArg (Ideal.comap (Ideal.Quotient.mk I)) h
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, Ideal.comap_top, sup_eq_left.mpr hIJ] at h1
    exact h1)
  have heq : algDim ((A ⧸ I) ⧸ J.map (Ideal.Quotient.mk I)) = algDim (A ⧸ I) := by
    rw [algDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hIJ)]
    exact le_antisymm (algDim_quotient_mono (k := k) hIJ hJ) hdim
  have hbot := eq_bot_of_algDim_quotient_eq (k := k) hne heq
  intro a ha
  have h1 : Ideal.Quotient.mk I a ∈ J.map (Ideal.Quotient.mk I) := Ideal.mem_map_of_mem _ ha
  rw [hbot] at h1
  exact Ideal.Quotient.eq_zero_iff_mem.mp h1

/-- For a torus `S` in a connected solvable closed subgroup `B` of `G`, the ideal
`I_{C_G(S)} + I_B` of `B ∩ C_G(S)` is a prime Hopf ideal with solvable group of points:
`B ∩ C_G(S) = C_B(S)` is smooth, connected and solvable. -/
lemma sup_centralizerIdeal_properties {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A]
    (I_S : Ideal A) [I_S.IsHopfIdeal k] (hS : IsTorus k ((Spec ↧(A ⧸ I_S)).asOver (Spec ↧k)))
    (I_B : Ideal A) [I_B.IsHopfIdeal k] [IsDomain (A ⧸ I_B)]
    (hB_solv : Group.IsSolvable (WithConv ((A ⧸ I_B) →ₐ[k] k))) (hBS : I_B ≤ I_S) :
    ∃ (_ : (centralizerIdeal k A I_S ⊔ I_B).IsHopfIdeal k),
      IsDomain (A ⧸ (centralizerIdeal k A I_S ⊔ I_B)) ∧
      Group.IsSolvable (WithConv ((A ⧸ (centralizerIdeal k A I_S ⊔ I_B)) →ₐ[k] k)) := by
  have _ : Algebra.FiniteType k (A ⧸ I_B) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_B) Ideal.Quotient.mk_surjective
  obtain ⟨hS1_hopf, e1, _⟩ := map_mk_hopfIdeal_properties (k := k) I_B I_S hBS
  have hS1_tor : IsTorus k ((Spec ↧((A ⧸ I_B) ⧸ Ideal.map (Ideal.Quotient.mk I_B) I_S)).asOver
      (Spec ↧k)) := isTorus_of_bialgEquiv e1 hS
  have hC_dom : IsDomain ((A ⧸ I_B) ⧸
      centralizerIdeal k (A ⧸ I_B) (Ideal.map (Ideal.Quotient.mk I_B) I_S)) :=
    isDomain_centralizer_of_isTorus _ hS1_tor
  have hK : Ideal.comap (Ideal.Quotient.mk I_B)
      (centralizerIdeal k (A ⧸ I_B) (Ideal.map (Ideal.Quotient.mk I_B) I_S)) =
      centralizerIdeal k A I_S ⊔ I_B := by
    rw [← map_mk_centralizerIdeal I_B I_S hBS,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
  have hP : ∃ (_ : (Ideal.comap (Ideal.Quotient.mk I_B)
      (centralizerIdeal k (A ⧸ I_B) (Ideal.map (Ideal.Quotient.mk I_B) I_S))).IsHopfIdeal k),
      IsDomain (A ⧸ Ideal.comap (Ideal.Quotient.mk I_B)
        (centralizerIdeal k (A ⧸ I_B) (Ideal.map (Ideal.Quotient.mk I_B) I_S))) ∧
      Group.IsSolvable (WithConv ((A ⧸ Ideal.comap (Ideal.Quotient.mk I_B)
        (centralizerIdeal k (A ⧸ I_B) (Ideal.map (Ideal.Quotient.mk I_B) I_S))) →ₐ[k] k)) := by
    obtain ⟨h1, e, _⟩ := comap_mk_hopfIdeal_properties (k := k) I_B
      (centralizerIdeal k (A ⧸ I_B) (Ideal.map (Ideal.Quotient.mk I_B) I_S))
    refine ⟨h1, Function.Injective.isDomain e.toAlgEquiv.toRingEquiv.toRingHom
      e.toAlgEquiv.injective, isSolvable_of_forall_killsIdeal _ I_B hB_solv fun g hg a ha => ?_⟩
    refine hg a ?_
    change Ideal.Quotient.mk I_B a ∈
      centralizerIdeal k (A ⧸ I_B) (Ideal.map (Ideal.Quotient.mk I_B) I_S)
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact Ideal.zero_mem _
  rwa [hK] at hP

/-- **`B ∩ C_G(S)` is a Borel subgroup of `C_G(S)`** (Borel, *Linear Algebraic Groups*, 11.15;
Humphreys, *Linear Algebraic Groups*, 22.4).  Let `G = Spec A` be a connected affine algebraic
group over `k = k̄`, `S` a torus of `G` and `B` a Borel subgroup containing `S`.  Then the image
of `I_B` in the coordinate ring `A ⧸ centralizerIdeal k A I_S` of `C_G(S)` is a Borel ideal. -/
theorem isBorelIdeal_map_centralizerIdeal {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (I_S : Ideal A) [I_S.IsHopfIdeal k] [IsDomain (A ⧸ I_S)]
    (hS : IsTorus k ((Spec ↧(A ⧸ I_S)).asOver (Spec ↧k)))
    (I_B : Ideal A) (hB : IsBorelIdeal k A I_B) (hBS : I_B ≤ I_S) :
    IsBorelIdeal k (A ⧸ centralizerIdeal k A I_S)
      (Ideal.map (Ideal.Quotient.mk (centralizerIdeal k A I_S)) I_B) := by
  classical
  obtain ⟨hB_hopf, hB_dom, hB_solv, _⟩ := id hB
  have hLS : centralizerIdeal k A I_S ≤ I_S := centralizerIdeal_le_self_of_isTorus I_S hS
  obtain ⟨hK_hopf, hK_dom, hK_solv⟩ := sup_centralizerIdeal_properties I_S hS I_B hB_solv hBS
  have hLK : centralizerIdeal k A I_S ≤ centralizerIdeal k A I_S ⊔ I_B := le_sup_left
  have hmap : Ideal.map (Ideal.Quotient.mk (centralizerIdeal k A I_S)) I_B =
      Ideal.map (Ideal.Quotient.mk (centralizerIdeal k A I_S)) (centralizerIdeal k A I_S ⊔ I_B) := by
    rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq]
  rw [hmap]
  obtain ⟨hKb_hopf, eK, _⟩ := map_mk_hopfIdeal_properties (k := k) _ _ hLK
  refine ⟨hKb_hopf, Function.Injective.isDomain eK.toAlgEquiv.toRingEquiv.toRingHom
    eK.toAlgEquiv.injective, isSolvable_of_bialgEquiv eK hK_solv, ?_⟩
  intro J _ _ hJ_solv hJ_le
  obtain ⟨hQ_hopf, eQ, _⟩ := comap_mk_hopfIdeal_properties (k := k) (centralizerIdeal k A I_S) J
  have hQ_dom : IsDomain (A ⧸ Ideal.comap (Ideal.Quotient.mk (centralizerIdeal k A I_S)) J) :=
    Function.Injective.isDomain eQ.toAlgEquiv.toRingEquiv.toRingHom eQ.toAlgEquiv.injective
  have hQ_solv := isSolvable_of_bialgEquiv eQ hJ_solv
  have hLQ : centralizerIdeal k A I_S ≤
      Ideal.comap (Ideal.Quotient.mk (centralizerIdeal k A I_S)) J := fun a ha => by
    change Ideal.Quotient.mk (centralizerIdeal k A I_S) a ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact J.zero_mem
  have hQK : Ideal.comap (Ideal.Quotient.mk (centralizerIdeal k A I_S)) J ≤
      centralizerIdeal k A I_S ⊔ I_B := by
    intro a ha
    have h1 : Ideal.Quotient.mk (centralizerIdeal k A I_S) a ∈
        Ideal.map (Ideal.Quotient.mk (centralizerIdeal k A I_S)) (centralizerIdeal k A I_S ⊔ I_B) :=
      hJ_le ha
    obtain ⟨a', ha', heq⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h1
    have hsub : a - a' ∈ centralizerIdeal k A I_S :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, heq, sub_self])
    have h2 : a = (a - a') + a' := by ring
    rw [h2]; exact Ideal.add_mem _ (hLK hsub) ha'
  have hKS : centralizerIdeal k A I_S ⊔ I_B ≤ I_S := sup_le hLS hBS
  obtain ⟨l, hl, hlQ⟩ := exists_centralizer_conj_into_borel I_S hS I_B hB hBS _ hQ_solv hLQ
    (hQK.trans hKS)
  obtain ⟨hK'_hopf, hK'_dom, hK'_dim, hK'_kills, _, _⟩ :=
    conj_hopfIdeal_properties l (centralizerIdeal k A I_S ⊔ I_B)
  have hK'Q : Ideal.comap (conjAlgEquiv l).toRingHom (centralizerIdeal k A I_S ⊔ I_B) ≤
      Ideal.comap (Ideal.Quotient.mk (centralizerIdeal k A I_S)) J := by
    refine le_of_forall_killsIdeal (k := k) _ _ fun x hx => (hK'_kills x).mpr ?_
    have hxL : KillsIdeal k A (centralizerIdeal k A I_S) x := fun a ha => hx a (hLQ ha)
    have h1 : KillsIdeal k A (centralizerIdeal k A I_S) (1 : WithConv (A →ₐ[k] k)) := by
      have h := killsIdeal_mul_inv _ hl hl
      rwa [mul_inv_cancel] at h
    have h2 : KillsIdeal k A (centralizerIdeal k A I_S) l⁻¹ := by
      have h := killsIdeal_mul_inv _ h1 hl
      rwa [one_mul] at h
    have h3 : KillsIdeal k A (centralizerIdeal k A I_S) (l⁻¹ * x * l) :=
      killsIdeal_mul_of_isHopfIdeal _ (killsIdeal_mul_of_isHopfIdeal _ h2 hxL) hl
    intro a ha
    obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.mp ha
    rw [map_add, h3 i hi, hlQ x hx j hj, add_zero]
  have hQ_ne : Ideal.comap (Ideal.Quotient.mk (centralizerIdeal k A I_S)) J ≠ ⊤ :=
    ((Ideal.Quotient.isDomain_iff_prime _).mp hQ_dom).ne_top
  have hK_ne : centralizerIdeal k A I_S ⊔ I_B ≠ ⊤ :=
    ((Ideal.Quotient.isDomain_iff_prime _).mp hK_dom).ne_top
  have hKQ : centralizerIdeal k A I_S ⊔ I_B ≤
      Ideal.comap (Ideal.Quotient.mk (centralizerIdeal k A I_S)) J :=
    le_of_le_of_algDim_le (k := k) hQK hK_ne (by
      have h := algDim_quotient_mono (k := k) hK'Q hQ_ne
      rwa [hK'_dim] at h)
  exact le_antisymm hJ_le (Ideal.map_le_iff_le_comap.mpr hKQ)

end TorusCentralizerBorel

/-! ### `C_G(S)` is connected reductive -/

section TorusCentralizerReductive

/-- A connected solvable normal closed subgroup lies in every Borel subgroup. -/
lemma isBorelIdeal_le_of_isNormal {C : Type u} [CommRing C] [IsDomain C] [HopfAlgebra k C]
    [Algebra.FiniteType k C] (I_V : Ideal C) [I_V.IsHopfIdeal k] [IsDomain (C ⧸ I_V)]
    (hV_solv : Group.IsSolvable (WithConv ((C ⧸ I_V) →ₐ[k] k)))
    (hn : (ClosedSubgroupScheme.ofHopfIdeal k C I_V).IsNormal)
    (I_B : Ideal C) (hB : IsBorelIdeal k C I_B) : I_B ≤ I_V := by
  obtain ⟨I₁, hB₁, h₁⟩ := exists_borelIdeal_le_of_solvable I_V hV_solv
  obtain ⟨g, hg⟩ := borelIdeals_conjugate hB₁ hB
  rw [← hg]
  obtain ⟨_, hd, _, hk, _, _⟩ := conj_hopfIdeal_properties g I_V
  have hle : Ideal.comap (conjAlgEquiv g).toRingHom I_V ≤ I_V :=
    le_of_forall_killsIdeal (k := k) _ _ fun x hx => (hk x).mpr (by
      have h := killsIdeal_conj_of_isNormal I_V hn g⁻¹ hx
      rwa [inv_inv] at h)
  exact fun a ha => hle (show conjAlgEquiv g a ∈ I_V from h₁ ha)

/-- **Centralizers of tori in connected reductive groups are connected reductive.**
Let `G = Spec A` be a connected reductive group over `k = k̄` and `S` a torus of `G`.  Then
`C_G(S) = Spec (A ⧸ centralizerIdeal k A I_S)` is connected and reductive. -/
theorem isReductive_centralizer_of_isTorus {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (I_S : Ideal A) [I_S.IsHopfIdeal k] [IsDomain (A ⧸ I_S)]
    (hS : IsTorus k ((Spec ↧(A ⧸ I_S)).asOver (Spec ↧k))) :
    IsDomain (A ⧸ centralizerIdeal k A I_S) ∧
      IsReductive k ((Spec ↧(A ⧸ centralizerIdeal k A I_S)).asOver (Spec ↧k)) := by
  have hL_dom : IsDomain (A ⧸ centralizerIdeal k A I_S) := isDomain_centralizer_of_isTorus I_S hS
  refine ⟨hL_dom, ?_⟩
  have _ : Algebra.FiniteType k (A ⧸ centralizerIdeal k A I_S) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  rw [isReductive_iff_unipotentRadical_trivial]
  obtain ⟨hV_dom, hV_norm, hV_unip, _⟩ :=
    unipotentRadical_spec (k := k) (A := A ⧸ centralizerIdeal k A I_S)
  have _ : Algebra.FiniteType k ((A ⧸ centralizerIdeal k A I_S) ⧸
      unipotentRadicalIdeal k (A ⧸ centralizerIdeal k A I_S)) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have hV_unip' : IsUnipotent k ((Spec ↧((A ⧸ centralizerIdeal k A I_S) ⧸
      unipotentRadicalIdeal k (A ⧸ centralizerIdeal k A I_S))).asOver (Spec ↧k)) := hV_unip
  have hV_solv := isSolvable_of_isUnipotent hV_unip'
  obtain ⟨I_T, hT_hopf, hT_dom, hT_tor, hT_le, hT_max⟩ := exists_maximalTorus_le I_S hS
  obtain ⟨hU_hopf, eU, _⟩ := comap_mk_hopfIdeal_properties (k := k) (centralizerIdeal k A I_S)
    (unipotentRadicalIdeal k (A ⧸ centralizerIdeal k A I_S))
  have hU_dom : IsDomain (A ⧸ Ideal.comap (Ideal.Quotient.mk (centralizerIdeal k A I_S))
      (unipotentRadicalIdeal k (A ⧸ centralizerIdeal k A I_S))) :=
    Function.Injective.isDomain eU.toAlgEquiv.toRingEquiv.toRingHom eU.toAlgEquiv.injective
  have hU_unip : IsUnipotent k ((Spec ↧(A ⧸ Ideal.comap
      (Ideal.Quotient.mk (centralizerIdeal k A I_S))
      (unipotentRadicalIdeal k (A ⧸ centralizerIdeal k A I_S)))).asOver (Spec ↧k)) := by
    have : IsClosedImmersion (ofBialgHom eU.symm.toBialgHom).left :=
      isClosedImmersion_ofBialgHom_of_surjective _ eU.symm.surjective
    exact isUnipotent_of_closedImmersion (ofBialgHom eU.symm.toBialgHom) hV_unip'
  have hU_le : ∀ I_B : Ideal A, IsBorelIdeal k A I_B → I_B ≤ I_T →
      I_B ≤ Ideal.comap (Ideal.Quotient.mk (centralizerIdeal k A I_S))
        (unipotentRadicalIdeal k (A ⧸ centralizerIdeal k A I_S)) := by
    intro I_B hB hBT
    have hK := isBorelIdeal_map_centralizerIdeal I_S hS I_B hB (hBT.trans hT_le)
    have h := isBorelIdeal_le_of_isNormal _ hV_solv hV_norm _ hK
    exact fun a ha => h (Ideal.mem_map_of_mem _ ha)
  have htriv := luna_unipotent_eq_trivial_of_isReductive hred I_T hT_tor hT_max _ hU_unip hU_le
  apply le_antisymm
  · intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    have ha : a ∈ RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom := by rw [← htriv]; exact hz
    exact ha
  · intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    have ha : a ∈ Ideal.comap (Ideal.Quotient.mk (centralizerIdeal k A I_S))
        (unipotentRadicalIdeal k (A ⧸ centralizerIdeal k A I_S)) := by rw [htriv]; exact hz
    exact ha

end TorusCentralizerReductive

/-! ### Levi subgroups `L_G(c)` are centralizers of tori -/

section LeviCentralizer

omit [IsAlgClosed k] in
/-- Transport of "connected reductive" along an equality of Hopf ideals. -/
lemma isReductive_quotient_of_eq {A : Type u} [CommRing A] [HopfAlgebra k A]
    (I J : Ideal A) [I.IsHopfIdeal k] [J.IsHopfIdeal k] (h : I = J)
    (hI : IsDomain (A ⧸ I) ∧ IsReductive k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) :
    IsDomain (A ⧸ J) ∧ IsReductive k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) := by
  subst h; exact hI

/-- A connected closed subgroup of a torus is a torus. -/
lemma isTorus_of_le_of_isTorus {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I_T I_S : Ideal A) [I_T.IsHopfIdeal k] [I_S.IsHopfIdeal k]
    [IsDomain (A ⧸ I_S)] (hT : IsTorus k ((Spec ↧(A ⧸ I_T)).asOver (Spec ↧k))) (hTS : I_T ≤ I_S) :
    IsTorus k ((Spec ↧(A ⧸ I_S)).asOver (Spec ↧k)) := by
  have _ : Algebra.FiniteType k (A ⧸ I_S) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have hkT : ∀ x : WithConv ((A ⧸ I_S) →ₐ[k] k),
      KillsIdeal k A I_T (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_S) x) :=
    fun x a ha => killsIdeal_kPointsPullHom_mk I_S x a (hTS ha)
  refine (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr
    (isSplitTorus_of_comm_connected_semisimple (fun x y => ?_) (fun x => ?_))
  · apply kPointsPullHom_mk_injective I_S
    rw [map_mul, map_mul]
    exact mul_comm_of_killsIdeal_isTorus I_T hT (hkT x) (hkT y)
  · have h := isSemisimplePoint_of_killsIdeal_isTorus I_T hT (hkT x)
    have hsurj : Function.Surjective (Bialgebra.Quotient.mkBialgHom (R := k) I_S) := fun z => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨a, rfl⟩
    exact isSemisimplePoint_of_kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) I_S) hsurj h

/-- Let `I_S` be the ideal of elements of `A` killed by `c^* : A → k[t, t⁻¹]`, for a cocharacter
`c` of the connected group `G = Spec A`.  If `I_S` is a prime Hopf ideal, then `Spec (A ⧸ I_S)`
is a torus and its centralizer is `L_G(c)`. -/
lemma isTorus_and_centralizerIdeal_eq_dynamicLeviIdeal {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (I_S : Ideal A) [I_S.IsHopfIdeal k] [IsDomain (A ⧸ I_S)]
    (hmem : ∀ a, a ∈ I_S ↔ cocharAlg k c a = 0) :
    IsTorus k ((Spec ↧(A ⧸ I_S)).asOver (Spec ↧k)) ∧
      centralizerIdeal k A I_S = dynamicLeviIdeal k A c := by
  obtain ⟨I_T, hT, hLT⟩ := exists_isMaxTorusIdeal_dynamicLeviIdeal_le (k := k) c
  have _ := hT.isHopfIdeal
  have hfac := cocharFactorsThrough_of_dynamicLeviIdeal_le c hT hLT
  have hTS : I_T ≤ I_S := fun a ha => (hmem a).mpr (hfac a ha)
  have hS_tor := isTorus_of_le_of_isTorus I_T I_S hT.isTorus hTS
  have hev : ∀ lam : kˣ, KillsIdeal k A I_S (cocharEval (k := k) c lam) := fun lam a ha => by
    rw [cocharEval_apply, (hmem a).mp ha, map_zero]
  refine ⟨hS_tor, ?_⟩
  have hL_dom : IsDomain (A ⧸ dynamicLeviIdeal k A c) := isDomain_dynamicLevi c
  have hC_dom : IsDomain (A ⧸ centralizerIdeal k A I_S) :=
    isDomain_centralizer_of_isTorus _ hS_tor
  apply le_antisymm
  · refine le_of_forall_killsIdeal (k := k) _ _ fun g hg => ?_
    rw [killsIdeal_dynamicLeviIdeal_iff_commute] at hg
    rw [killsIdeal_centralizerIdeal_kPoints_iff]
    intro s hs
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    have ha' : conjAlgEquiv g a - a ∈ I_S := by
      rw [hmem]
      apply eq_zero_of_forall_laurentEvalT_eq_zero
      intro lam
      rw [← cocharEval_apply, map_sub]
      have h1 := AlgHom.congr_fun (comp_conjAlgEquiv (cocharEval (k := k) c lam) g) a
      change (cocharEval (k := k) c lam).ofConv (conjAlgEquiv g a) = _ at h1
      have h2 : g * cocharEval (k := k) c lam * g⁻¹ = cocharEval (k := k) c lam := by
        rw [← hg lam, mul_inv_cancel_right]
      rw [h1, h2, sub_self]
    have h3 := hs _ ha'
    rw [map_sub, sub_eq_zero] at h3
    have h1 := AlgHom.congr_fun (comp_conjAlgEquiv s g) a
    change s.ofConv (conjAlgEquiv g a) = _ at h1
    rw [← h1, h3]
  · refine le_of_forall_killsIdeal (k := k) _ _ fun g hg => ?_
    rw [killsIdeal_centralizerIdeal_kPoints_iff] at hg
    rw [killsIdeal_dynamicLeviIdeal_iff_commute]
    intro lam
    have h := hg _ (hev lam)
    calc cocharEval (k := k) c lam * g = (g * cocharEval (k := k) c lam * g⁻¹) * g := by rw [h]
      _ = g * cocharEval (k := k) c lam := by group

/-- **Every Levi subgroup `L_G(c)` is the centralizer of a torus.**  For a cocharacter `c` of a
connected group `G = Spec A` over `k = k̄`, the kernel `I_S` of `c^* : A → k[t, t⁻¹]` (the ideal
of the closure `S` of the image of `c`) is a prime Hopf ideal, `S` is a torus, and
`centralizerIdeal k A I_S = dynamicLeviIdeal k A c`. -/
theorem exists_torus_centralizerIdeal_eq_dynamicLeviIdeal {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    ∃ (I_S : Ideal A) (_ : I_S.IsHopfIdeal k) (_ : IsDomain (A ⧸ I_S)),
      IsTorus k ((Spec ↧(A ⧸ I_S)).asOver (Spec ↧k)) ∧
      (∀ a, a ∈ I_S ↔ cocharAlg k c a = 0) ∧
      centralizerIdeal k A I_S = dynamicLeviIdeal k A c := by
  have hmem : ∀ a, a ∈ RingHom.ker (cocharBialgHom c).toAlgHom.toRingHom ↔ cocharAlg k c a = 0 := by
    intro a
    rw [RingHom.mem_ker, ← cocharBialgHom_toAlgHom]; rfl
  have hS_hopf : (RingHom.ker (cocharBialgHom c).toAlgHom.toRingHom).IsHopfIdeal k :=
    isHopfIdeal_ker_bialgHom (cocharBialgHom c)
  have hS_dom : IsDomain (A ⧸ RingHom.ker (cocharBialgHom c).toAlgHom.toRingHom) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr (RingHom.ker_isPrime _)
  obtain ⟨h1, h2⟩ := isTorus_and_centralizerIdeal_eq_dynamicLeviIdeal c _ hmem
  exact ⟨_, hS_hopf, hS_dom, h1, hmem, h2⟩

/-- **Levi subgroups of connected reductive groups are connected reductive.**  For a cocharacter
`c` of a connected reductive group `G = Spec A` over `k = k̄`, the Levi subgroup
`L_G(c) = Spec (A ⧸ dynamicLeviIdeal k A c)` is connected and reductive. -/
theorem isReductive_dynamicLevi {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    IsDomain (A ⧸ dynamicLeviIdeal k A c) ∧
      IsReductive k ((Spec ↧(A ⧸ dynamicLeviIdeal k A c)).asOver (Spec ↧k)) := by
  obtain ⟨I_S, _, _, hS, _, heq⟩ := exists_torus_centralizerIdeal_eq_dynamicLeviIdeal (k := k) c
  have _ : (centralizerIdeal k A I_S).IsHopfIdeal k := heq ▸ (inferInstance :
    (dynamicLeviIdeal k A c).IsHopfIdeal k)
  exact isReductive_quotient_of_eq _ _ heq (isReductive_centralizer_of_isTorus hred I_S hS)

end LeviCentralizer

/-! ### Borel subgroups containing a maximal torus -/

section BorelsContainingTorus

lemma comap_conj_inv_comap_conj {A : Type u} [CommRing A] [_root_.IsReduced A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (g : WithConv (A →ₐ[k] k)) (J : Ideal A) :
    Ideal.comap (conjAlgEquiv g⁻¹).toRingHom (Ideal.comap (conjAlgEquiv g).toRingHom J) = J := by
  ext a
  change conjAlgEquiv g (conjAlgEquiv g⁻¹ a) ∈ J ↔ a ∈ J
  rw [conjAlgEquiv_apply_inv]

/-- A conjugate of a torus ideal is a torus ideal. -/
lemma IsTorusIdeal.conj {A : Type u} [CommRing A] [_root_.IsReduced A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] {I : Ideal A} (hI : IsTorusIdeal k A I) (g : WithConv (A →ₐ[k] k)) :
    IsTorusIdeal k A (Ideal.comap (conjAlgEquiv g).toRingHom I) := by
  have _ := hI.isHopfIdeal
  have _ := hI.isDomain
  obtain ⟨h1, h2, _, _, _, h6⟩ := conj_hopfIdeal_properties g I
  exact ⟨h1, h2, h6 hI.isTorus⟩

/-- A conjugate of a maximal torus is a maximal torus. -/
lemma IsMaxTorusIdeal.conj {A : Type u} [CommRing A] [_root_.IsReduced A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] {I : Ideal A} (hI : IsMaxTorusIdeal k A I)
    (g : WithConv (A →ₐ[k] k)) :
    IsMaxTorusIdeal k A (Ideal.comap (conjAlgEquiv g).toRingHom I) := by
  refine ⟨hI.toIsTorusIdeal.conj g, fun J hJ hle => ?_⟩
  have h1 : Ideal.comap (conjAlgEquiv g⁻¹).toRingHom J ≤ I := by
    rw [← comap_conj_inv_comap_conj g I]
    exact Ideal.comap_mono hle
  have h2 := hI.eq_of_le _ (hJ.conj g⁻¹) h1
  have h3 := comap_conj_inv_comap_conj g⁻¹ J
  rw [inv_inv] at h3
  rw [← h3, h2]

/-- **The normalizer of a maximal torus acts transitively on the Borel subgroups containing it.**
For a maximal torus `T` of a connected group `G` and Borel subgroups `B, B' ⊇ T`, there is
`n ∈ N_G(T)(k)` with `n B n⁻¹ = B'`. -/
theorem exists_normalizerPoints_conj_borel {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A] {I_T : Ideal A} (hT : IsMaxTorusIdeal k A I_T)
    {I_B I_B' : Ideal A} (hB : IsBorelIdeal k A I_B) (hB' : IsBorelIdeal k A I_B')
    (hBT : I_B ≤ I_T) (hB'T : I_B' ≤ I_T) :
    ∃ n ∈ normalizerPoints k I_T, Ideal.comap (conjAlgEquiv n).toRingHom I_B = I_B' := by
  obtain ⟨hB_hopf, hB_dom, hB_solv, _⟩ := id hB
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  have _ : Algebra.FiniteType k (A ⧸ I_B) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_B) Ideal.Quotient.mk_surjective
  obtain ⟨g, rfl⟩ := borelIdeals_conjugate hB hB'
  obtain ⟨hgB_hopf, hgB_dom, _, hgB, _, _⟩ := conj_hopfIdeal_properties g I_B
  have hT' := hT.conj g⁻¹
  obtain ⟨hT'h, hT'd, _, hT'k, _, _⟩ := conj_hopfIdeal_properties g⁻¹ I_T
  have hBT' : I_B ≤ Ideal.comap (conjAlgEquiv g⁻¹).toRingHom I_T :=
    le_of_forall_killsIdeal (k := k) _ _ fun x hx => by
      have h1 := (hT'k x).mp hx
      have h3 := (hgB _).mp (fun a ha => h1 a (hB'T ha))
      have e : g⁻¹ * (g⁻¹⁻¹ * x * g⁻¹) * g = x := by group
      rwa [e] at h3
  have hM1 := hT.map_mk I_B hBT
  have hM2 := hT'.map_mk I_B hBT'
  have _ := hM1.isHopfIdeal
  have _ := hM1.isDomain
  have _ := hM2.isHopfIdeal
  have _ := hM2.isDomain
  obtain ⟨u, _, hu⟩ := maximalTori_conjugate_in_solvable_of_maximal hB_solv _ hM1.isTorus
    hM1.forall_eq _ hM2.isTorus hM2.forall_eq
  obtain ⟨_, _, _, huk, _, _⟩ := conj_hopfIdeal_properties u
    (Ideal.map (Ideal.Quotient.mk I_B) (Ideal.comap (conjAlgEquiv g⁻¹).toRingHom I_T))
  have hb : KillsIdeal k A I_B
      (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) u) :=
    killsIdeal_kPointsPullHom_mk I_B u
  generalize hbdef : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) u = b at hb
  have hmem : ∀ x, KillsIdeal k A I_B x ↔ x ∈ killSubgroup (k := k) I_B :=
    fun x => (mem_killSubgroup_iff I_B x).symm
  have key : ∀ x, KillsIdeal k A I_B x →
      (KillsIdeal k A I_T x ↔ KillsIdeal k A I_T (g * b⁻¹ * x * b * g⁻¹)) := by
    intro x hx
    obtain ⟨x', rfl⟩ := exists_kPointsPullHom_mk_eq I_B hx
    rw [← killsIdeal_map_mk_iff I_B I_T x', ← hu, huk, killsIdeal_map_mk_iff, map_mul, map_mul,
      map_inv, hbdef, hT'k]
    have e : g⁻¹⁻¹ * (b⁻¹ * kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) x' * b) *
        g⁻¹ = g * b⁻¹ * kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) x' * b * g⁻¹ := by
      group
    rw [e]
  refine ⟨g * b⁻¹, ?_, ?_⟩
  · rw [mem_normalizerPoints_iff]
    intro y hy
    constructor
    · have h := (key y (fun a ha => hy a (hBT ha))).mp hy
      have e : g * b⁻¹ * y * (g * b⁻¹)⁻¹ = g * b⁻¹ * y * b * g⁻¹ := by group
      rwa [e]
    · have h1 : KillsIdeal k A I_B (g⁻¹ * y * g) := by
        have h2 : KillsIdeal k A (Ideal.comap (conjAlgEquiv g⁻¹).toRingHom I_T) (g⁻¹ * y * g) := by
          rw [hT'k]
          have e : g⁻¹⁻¹ * (g⁻¹ * y * g) * g⁻¹ = y := by group
          rwa [e]
        exact fun a ha => h2 a (hBT' ha)
      have h3 : KillsIdeal k A I_B (b * (g⁻¹ * y * g) * b⁻¹) := by
        rw [hmem] at h1 hb ⊢
        exact mul_mem (mul_mem hb h1) (inv_mem hb)
      have e1 : (g * b⁻¹)⁻¹ * y * (g * b⁻¹) = b * (g⁻¹ * y * g) * b⁻¹ := by group
      rw [e1, key _ h3]
      have e2 : g * b⁻¹ * (b * (g⁻¹ * y * g) * b⁻¹) * b * g⁻¹ = y := by group
      rwa [e2]
  · obtain ⟨hnB_hopf, hnB_dom, _, hnB, _, _⟩ := conj_hopfIdeal_properties (g * b⁻¹) I_B
    have hiff : ∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A (Ideal.comap (conjAlgEquiv (g * b⁻¹)).toRingHom I_B) x ↔
        KillsIdeal k A (Ideal.comap (conjAlgEquiv g).toRingHom I_B) x := by
      intro x
      rw [hnB, hgB, hmem, hmem]
      have e1 : (g * b⁻¹)⁻¹ * x * (g * b⁻¹) = b * (g⁻¹ * x * g) * b⁻¹ := by group
      rw [e1]
      rw [hmem] at hb
      constructor
      · intro h
        have h2 := mul_mem (mul_mem (inv_mem hb) h) hb
        have e2 : b⁻¹ * (b * (g⁻¹ * x * g) * b⁻¹) * b = g⁻¹ * x * g := by group
        rwa [e2] at h2
      · exact fun h => mul_mem (mul_mem hb h) (inv_mem hb)
    exact le_antisymm (le_of_forall_killsIdeal (k := k) _ _ fun x hx => (hiff x).mpr hx)
      (le_of_forall_killsIdeal (k := k) _ _ fun x hx => (hiff x).mp hx)

/-- In a connected solvable subgroup `B ⊇ T` of `G`, every `k`-point of `B` normalizing the torus
`T` centralizes it: `N_B(T)(k) = C_B(T)(k)`. -/
theorem conj_eq_self_of_killsIdeal_solvable_of_normalizes {A : Type u} [CommRing A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (I_T : Ideal A) [I_T.IsHopfIdeal k] (hT : IsTorus k ((Spec ↧(A ⧸ I_T)).asOver (Spec ↧k)))
    (I_B : Ideal A) [I_B.IsHopfIdeal k] [IsDomain (A ⧸ I_B)]
    (hB_solv : Group.IsSolvable (WithConv ((A ⧸ I_B) →ₐ[k] k))) (hBT : I_B ≤ I_T)
    {n : WithConv (A →ₐ[k] k)} (hn : KillsIdeal k A I_B n)
    (hnT : ∀ t, KillsIdeal k A I_T t → KillsIdeal k A I_T (n * t * n⁻¹))
    {t : WithConv (A →ₐ[k] k)} (ht : KillsIdeal k A I_T t) : n * t * n⁻¹ = t := by
  have _ : Algebra.FiniteType k (A ⧸ I_B) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_B) Ideal.Quotient.mk_surjective
  have hss : IsSemisimplePoint (n * t * n⁻¹ * t⁻¹) :=
    isSemisimplePoint_of_killsIdeal_isTorus I_T hT (killsIdeal_mul_inv I_T (hnT t ht) ht)
  obtain ⟨n', rfl⟩ := exists_kPointsPullHom_mk_eq I_B hn
  obtain ⟨t', rfl⟩ := exists_kPointsPullHom_mk_eq I_B (fun a ha => ht a (hBT ha))
  have hu' : IsUnipotentPoint (n' * t' * n'⁻¹ * t'⁻¹) :=
    (unipotentPartIdeal_properties_of_solvable (k := k) (A := A ⧸ I_B) hB_solv).2.2.2.2.2.2 n' t'
  have hu : IsUnipotentPoint (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B)
      (n' * t' * n'⁻¹ * t'⁻¹)) := by
    have h := (jordan_map_bialgHom (Bialgebra.Quotient.mkBialgHom (R := k) I_B)
      (n' * t' * n'⁻¹ * t'⁻¹)).2
    have h2 : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) (n' * t' * n'⁻¹ * t'⁻¹) =
        kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B)
          (jordanUnipotent (n' * t' * n'⁻¹ * t'⁻¹)) := by rw [← hu']
    exact h2.trans h.symm
  rw [map_mul, map_mul, map_mul, map_inv, map_inv] at hu
  exact mul_inv_eq_one.mp (eq_one_of_isSemisimplePoint_of_isUnipotentPoint hss hu)

end BorelsContainingTorus


end GroupScheme
end AlgebraicGeometry
