/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SimpleFactorType
import AlgGroups.Structure.Radical.DerivedGroupType
import AlgGroups.Structure.Tori.TorusIndependenceSemisimple
import AlgGroups.Structure.RootDatum.E8Form

/-!
# The simple factors of a connected reductive group have irreducible root systems

Let `H = Spec A` be connected reductive with maximal torus `T`, `b` a base of `Φ(H, T)`, `C` a
component of `Φ(H, T)` and `H_C = ⟨U_α : α ∈ C⟩` the corresponding simple factor.

* `rootsIrreducible_of_isSemisimpleGroup`: a semisimple group whose Cartan matrix is that of a
  canonical (connected) Dynkin type has irreducible root system (`RootsIrreducible`).
* `rank_le_finrank_cocharLattice`: the rank of the type is at most the rank of `Y(T)`.
* `simpleFactorPoints_le_commutator`: `H_C(k)` is perfect.  Write `x_α(a) = [t, x_α(u)]` with
  `t ∈ T(k)`, and `t = h m` with `h ∈ H_C(k)`, `m ∈ M_C(k)`; `m` centralises `H_C(k)`, so
  `x_α(a) = [h, x_α(u)]`.
* `exists_rootsIrreducible_simpleFactor`: `H_C` has a maximal torus at which its root system is
  irreducible, of rank at least the rank of `simpleFactorType b C`.
* `exists_rootsIrreducible_comap_simpleFactor`: the same for `H_C` viewed as a closed subgroup of a
  group `Spec B` containing `H = Spec (B ⧸ L)`.

As `H_C` is perfect it equals its derived group, which is semisimple (Borel, *Linear Algebraic
Groups*, 14.2; Springer, *Linear Algebraic Groups*, 8.1.5, 8.1.6), so it has no central torus.
-/

open CategoryTheory AlgebraicGeometry WithConv RootPairing

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### Irreducibility from a connected Cartan matrix -/

section Irreducible

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- In a semisimple group a rational cocharacter vanishing on the simple roots is zero. -/
private lemma eq_zero_of_simple_roots (hss : IsSemisimpleGroup I hred hT)
    (b : (reductiveRootDatum I hred hT).Base) (v : CharLattice k I →+ ℚ)
    (hv : ∀ j ∈ b.support, v (j : rootSet I hT.isTorus).1 = 0) : v = 0 := by
  have : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  let : Fintype (rootSet I hT.isTorus) := Fintype.ofFinite _
  have : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  have : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  have htors := TorusIndependenceSemisimple.rootSpanTorsion_of_semisimple (reductiveRootDatum I hred hT) hss
  have hspan : ∀ x ∈ (reductiveRootDatum I hred hT).rootSpan ℤ, v x = 0 := by
    intro x hx
    have hx' : x ∈ Submodule.span ℤ ((reductiveRootDatum I hred hT).root '' b.support) := by
      rw [b.span_int_root_support]; exact hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem x h =>
      obtain ⟨j, hj, rfl⟩ := h
      exact hv j hj
    | zero => exact map_zero v
    | add x y _ _ h1 h2 =>
      rw [map_add, h1, h2, add_zero]
    | smul c x _ h1 =>
      exact (map_zsmul v c x).trans (by rw [h1, smul_zero])
  refine AddMonoidHom.ext fun (x : CharLattice k I) => ?_
  obtain ⟨a, ha, hax⟩ := htors x
  have h : a • v x = 0 := (map_zsmul v a x).symm.trans (hspan _ hax)
  simpa using (smul_eq_zero.mp h).resolve_left ha

/-- **A semisimple group of connected Dynkin type has irreducible root system.** -/
theorem rootsIrreducible_of_isSemisimpleGroup (hss : IsSemisimpleGroup I hred hT)
    {t : SimpleDynkinType} (ht : t.IsCanonical) (hty : IsOfDynkinType I hred hT t) :
    RootsIrreducible I hred hT := by
  classical
  have : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  have : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  obtain ⟨b, e, he⟩ := hty
  let a : Fin t.rank → rootSet I hT.isTorus := fun i => (e i : rootSet I hT.isTorus)
  let c : Fin t.rank → (CharLattice k I →+ ℚ) := fun i =>
    cocharToRat ((weylRootDatum I hred hT).coroot (a i).1)
  have hpair : ∀ i j, (reductiveRootDatum I hred hT).pairing (a i) (a j) = t.cartanMatrix i j := by
    intro i j
    have := congrFun (congrFun he i) j
    change b.cartanMatrix (e i) (e j) = t.cartanMatrix i j at this
    rw [← this, RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def]
    exact ((reductiveRootDatum I hred hT).algebraMap_pairingIn ℤ _ _).symm
  have hsupp : ∀ x ∈ b.support, ∃ i, a i = x := fun x hx => ⟨e.symm ⟨x, hx⟩, by simp [a]⟩
  have hc : ∀ i j, c i (a j).1 = (t.cartanMatrix j i : ℚ) := by
    intro i j
    rw [← hpair]
    rfl
  refine ⟨⟨_, (a ⟨0, SimpleDynkinType.rank_pos_of_isCanonical ht⟩).2⟩, fun V hV hV0 => ?_⟩
  have hmem : ∀ i, ∀ v ∈ V, v (a i).1 ≠ 0 → c i ∈ V := by
    intro i v hv hne
    have h := V.sub_mem hv (hV _ (a i).2 v hv)
    rw [sub_sub_cancel] at h
    exact (V.smul_mem_iff hne).mp h
  -- some simple coroot lies in `V`
  obtain ⟨v, hv, hv0⟩ := V.ne_bot_iff.mp hV0
  obtain ⟨i₀, hi₀⟩ : ∃ i, v (a i).1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hv0 (eq_zero_of_simple_roots I hred hT hss b v fun j hj => ?_)
    obtain ⟨i, rfl⟩ := hsupp j hj
    exact hcon i
  -- hence all do, by connectedness
  have hall : ∀ j, c j ∈ V := by
    intro j
    have hpath := (Matrix.isIndecomposable_iff_reflTransGen t.cartanMatrix).mp
      (SimpleDynkinType.isIndecomposable_cartanMatrix ht) i₀ j
    induction hpath with
    | refl => exact hmem i₀ v hv hi₀
    | @tail s u _ hsu ih =>
      refine hmem u _ ih ?_
      rw [hc]
      rw [← hpair] at hsu ⊢
      exact_mod_cast fun h => hsu ((reductiveRootDatum I hred hT).pairing_eq_zero_iff.mp h)
  -- the orthogonal complement of `V` for the Weyl-invariant form is zero
  have : FiniteDimensional ℚ (CharLattice k I →+ ℚ) := by
    have : Module.Finite ℤ (CocharLattice k I) := moduleFinite_cocharLattice I hT.isTorus
    obtain ⟨S, hS⟩ := (inferInstance : Module.Finite ℤ (CocharLattice k I)).fg_top
    refine ⟨⟨S.image cocharToRat, ?_⟩⟩
    rw [eq_top_iff, ← span_range_cocharToRat hT.isTorus, Submodule.span_le]
    rintro - ⟨y, rfl⟩
    have hy : y ∈ Submodule.span ℤ (S : Set (CocharLattice k I)) := by rw [hS]; trivial
    induction hy using Submodule.span_induction with
    | mem x h => exact Submodule.subset_span (by simpa using ⟨x, h, rfl⟩)
    | zero => simp [show cocharToRat (0 : CocharLattice k I) = 0 by ext; simp]
    | add x z _ _ hx hz =>
      rw [show cocharToRat (x + z) = cocharToRat x + cocharToRat z by ext; simp]
      exact add_mem hx hz
    | smul r x _ hx => rw [cocharToRat_zsmul]; exact Submodule.smul_mem _ _ hx
  have hbot : LinearMap.BilinForm.orthogonal (weylInvariantForm hT) V = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun w hw => ?_
    refine eq_zero_of_simple_roots I hred hT hss b w fun j hj => ?_
    obtain ⟨i, rfl⟩ := hsupp j hj
    have h2 := weylInvariantForm_coroot_right hred hT (a i).2 w
    have hci : c i ≠ 0 := by
      intro h
      have h3 : c i (a i).1 = 2 := by
        change ((reductiveRootDatum I hred hT).pairing (a i) (a i) : ℚ) = 2
        rw [RootPairing.pairing_same]; norm_num
      rw [h] at h3
      simp at h3
    have h4 := weylInvariantForm_pos_of_ne_zero hT _ hci
    have h5 : weylInvariantForm hT w (c i) = 0 :=
      ((weylInvariantForm_isSymm hT).eq w (c i)).trans (hw _ (hall i))
    rw [h5] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left (by positivity)
  have hcompl := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (W := V)
    (weylInvariantForm_isSymm hT).isRefl).mpr (by rw [hbot]; exact disjoint_bot_right)
  have := hcompl.sup_eq_top
  rwa [hbot, sup_bot_eq] at this

/-- The rank of the Dynkin type of `(G, T)` is at most `rank Y(T)`: the simple coroots are linearly
independent. -/
theorem rank_le_finrank_cocharLattice {t : SimpleDynkinType} (hty : IsOfDynkinType I hred hT t) :
    t.rank ≤ Module.finrank ℤ (CocharLattice k I) := by
  obtain ⟨b, e, -⟩ := hty
  have : Module.Finite ℤ (CocharLattice k I) := moduleFinite_cocharLattice I hT.isTorus
  have hli : LinearIndependent ℤ fun i : Fin t.rank =>
      (reductiveRootDatum I hred hT).coroot (e i) :=
    b.linearIndepOn_coroot.linearIndependent.comp e e.injective
  simpa using hli.fintype_card_le_finrank

end Irreducible

/-! ### Transport along bialgebra isomorphisms -/

section Transport

/-- `Spec D` is connected semisimple of type `t` at some maximal torus. -/
private def SemisimpleOfType (D : Type u) [CommRing D] [HopfAlgebra k D] [Algebra.FiniteType k D]
    (t : SimpleDynkinType) : Prop :=
  ∃ (_ : IsDomain D) (hred : IsReductive k (Spec[k] D)) (IT : Ideal D)
    (_ : IT.IsHopfIdeal k) (_ : IsDomain (D ⧸ IT)) (hT : IsMaxTorusIdeal k D IT),
    IsSemisimpleGroup IT hred hT ∧ IsOfDynkinType IT hred hT t

private lemma SemisimpleOfType.of_bialgEquiv {A B : Type u} [CommRing A] [HopfAlgebra k A]
    [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (e : A ≃ₐc[k] B) {t : SimpleDynkinType} (h : SemisimpleOfType (k := k) A t) :
    SemisimpleOfType (k := k) B t := by
  obtain ⟨_, hred, I, _, _, hT, hss, hty⟩ := h
  have hB : IsDomain B := e.symm.toAlgEquiv.injective.isDomain e.symm.toAlgEquiv.toRingEquiv.toRingHom
  have hredB := (isReductive_iff_of_bialgEquiv e).mp hred
  have hH := isHopfIdeal_map_bialgEquiv e I
  have hII' := mem_map_bialgEquiv_iff' e I
  have hD := isDomain_quotient_of_iff e I _ hII'
  have hT' := isMaxTorusIdeal_of_iff e I _ hII' hT
  refine ⟨hB, hredB, _, hH, hD, hT', fun x hx => ?_,
    isOfDynkinType_of_iff e I _ hII' hred hT hredB hT' hty⟩
  set ψ := charLatticeEquivOfIff e I _ hII'
  have h0 : ψ.symm x = 0 := hss _ fun i => by
    have h1 := weylRootDatum_coroot_charLatticeEquivOfIff e I _ hII' hred hT hredB hT' i.2 x
    have hi : ψ i.1 ∈ rootSet _ hT'.isTorus :=
      (mem_rootSet_iff_charLatticeEquivOfIff e I _ hII' hT.isTorus hT'.isTorus i.1).2 i.2
    exact h1.symm.trans (hx ⟨ψ i.1, hi⟩)
  simpa using congrArg ψ h0

private lemma SemisimpleOfType.of_ideal_eq {A : Type u} [CommRing A] [HopfAlgebra k A]
    {J K : Ideal A} [J.IsHopfIdeal k] [K.IsHopfIdeal k] [Algebra.FiniteType k (A ⧸ J)]
    [Algebra.FiniteType k (A ⧸ K)] {t : SimpleDynkinType} (h : J = K)
    (hK : SemisimpleOfType (k := k) (A ⧸ K) t) : SemisimpleOfType (k := k) (A ⧸ J) t := by
  subst h
  exact hK

private lemma SemisimpleOfType.exists_rootsIrreducible {D : Type u} [CommRing D]
    [HopfAlgebra k D] [Algebra.FiniteType k D] {t : SimpleDynkinType} (ht : t.IsCanonical)
    (h : SemisimpleOfType (k := k) D t) :
    ∃ (_ : IsDomain D) (hred : IsReductive k (Spec[k] D)) (TK : Ideal D)
      (_ : TK.IsHopfIdeal k) (_ : IsDomain (D ⧸ TK)) (hTK : IsMaxTorusIdeal k D TK),
      RootsIrreducible TK hred hTK ∧ t.rank ≤ Module.finrank ℤ (CocharLattice k TK) := by
  obtain ⟨h1, hred, I, h2, h3, hT, hss, hty⟩ := h
  exact ⟨h1, hred, I, h2, h3, hT, rootsIrreducible_of_isSemisimpleGroup I hred hT hss ht hty,
    rank_le_finrank_cocharLattice I hred hT hty⟩

end Transport

/-! ### The simple factors -/

section Factor

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- **The simple factor `H_C(k)` is perfect.** -/
theorem simpleFactorPoints_le_commutator (C : GroupRootComponent I hred hT) :
    simpleFactorPoints I hred hT C ≤
      ⁅simpleFactorPoints I hred hT C, simpleFactorPoints I hred hT C⁆ := by
  conv_lhs => rw [simpleFactorPoints]
  rw [Subgroup.closure_le]
  rintro _ ⟨α, hα, a, hαC, rfl⟩
  obtain ⟨s, hs⟩ := exists_units_zpow_ne_one_of_ne_zero (k := k) (n := 1) one_ne_zero
  rw [zpow_one] at hs
  obtain ⟨t, ht, hts⟩ := exists_torusPtChar_eq I hT.isTorus hα.1 s
  have h1 := torusPt_commutator_rootPt I hred hT hα t ht (a / ((s : k) - 1))
  rw [hts, mul_div_cancel₀ _ (sub_ne_zero.mpr hs)] at h1
  have hx : rootPt I hred hT hα (a / ((s : k) - 1)) ∈ simpleFactorPoints I hred hT C := by
    rw [← hαC]; exact rootPt_mem_simpleFactorPoints I hred hT hα _
  set x := rootPt I hred hT hα (a / ((s : k) - 1))
  obtain ⟨h, hh, m, hm, rfl⟩ := exists_simpleFactor_mul_complement I hred hT C t
  have hmx : m * x * m⁻¹ = x := by
    rw [← (commute_of_mem_simpleFactorPoints_of_mem_complementPoints I hred hT hx hm).eq,
      mul_inv_cancel_right]
  have h2 : h * m * x * (h * m)⁻¹ * x⁻¹ = h * x * h⁻¹ * x⁻¹ := by
    calc h * m * x * (h * m)⁻¹ * x⁻¹ = h * (m * x * m⁻¹) * h⁻¹ * x⁻¹ := by group
      _ = _ := by rw [hmx]
  rw [SetLike.mem_coe, ← h1, h2]
  exact Subgroup.commutator_mem_commutator hh hx

private theorem semisimpleOfType_simpleFactor (b : (reductiveRootDatum I hred hT).Base)
    (C : GroupRootComponent I hred hT)
    [Algebra.FiniteType k (A ⧸ simpleFactorIdeal I hred hT C)] :
    SemisimpleOfType (k := k) (A ⧸ simpleFactorIdeal I hred hT C)
      (simpleFactorType I hred hT b C) := by
  have hR8 := isConnectedReductiveOfType_simpleFactor I hred hT b C
  set K := simpleFactorIdeal I hred hT C with hKdef
  obtain ⟨_, hredQ, J, _, _, hJ, hty⟩ := hR8
  obtain ⟨I', h1, h2, hT', -, hss, hty'⟩ :=
    exists_derived_isSemisimple_isOfDynkinType J hredQ hJ hty
  have : Algebra.FiniteType k ((A ⧸ K) ⧸ derivedIdeal k (A ⧸ K)) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have hder : SemisimpleOfType (k := k) ((A ⧸ K) ⧸ derivedIdeal k (A ⧸ K))
      (simpleFactorType I hred hT b C) :=
    ⟨inferInstance, isReductive_derivedSubgroup hredQ, I', h1, h2, hT', hss, hty'⟩
  have : (Ideal.comap (Ideal.Quotient.mk K) (derivedIdeal k (A ⧸ K))).IsHopfIdeal k :=
    isHopfIdeal_comap_mk K _
  have : Algebra.FiniteType k (A ⧸ Ideal.comap (Ideal.Quotient.mk K) (derivedIdeal k (A ⧸ K))) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  -- `H_C = [H_C, H_C]`
  have hK : K = Ideal.comap (Ideal.Quotient.mk K) (derivedIdeal k (A ⧸ K)) := by
    apply le_antisymm
    · intro a ha
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact zero_mem _
    · intro a ha g hg
      let p := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) K)
      have hle : simpleFactorPoints I hred hT C ≤
          (⊤ : Subgroup (WithConv ((A ⧸ K) →ₐ[k] k))).map p := fun y hy => by
        obtain ⟨z, hz⟩ := exists_kPointsPullHom_mk_eq K
          ((killsIdeal_simpleFactorIdeal_iff I hred hT C y).mpr hy)
        exact ⟨z, Subgroup.mem_top z, hz⟩
      have hg' := Subgroup.commutator_mono hle hle (simpleFactorPoints_le_commutator I hred hT C hg)
      rw [← Subgroup.map_commutator] at hg'
      obtain ⟨z, hz, rfl⟩ := hg'
      exact (killsIdeal_derivedIdeal_iff z).mpr hz _ ha
  exact .of_ideal_eq hK (.of_bialgEquiv (quotComapBialgEquiv K _).symm hder)

/-- The Dynkin type of a simple factor is canonical. -/
lemma isCanonical_simpleFactorType (b : (reductiveRootDatum I hred hT).Base)
    (C : GroupRootComponent I hred hT) : (simpleFactorType I hred hT b C).IsCanonical := by
  have : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  obtain ⟨i, rfl⟩ := rootComp_surjective C
  exact compDynkinType_isCanonical b _

/-- **The simple factor `H_C` is semisimple of type `simpleFactorType b C`**, at a suitable maximal torus. -/
theorem exists_isSemisimpleGroup_simpleFactor (b : (reductiveRootDatum I hred hT).Base) (C : GroupRootComponent I hred hT) :
    ∃ (hKred : IsReductive k (Spec[k] (A ⧸ simpleFactorIdeal I hred hT C)))
      (TK : Ideal (A ⧸ simpleFactorIdeal I hred hT C)) (_ : TK.IsHopfIdeal k)
      (_ : IsDomain ((A ⧸ simpleFactorIdeal I hred hT C) ⧸ TK))
      (hTK : IsMaxTorusIdeal k (A ⧸ simpleFactorIdeal I hred hT C) TK),
      IsSemisimpleGroup TK hKred hTK ∧ (simpleFactorType I hred hT b C).IsCanonical ∧ IsOfDynkinType TK hKred hTK (simpleFactorType I hred hT b C) := by
  obtain ⟨_, hKred, TK, h2, h3, hTK, hss, hty⟩ := semisimpleOfType_simpleFactor I hred hT b C
  exact ⟨hKred, TK, h2, h3, hTK, hss, isCanonical_simpleFactorType I hred hT b C, hty⟩

/-- **The simple factor `H_C` has irreducible root system**, of rank at least the rank of
`simpleFactorType b C`, at a suitable maximal torus. -/
theorem exists_rootsIrreducible_simpleFactor (b : (reductiveRootDatum I hred hT).Base)
    (C : GroupRootComponent I hred hT) :
    ∃ (hKred : IsReductive k (Spec[k] (A ⧸ simpleFactorIdeal I hred hT C)))
      (TK : Ideal (A ⧸ simpleFactorIdeal I hred hT C)) (_ : TK.IsHopfIdeal k)
      (_ : IsDomain ((A ⧸ simpleFactorIdeal I hred hT C) ⧸ TK))
      (hTK : IsMaxTorusIdeal k (A ⧸ simpleFactorIdeal I hred hT C) TK),
      RootsIrreducible TK hKred hTK ∧
        (simpleFactorType I hred hT b C).rank ≤ Module.finrank ℤ (CocharLattice k TK) := by
  obtain ⟨_, h⟩ := (semisimpleOfType_simpleFactor I hred hT b C).exists_rootsIrreducible
    (isCanonical_simpleFactorType I hred hT b C)
  exact h

end Factor

/-! ### The simple factors of a closed subgroup -/

section Comap

variable {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
variable (L : Ideal B) [L.IsHopfIdeal k] [IsDomain (B ⧸ L)]
variable (I : Ideal (B ⧸ L)) [I.IsHopfIdeal k] [IsDomain ((B ⧸ L) ⧸ I)]
variable (hred : IsReductive k (Spec[k] (B ⧸ L)))
  (hT : IsMaxTorusIdeal k (B ⧸ L) I)

/-- **The simple factor `H_C` of a connected reductive subgroup `H = Spec (B ⧸ L)` of `Spec B`,
as a closed subgroup of `Spec B`**: it is connected reductive with irreducible root system of rank
at least the rank of `simpleFactorType b C`. -/
theorem exists_rootsIrreducible_comap_simpleFactor (b : (reductiveRootDatum I hred hT).Base)
    (C : GroupRootComponent I hred hT) :
    ∃ (_ : ((simpleFactorIdeal I hred hT C).comap (Ideal.Quotient.mk L)).IsHopfIdeal k)
      (_ : IsDomain (B ⧸ (simpleFactorIdeal I hred hT C).comap (Ideal.Quotient.mk L)))
      (hKred : IsReductive k (Spec[k] (B ⧸ (simpleFactorIdeal I hred hT C).comap
        (Ideal.Quotient.mk L))))
      (TK : Ideal (B ⧸ (simpleFactorIdeal I hred hT C).comap (Ideal.Quotient.mk L)))
      (_ : TK.IsHopfIdeal k)
      (_ : IsDomain ((B ⧸ (simpleFactorIdeal I hred hT C).comap (Ideal.Quotient.mk L)) ⧸ TK))
      (hTK : IsMaxTorusIdeal k
        (B ⧸ (simpleFactorIdeal I hred hT C).comap (Ideal.Quotient.mk L)) TK),
      RootsIrreducible TK hKred hTK ∧
        (simpleFactorType I hred hT b C).rank ≤ Module.finrank ℤ (CocharLattice k TK) := by
  have hH := isHopfIdeal_comap_mk (k := k) L (simpleFactorIdeal I hred hT C)
  exact ⟨hH, (SemisimpleOfType.of_bialgEquiv
    (quotComapBialgEquiv L (simpleFactorIdeal I hred hT C)).symm
    (semisimpleOfType_simpleFactor I hred hT b C)).exists_rootsIrreducible
      (isCanonical_simpleFactorType I hred hT b C)⟩

/-- The data on `K = H_C ≤ Spec B` as in `exists_rootsIrreducible_comap_simpleFactor`, when the
type of `H_C` has rank at least `3`. -/
theorem exists_rootsIrreducible_comap_simpleFactor_of_three_le
    (b : (reductiveRootDatum I hred hT).Base) (C : GroupRootComponent I hred hT)
    (h3 : 3 ≤ (simpleFactorType I hred hT b C).rank) :
    ∃ (_ : ((simpleFactorIdeal I hred hT C).comap (Ideal.Quotient.mk L)).IsHopfIdeal k)
      (_ : IsDomain (B ⧸ (simpleFactorIdeal I hred hT C).comap (Ideal.Quotient.mk L)))
      (hKred : IsReductive k (Spec[k] (B ⧸ (simpleFactorIdeal I hred hT C).comap
        (Ideal.Quotient.mk L))))
      (TK : Ideal (B ⧸ (simpleFactorIdeal I hred hT C).comap (Ideal.Quotient.mk L)))
      (_ : TK.IsHopfIdeal k)
      (_ : IsDomain ((B ⧸ (simpleFactorIdeal I hred hT C).comap (Ideal.Quotient.mk L)) ⧸ TK))
      (hTK : IsMaxTorusIdeal k
        (B ⧸ (simpleFactorIdeal I hred hT C).comap (Ideal.Quotient.mk L)) TK),
      RootsIrreducible TK hKred hTK ∧ 3 ≤ Module.finrank ℤ (CocharLattice k TK) := by
  obtain ⟨h1, h2, hKred, TK, h4, h5, hTK, hirr, hr⟩ :=
    exists_rootsIrreducible_comap_simpleFactor L I hred hT b C
  exact ⟨h1, h2, hKred, TK, h4, h5, hTK, hirr, h3.trans hr⟩

end Comap

end GroupScheme
end AlgebraicGeometry
