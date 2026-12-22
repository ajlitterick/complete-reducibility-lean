import AlgGroups.Structure.LeviRootDatum
import AlgGroups.Structure.SimpleFactors.Classification

/-!
# Levi subgroups whose derived group has a prescribed type inside one simple factor

Let `G` be connected reductive with maximal torus `T`, base `b` of `Φ(G, T)`, and let `C` be an
irreducible component of `Φ(G, T)`, of type `t = simpleFactorType I hred hT b C`. Given an injective
`f : Fin t'.rank → Fin t.rank` with `t'.cartanMatrix = t.cartanMatrix.submatrix f f`, we produce a
cocharacter `c` of `T` such that

* the simple roots `α_j` with `⟨α_j, c⟩ = 0` are exactly the nodes `ε s` (`s : Fin t'.rank`) of the
  sub-diagram `f` inside `C` (nothing from other components), and `⟨α_j, c⟩ ≥ 0` for all `j`;
* a root `α` has `⟨α, c⟩ = 0` (equivalently, by `mem_rootSet_levi_iff`, is a root of
  `L = L_G(c)`) iff its `b`-coefficients vanish outside `range ε`, i.e. `Φ(L, T)` is the closed
  subsystem spanned by the `α_{ε s}`;
* the derived group `[L, L]` is connected reductive of type `t'` (`IsOfDynkinType`).

Main results: `exists_levi_derived_subBase_rootCoeff` (any node subset of `b`),
`exists_levi_derived_compType` (node subset of one Dynkin component `compDynkinType b C`),
`exists_levi_derived_simpleFactorType` (the same for `C : GroupRootComponent`).
-/

open CategoryTheory RootPairing

universe u

namespace AlgebraicGeometry
namespace GroupScheme

section Group

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)

open scoped Matrix in
/-- `exists_levi_derived_subBase` for a *given* cocharacter `c` vanishing exactly on the simple
roots `range ε` and nonnegative on all simple roots. -/
theorem levi_derived_subBase_of_cochar
    (b : (reductiveRootDatum I hred hT).Base) {κ : Type*} [Fintype κ] (ε : κ → b.support)
    (hε : Function.Injective ε)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (hcS : ∀ j : b.support, 0 ≤ cocharLatticeOf I c hc ((reductiveRootDatum I hred hT).root j) ∧
        (cocharLatticeOf I c hc ((reductiveRootDatum I hred hT).root j) = 0 ↔ j ∈ Set.range ε)) :
      ∃ (_ : Algebra.FiniteType k ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))),
      ∃ (_ : IsDomain ((A ⧸ dynamicLeviIdeal k A c) ⧸ derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)))
        (hred' : IsReductive k ((Spec ↧((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))).asOver (Spec ↧k)))
        (I' : Ideal ((A ⧸ dynamicLeviIdeal k A c) ⧸ derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)))
        (_ : I'.IsHopfIdeal k) (_ : IsDomain (((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) ⧸ I'))
        (hT' : IsMaxTorusIdeal k ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) I'),
        ∃ (b' : (reductiveRootDatum I' hred' hT').Base) (e : κ ≃ b'.support),
          (∀ s t, b'.cartanMatrix (e s) (e t) = b.cartanMatrix (ε s) (ε t)) ∧
          Ideal.map (Ideal.Quotient.mk (dynamicLeviIdeal k A c)) I ≤
            Ideal.comap (Ideal.Quotient.mk (derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))) I' := by
  classical
  have : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  obtain ⟨hdomC, hredC⟩ := isReductive_dynamicLevi hred c
  have hCI : dynamicLeviIdeal k A c ≤ I := (dynamicLeviIdeal_le_iff_cocharFactorsThrough c hT).2 hc
  have : Algebra.FiniteType k (A ⧸ dynamicLeviIdeal k A c) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have hIH : IsMaxTorusIdeal k (A ⧸ dynamicLeviIdeal k A c)
      (Ideal.map (Ideal.Quotient.mk (dynamicLeviIdeal k A c)) I) := hT.map_mk _ hCI
  have := hIH.isHopfIdeal
  have := hIH.isDomain
  have : Algebra.FiniteType k ((A ⧸ dynamicLeviIdeal k A c) ⧸
      derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have hredB := isReductive_derivedSubgroup hredC
  obtain ⟨I', hT', hle⟩ := exists_maxTorus_derived_le _ hIH
  have := hT'.isHopfIdeal
  have := hT'.isDomain
  have : Finite (rootSet I' hT'.isTorus) := finite_rootSet_subtype I' hT'
  refine ⟨inferInstance, inferInstance, hredB, I', inferInstance, inferInstance, hT', ?_⟩
  let eChar := subquotCharEquiv (k := k) (dynamicLeviIdeal k A c) I hCI
  let res : CharLattice k I →+ CharLattice k I' :=
    (derivedCharRes _ I' hle).comp eChar.symm.toAddMonoidHom
  have hroot_iff := mem_rootSet_levi_iff I hT c hc _ rfl hCI hIH.isTorus
  have hbij := derivedCharRes_bijOn_rootSet _ hredC hIH I' hT' hle
  have hprops := (subquotWeylIncl_properties (k := k) (dynamicLeviIdeal k A c) I hCI hred hredC hT hIH).2.2.2.1
  let H : SubBaseData (P' := reductiveRootDatum I' hredB hT') b ε
      (fun i => cocharLatticeOf I c hc ((reductiveRootDatum I hred hT).root i) = 0) res :=
    { pair_eq := fun _ _ => rfl
      pair_eq' := fun _ _ => rfl
      injε := hε
      simple := fun s => ((hcS (ε s)).2).mpr ⟨s, rfl⟩
      coeff := fun i hi j hj => by
        refine RootPairing.Base.rootCoeff_eq_zero_of_dominant b (cocharLatticeOf I c hc)
          (fun j' hj' => (hcS ⟨j', hj'⟩).1) hi j ?_
        exact fun h0 => hj ((hcS j).2.mp h0)
      maps_root := fun i hi => by
        have hν : eChar.symm ((reductiveRootDatum I hred hT).root i) ∈
            rootSet (Ideal.map (Ideal.Quotient.mk (dynamicLeviIdeal k A c)) I) hIH.isTorus :=
          (hroot_iff _).mpr (by rw [eChar.apply_symm_apply]; exact ⟨i.2, hi⟩)
        exact ⟨⟨_, hbij.mapsTo hν⟩, rfl⟩
      surjective := fun i' => by
        obtain ⟨ν, hν, hνe⟩ := hbij.surjOn i'.2
        have h := (hroot_iff ν).mp hν
        refine ⟨⟨eChar ν, h.1⟩, h.2, ?_⟩
        show derivedCharRes _ I' hle (eChar.symm (eChar ν)) = i'.1
        rw [eChar.symm_apply_apply]; exact hνe
      coroot_comp_res := fun i hi i' h => by
        have hν : eChar.symm ((reductiveRootDatum I hred hT).root i) ∈
            rootSet (Ideal.map (Ideal.Quotient.mk (dynamicLeviIdeal k A c)) I) hIH.isTorus :=
          (hroot_iff _).mpr (by rw [eChar.apply_symm_apply]; exact ⟨i.2, hi⟩)
        ext x
        have h1 := derivedCharRes_coroot_eq _ hredC hIH I' hT' hle hν (eChar.symm x)
        obtain ⟨-, -, hcoroot⟩ := hprops _ hν
        have h2 : (weylRootDatum _ hredC hIH).coroot (eChar.symm ((reductiveRootDatum I hred hT).root i))
            (eChar.symm x) = (weylRootDatum I hred hT).coroot
              ((reductiveRootDatum I hred hT).root i) x := by
          have := DFunLike.congr_fun hcoroot x
          rw [eChar.apply_symm_apply] at this
          exact this
        have hβ' : derivedCharRes _ I' hle (eChar.symm ((reductiveRootDatum I hred hT).root i)) =
            i'.1 := h
        show (weylRootDatum I' hredB hT').coroot i'.1
          (derivedCharRes _ I' hle (eChar.symm x)) = (weylRootDatum I hred hT).coroot
            ((reductiveRootDatum I hred hT).root i) x
        rw [← hβ', h1, h2]
      res_surjective := fun x => by
        obtain ⟨y, hy⟩ := derivedCharRes_surjective _ hIH.isTorus I' hT'.isTorus hle x
        refine ⟨eChar y, ?_⟩
        show derivedCharRes _ I' hle (eChar.symm (eChar y)) = x
        rw [eChar.symm_apply_apply]; exact hy }
  exact ⟨H.subBase, H.subBaseEquiv, H.cartanMatrix_subBase, hle⟩

/-- If `c` is nonnegative on the simple roots and vanishes on the simple root `α_j` iff `j ∈ S`,
then `c` vanishes on a root `α` iff the `b`-coefficients of `α` vanish outside `S`. -/
theorem cochar_root_eq_zero_iff_rootCoeff (b : (reductiveRootDatum I hred hT).Base)
    (S : Set b.support) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I c)
    (hcS : ∀ j : b.support, 0 ≤ cocharLatticeOf I c hc ((reductiveRootDatum I hred hT).root j) ∧
        (cocharLatticeOf I c hc ((reductiveRootDatum I hred hT).root j) = 0 ↔ j ∈ S))
    (i : rootSet I hT.isTorus) :
    cocharLatticeOf I c hc ((reductiveRootDatum I hred hT).root i) = 0 ↔
      ∀ j : b.support, j ∉ S → rootCoeff b i j = 0 := by
  classical
  have : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  constructor
  · intro hi j hj
    exact RootPairing.Base.rootCoeff_eq_zero_of_dominant b (cocharLatticeOf I c hc)
      (fun j' hj' => (hcS ⟨j', hj'⟩).1) hi j (fun h0 => hj ((hcS j).2.mp h0))
  · intro h
    rw [root_eq_sum_rootCoeff b i, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_zsmul, smul_eq_mul]
    by_cases hj : j ∈ S
    · rw [(hcS j).2.mpr hj, mul_zero]
    · rw [h j hj, zero_mul]

/-- **Levi subgroups cut out by a set of simple roots, with their root system.** For injective
`ε : κ → b.support` there is a cocharacter `c` of `T`, nonnegative on the simple roots and vanishing
on `α_j` exactly for `j ∈ range ε`, such that a root `α` satisfies `⟨α, c⟩ = 0` (i.e. is a root of
`L = L_G(c)`, `mem_rootSet_levi_iff`) iff its coefficients vanish outside `range ε`, and the
derived group of `L` has a base indexed by `κ` with Cartan matrix the submatrix of `b` on `ε`. -/
theorem exists_levi_derived_subBase_rootCoeff
    (b : (reductiveRootDatum I hred hT).Base) {κ : Type*} [Fintype κ] (ε : κ → b.support)
    (hε : Function.Injective ε) :
    ∃ (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c),
      (∀ j : b.support, 0 ≤ cocharLatticeOf I c hc ((reductiveRootDatum I hred hT).root j) ∧
        (cocharLatticeOf I c hc ((reductiveRootDatum I hred hT).root j) = 0 ↔ j ∈ Set.range ε)) ∧
      (∀ i : rootSet I hT.isTorus,
        cocharLatticeOf I c hc ((reductiveRootDatum I hred hT).root i) = 0 ↔
          ∀ j : b.support, j ∉ Set.range ε → rootCoeff b i j = 0) ∧
      ∃ (_ : Algebra.FiniteType k ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))),
      ∃ (_ : IsDomain ((A ⧸ dynamicLeviIdeal k A c) ⧸ derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)))
        (hred' : IsReductive k ((Spec ↧((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))).asOver (Spec ↧k)))
        (I' : Ideal ((A ⧸ dynamicLeviIdeal k A c) ⧸ derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)))
        (_ : I'.IsHopfIdeal k) (_ : IsDomain (((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) ⧸ I'))
        (hT' : IsMaxTorusIdeal k ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) I'),
        ∃ (b' : (reductiveRootDatum I' hred' hT').Base) (e : κ ≃ b'.support),
          (∀ s t, b'.cartanMatrix (e s) (e t) = b.cartanMatrix (ε s) (ε t)) ∧
          Ideal.map (Ideal.Quotient.mk (dynamicLeviIdeal k A c)) I ≤
            Ideal.comap (Ideal.Quotient.mk (derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))) I' := by
  obtain ⟨c, hc, hcS⟩ := exists_cochar_vanishing_on I hred hT b (Set.range ε)
  exact ⟨c, hc, hcS, cochar_root_eq_zero_iff_rootCoeff I hred hT b _ c hc hcS,
    levi_derived_subBase_of_cochar I hred hT b ε hε c hc hcS⟩

/-- **Levi subgroups of a node subset of one Dynkin component.** Let `C` be a component of the
Dynkin diagram of `b`, of type `t = compDynkinType b C`, and let `f : Fin t'.rank → Fin t.rank` be
injective with `t'.cartanMatrix = t.cartanMatrix.submatrix f f`. Then there are an injective
`ε : Fin t'.rank → b.support` with image in `C` and Cartan entries those of `t'`, and a cocharacter
`c` of `T` vanishing on the simple roots exactly on `range ε` (nonnegative on all), whose Levi
`L = L_G(c)` has roots exactly the roots supported on `range ε`, and whose derived group is
connected reductive of type `t'`. -/
theorem exists_levi_derived_compType [Finite (rootSet I hT.isTorus)]
    (b : (reductiveRootDatum I hred hT).Base) (C : Component b)
    (t' : SimpleDynkinType) {f : Fin t'.rank → Fin (compDynkinType b C).rank}
    (hf : Function.Injective f)
    (hcart : t'.cartanMatrix = (compDynkinType b C).cartanMatrix.submatrix f f) :
    ∃ ε : Fin t'.rank → b.support, Function.Injective ε ∧
      (∀ s, Quotient.mk (cartanSetoid b) (ε s) = C) ∧
      (∀ s u, b.cartanMatrix (ε s) (ε u) = t'.cartanMatrix s u) ∧
    ∃ (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c),
      (∀ j : b.support, 0 ≤ cocharLatticeOf I c hc ((reductiveRootDatum I hred hT).root j) ∧
        (cocharLatticeOf I c hc ((reductiveRootDatum I hred hT).root j) = 0 ↔ j ∈ Set.range ε)) ∧
      (∀ i : rootSet I hT.isTorus,
        cocharLatticeOf I c hc ((reductiveRootDatum I hred hT).root i) = 0 ↔
          ∀ j : b.support, j ∉ Set.range ε → rootCoeff b i j = 0) ∧
      ∃ (_ : Algebra.FiniteType k ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))),
      ∃ (_ : IsDomain ((A ⧸ dynamicLeviIdeal k A c) ⧸ derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)))
        (hred' : IsReductive k ((Spec ↧((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))).asOver (Spec ↧k)))
        (I' : Ideal ((A ⧸ dynamicLeviIdeal k A c) ⧸ derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)))
        (_ : I'.IsHopfIdeal k) (_ : IsDomain (((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) ⧸ I'))
        (hT' : IsMaxTorusIdeal k ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) I'),
        IsOfDynkinType I' hred' hT' t' ∧
          Ideal.map (Ideal.Quotient.mk (dynamicLeviIdeal k A c)) I ≤
            Ideal.comap (Ideal.Quotient.mk (derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))) I' := by
  let ε : Fin t'.rank → b.support := fun s => (compEquiv b C (f s)).1
  have hε : Function.Injective ε := fun s u h =>
    hf ((compEquiv b C).injective (Subtype.ext h))
  have hεC : ∀ s, Quotient.mk (cartanSetoid b) (ε s) = C := fun s => (compEquiv b C (f s)).2
  have hεcart : ∀ s u, b.cartanMatrix (ε s) (ε u) = t'.cartanMatrix s u := by
    intro s u
    rw [hcart, Matrix.submatrix_apply, ← compCartan_submatrix_compEquiv b C]
    rfl
  obtain ⟨c, hc, hcS, hroot, h1, h2, h3, I', h4, h5, h6, b', e', hb', hle'⟩ :=
    exists_levi_derived_subBase_rootCoeff I hred hT b ε hε
  refine ⟨ε, hε, hεC, hεcart, c, hc, hcS, hroot, h1, h2, h3, I', h4, h5, h6, ⟨b', e', ?_⟩, hle'⟩
  ext s u
  rw [Matrix.submatrix_apply, hb', hεcart]

/-- **U2: Levi subgroups of a node subset of one simple factor.** Let `C` be an irreducible
component of `Φ(G, T)`, of type `t = simpleFactorType I hred hT b C`, and let
`f : Fin t'.rank → Fin t.rank` be injective with `t'.cartanMatrix = t.cartanMatrix.submatrix f f`.
Then there are an injective `ε : Fin t'.rank → b.support` with every `α_{ε s}` in `C` and Cartan
entries those of `t'`, and a cocharacter `c` of `T`, vanishing on the simple roots exactly on
`range ε` and nonnegative on all of them, such that the roots of `L = L_G(c)` (those `α` with
`⟨α, c⟩ = 0`, `mem_rootSet_levi_iff`) are exactly the roots supported on `range ε` (the closed
subsystem spanned by the `α_{ε s}`), and the derived group `[L, L]` is connected reductive of
type `t'`. -/
theorem exists_levi_derived_simpleFactorType (b : (reductiveRootDatum I hred hT).Base)
    (C : GroupRootComponent I hred hT)
    (t' : SimpleDynkinType) {f : Fin t'.rank → Fin (simpleFactorType I hred hT b C).rank}
    (hf : Function.Injective f)
    (hcart : t'.cartanMatrix = (simpleFactorType I hred hT b C).cartanMatrix.submatrix f f) :
    ∃ ε : Fin t'.rank → b.support, Function.Injective ε ∧
      (∀ s, rootComp (reductiveRootDatum I hred hT) (ε s : rootSet I hT.isTorus) = C) ∧
      (∀ s u, b.cartanMatrix (ε s) (ε u) = t'.cartanMatrix s u) ∧
    ∃ (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c),
      (∀ j : b.support, 0 ≤ cocharLatticeOf I c hc ((reductiveRootDatum I hred hT).root j) ∧
        (cocharLatticeOf I c hc ((reductiveRootDatum I hred hT).root j) = 0 ↔ j ∈ Set.range ε)) ∧
      (∀ i : rootSet I hT.isTorus,
        cocharLatticeOf I c hc ((reductiveRootDatum I hred hT).root i) = 0 ↔
          ∀ j : b.support, j ∉ Set.range ε → rootCoeff b i j = 0) ∧
      ∃ (_ : Algebra.FiniteType k ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))),
      ∃ (_ : IsDomain ((A ⧸ dynamicLeviIdeal k A c) ⧸ derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)))
        (hred' : IsReductive k ((Spec ↧((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))).asOver (Spec ↧k)))
        (I' : Ideal ((A ⧸ dynamicLeviIdeal k A c) ⧸ derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)))
        (_ : I'.IsHopfIdeal k) (_ : IsDomain (((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) ⧸ I'))
        (hT' : IsMaxTorusIdeal k ((A ⧸ dynamicLeviIdeal k A c) ⧸
          derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)) I'),
        IsOfDynkinType I' hred' hT' t' ∧
          Ideal.map (Ideal.Quotient.mk (dynamicLeviIdeal k A c)) I ≤
            Ideal.comap (Ideal.Quotient.mk (derivedIdeal k (A ⧸ dynamicLeviIdeal k A c))) I' := by
  have : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  induction C using Quotient.inductionOn with
  | h i =>
  obtain ⟨ε, hε, hεC, hεcart, rest⟩ :=
    exists_levi_derived_compType I hred hT b (compOfRoot b i) t' hf hcart
  refine ⟨ε, hε, fun s => ?_, hεcart, rest⟩
  show rootComp _ _ = rootComp _ i
  rw [rootComp_eq_iff_compOfRoot_eq b, compOfRoot_of_mem_support, hεC s]

end Group

end GroupScheme
end AlgebraicGeometry
