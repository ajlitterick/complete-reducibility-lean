/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Disconnected.RootDatum
import ReductiveReps.Isomorphism.LeviComponentCovers
import AlgGroups.RootData.LeviCover

/-!
# Simply connected covers of the components of Levi subsystems, for disconnected reductive groups

Let `G = Spec A` be reductive, possibly disconnected, `T` a maximal torus and `Q = discRootDatum` the root datum of `(G°, T)` on `X(T)`.

* `exists_leviCover_discRootDatum`: for `c ∈ Y(T)` and a root `i₀` with `c(i₀) = 0`, the component of `i₀` in the Levi subsystem `{α | c α = 0}` of `Q` has a
  simply connected cover (`LeviCover`), from the theorem for `G°`.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv RootPairing

namespace AlgebraicGeometry
namespace GroupScheme


variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {I₀ : Ideal (A ⧸ identityComponentIdeal k A)} [I₀.IsHopfIdeal k]
  [IsDomain ((A ⧸ identityComponentIdeal k A) ⧸ I₀)] (h : I₀.comap (Ideal.Quotient.mk (identityComponentIdeal k A)) = I)
  (hred₀ : IsReductive k (Spec[k] (A ⧸ identityComponentIdeal k A))) (hT : IsMaxTorusIdeal k A I)
  (hT₀ : IsMaxTorusIdeal k (A ⧸ identityComponentIdeal k A) I₀)

omit [IsDomain (A ⧸ I)] in
/-- **Simply connected covers of the components of Levi subsystems**, for the root datum of a disconnected reductive group. -/
theorem exists_leviCover_discRootDatum (c : CharLattice k I →+ ℤ) (i₀ : rootSet I hT.isTorus) (hc : c ((discRootDatum h hred₀ hT hT₀).root i₀) = 0) :
    ∃ (ι' X' : Type u) (_ : AddCommGroup X') (_ : Finite ι') (_ : Module.Free ℤ X') (_ : Module.Finite ℤ X') (P' : RootDatum ι' X' (X' →+ ℤ))
      (_ : P'.IsReduced) (r : CharLattice k I →+ X'), LeviCover (discRootDatum h hred₀ hT hT₀) P' c i₀ r := by
  let P₀ : RootDatum (rootSet I₀ hT₀.isTorus) (CharLattice k I₀) (CharLattice k I₀ →+ ℤ) := reductiveRootDatum I₀ hred₀ hT₀
  let E := rootSetIdentityEquiv h hT.isTorus hT₀.isTorus
  let φ := subgroupCharEquiv k _ I I₀ h
  let Q := discRootDatum h hred₀ hT hT₀
  have hQroot : ∀ i, Q.root i = i.1 := discRootDatum_root h hred₀ hT hT₀
  have hP₀root : ∀ i, P₀.root (E i) = φ (Q.root i) := fun i => by rw [hQroot]; rfl
  let c₀ : CharLattice k I₀ →+ ℤ := (subgroupCocharEquiv k _ I I₀ h).symm c
  have hc₀ : ∀ x, c₀ (φ x) = c x := fun x => by
    change (subgroupCocharEquiv k _ I I₀ h) c₀ x = c x
    rw [AddEquiv.apply_symm_apply]
  have hc₀E : ∀ i, c₀ (P₀.root (E i)) = c (Q.root i) := fun i => by rw [hP₀root, hc₀]
  have hrel : ∀ a b, leviRootRel Q c a b ↔ leviRootRel P₀ c₀ (E a) (E b) := fun a b => by
    unfold leviRootRel
    rw [hc₀E, hc₀E, discRootDatum_pairing h hred₀ hT hT₀]
  have hmem : ∀ i, i ∈ leviRootComponent Q c i₀ ↔ E i ∈ leviRootComponent P₀ c₀ (E i₀) := fun i => by
    constructor
    · intro hi
      change Relation.EqvGen _ i₀ i at hi
      change Relation.EqvGen _ (E i₀) (E i)
      clear hc
      induction hi with
      | rel a b hab => exact .rel _ _ ((hrel a b).1 hab)
      | refl a => exact .refl _
      | symm a b _ ih => exact .symm _ _ ih
      | trans a b d _ _ h1 h2 => exact .trans _ _ _ h1 h2
    · intro hi
      have key : ∀ a b, Relation.EqvGen (leviRootRel P₀ c₀) a b → Relation.EqvGen (leviRootRel Q c) (E.symm a) (E.symm b) := by
        intro a b hab
        induction hab with
        | rel a b hab => exact .rel _ _ ((hrel _ _).2 (by rwa [E.apply_symm_apply, E.apply_symm_apply]))
        | refl a => exact .refl _
        | symm a b _ ih => exact .symm _ _ ih
        | trans a b d _ _ h1 h2 => exact .trans _ _ _ h1 h2
      have h1 := key _ _ hi
      rw [E.symm_apply_apply, E.symm_apply_apply] at h1
      exact h1
  have h0 : c₀ (E i₀).1 = 0 := (hc₀E i₀).trans hc
  obtain ⟨A', _, _, _, _, hred', I', _, _, hT', f, hle, hsc, -, hbijR, hcompR⟩ := simplyConnectedCoversOfLeviComponents hred₀ I₀ hT₀ c₀ (E i₀) h0
  have H₀ := LeviCover.of_simplyConnectedCovers h0 hsc hbijR hcompR
  have : Finite (rootSet I' hT'.isTorus) := finite_rootSet_subtype I' hT'
  refine ⟨rootSet I' hT'.isTorus, CharLattice k I', inferInstance, inferInstance, free_charLattice I' hT'.isTorus, moduleFinite_charLattice I' hT'.isTorus,
    reductiveRootDatum I' hred' hT', isReduced_reductiveRootDatum I' hred' hT', (charLatticeRes f I₀ I' hle).comp φ.toAddMonoidHom, ?_⟩
  have hres : ∀ i, (charLatticeRes f I₀ I' hle).comp φ.toAddMonoidHom (Q.root i) = charLatticeRes f I₀ I' hle (P₀.root (E i)) := fun i => by
    rw [hP₀root]; rfl
  exact
    { pair_eq := fun x y => by
        change (subgroupCocharEquiv k _ I I₀ h).symm y (φ x) = y x
        rw [← subgroupCocharEquiv_apply, AddEquiv.apply_symm_apply]
      pair_eq' := H₀.pair_eq'
      apply_root_eq_zero := hc
      maps_root := fun i hi => by rw [hres]; exact H₀.maps_root _ ((hmem i).1 hi)
      surjective := fun i' => by
        obtain ⟨j, hj, hj'⟩ := H₀.surjective i'
        refine ⟨E.symm j, (hmem _).2 (by rwa [E.apply_symm_apply]), ?_⟩
        rw [hres, E.apply_symm_apply]; exact hj'
      coroot_comp_res := fun i hi i' hi' => by
        rw [hres] at hi'
        have h1 := H₀.coroot_comp_res _ ((hmem i).1 hi) i' hi'
        exact AddMonoidHom.ext fun x => DFunLike.congr_fun h1 (φ x)
      coroots_span := H₀.coroots_span }

end GroupScheme
end AlgebraicGeometry
