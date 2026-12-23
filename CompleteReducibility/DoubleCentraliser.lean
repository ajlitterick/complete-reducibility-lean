/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Isogeny.Cocharacters
import CompleteReducibility.CitedResults
import CompleteReducibility.ReductivePair
import AlgGroups.Structure.Kempf.CentraliserMaxTorus

/-!
# Centralisers and double centralisers of `G`-completely reducible subgroups

Let `G = Spec A` over an algebraically closed field `k` of characteristic `p ≥ 0`. For a set
`S ⊆ G(k)`, the centraliser `C_G(S)` is the closed subgroup `killSubgroup (centraliserSetIdeal S)`,
whose `k`-points are `Subgroup.centralizer S`, and `C_G(S)°` is
`killSubgroup (centraliserIdentityIdeal S)`.

* `killSubgroup_centraliserSetIdeal`: `C_G(S)(k) = C_{G(k)}(S)` (centralisers are closed).
* `relIndex_centraliserIdentity_ne_zero`: `[C_G(S) : C_G(S)°]` is finite.
* `relIndex_centraliserIdentity_eq_index`: `[C_G(S) : C_G(S)°]` is the index of `B°(k)` in `B(k)`
  for `B = A ⧸ I(C_G(S))`.
* `doubleCentraliser_le_parSubgroup`: every `P_λ ⊇ H` contains `D` (`H` may be any
  `G`-cr subgroup of `G(k)`): with `H ≤ L_λ`, `λ(k^*) ≤ C_G(H)`, so `D ≤ C_G(λ(k^*)) = L_λ`.
* The index `[C_G(H) : C_G(H)°]` and unipotent elements of `C_G(H)` are treated in
  `CompleteReducibility.UnipotentCentraliser`.
* `index_killSubgroup_identityComponentIdeal_ne_zero`: `G°` has finite index in `G`.
* `commute_of_commute_map_of_finite_ker`: if `π` has finite kernel, `Y` is closed and connected and `π(X)`, `π(Y)`
  commute, then `X` and `Y` commute.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

/-! ### Centralisers are closed, and their identity components have finite index -/

section Closed

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- The `k`-points of the closed subgroup `C_G(S)` are the centraliser of `S` in `G(k)`. -/
theorem killSubgroup_centraliserSetIdeal (S : Set (WithConv (A →ₐ[k] k))) :
    killSubgroup (k := k) (centraliserSetIdeal k A S) = Subgroup.centralizer S := by
  ext g
  rw [mem_killSubgroup_iff]
  exact killsIdeal_centraliserSetIdeal_kPoints_iff k A S g

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- A point of `B = A ⧸ I` kills `J ≤ B` iff its image in `G(k)` kills the preimage of `J`. -/
lemma killsIdeal_comap_mk_iff_pull (I : Ideal A) [I.IsHopfIdeal k] (J : Ideal (A ⧸ I))
    (x : WithConv ((A ⧸ I) →ₐ[k] k)) :
    KillsIdeal k A (J.comap (Ideal.Quotient.mk I))
        (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I) x) ↔
      KillsIdeal k (A ⧸ I) J x := by
  constructor
  · intro h b hb
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact h a hb
  · intro h a ha
    exact h _ ha

/-- `[C_G(S) : C_G(S)°]` (on `k`-points) is the index of `B°(k)` in `B(k)` for the coordinate ring
`B = A ⧸ I(C_G(S))` of `C_G(S)`. -/
theorem relIndex_centraliserIdentity_eq_index (S : Set (WithConv (A →ₐ[k] k))) :
    (killSubgroup (k := k) (centraliserIdentityIdeal k A S)).relIndex
      (Subgroup.centralizer S) =
    (killSubgroup (k := k) (identityComponentIdeal k (A ⧸ centraliserSetIdeal k A S))).index := by
  set I := centraliserSetIdeal k A S
  set B := A ⧸ I
  set pull := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)
  have hinj : Function.Injective pull := kPointsPullHom_mk_injective I
  -- `C_G(S)(k)` is the image of `B(k)`, and `C_G(S)°(k)` the image of `B°(k)`
  have hC : Subgroup.centralizer S = (⊤ : Subgroup (WithConv (B →ₐ[k] k))).map pull := by
    ext g
    rw [← killSubgroup_centraliserSetIdeal, mem_killSubgroup_iff]
    constructor
    · intro hg
      obtain ⟨x, hx⟩ := exists_kPointsPullHom_mk_eq I hg
      exact ⟨x, trivial, hx⟩
    · rintro ⟨x, -, rfl⟩ a ha
      change x.ofConv (Ideal.Quotient.mk I a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have hC0 : killSubgroup (k := k) (centraliserIdentityIdeal k A S) =
      (killSubgroup (k := k) (identityComponentIdeal k B)).map pull := by
    ext g
    rw [mem_killSubgroup_iff]
    constructor
    · intro hg
      have hgI : KillsIdeal k A I g := fun a ha =>
        hg a (centraliserSetIdeal_le_centraliserIdentityIdeal k A S ha)
      obtain ⟨x, rfl⟩ := exists_kPointsPullHom_mk_eq I hgI
      refine ⟨x, (mem_killSubgroup_iff _ _).2 ?_, rfl⟩
      exact (killsIdeal_comap_mk_iff_pull I _ x).1 hg
    · rintro ⟨x, hx, rfl⟩
      exact (killsIdeal_comap_mk_iff_pull I _ x).2 ((mem_killSubgroup_iff _ _).1 hx)
  rw [hC, hC0, Subgroup.relIndex_map_map_of_injective _ _ hinj, Subgroup.relIndex_top_right]

/-- **`C_G(S)°` has finite index in `C_G(S)`** (on `k`-points): the identity component of the
closed subgroup `C_G(S)` has finitely many cosets. -/
theorem relIndex_centraliserIdentity_ne_zero (S : Set (WithConv (A →ₐ[k] k))) :
    (killSubgroup (k := k) (centraliserIdentityIdeal k A S)).relIndex
      (Subgroup.centralizer S) ≠ 0 := by
  rw [relIndex_centraliserIdentity_eq_index]
  set B := A ⧸ centraliserSetIdeal k A S
  -- the index of `B°(k)` in `B(k)` is finite
  have hfin := finite_quotient_identityComponent k B
  have hidx : ((identityComponent k B).pointsSubgroup (baseSpec k)).index ≠ 0 :=
    Subgroup.index_ne_zero_of_finite
  have he : killSubgroup (k := k) (identityComponentIdeal k B) =
      ((identityComponent k B).pointsSubgroup (baseSpec k)).comap
        (affinePointsEquiv (R := k) (A := B) (T := k)).toMonoidHom := rfl
  rw [he, Subgroup.index_comap_of_surjective _ (affinePointsEquiv (R := k) (A := B) (T := k)).surjective]
  exact hidx

end Closed

/-! ### Double centralisers -/

section DoubleCentraliser

omit [Algebra.FiniteType k A] in
/-- **Parabolic subgroups containing `H` contain `C_G(C_G(H))`.** Let `G = Spec A` be reductive and
`H ≤ G(k)` `G`-completely reducible. If `H ≤ P_λ(k)` then `C_{G(k)}(C_{G(k)}(H)) ≤ P_λ(k)`.

Proof: some `u ∈ U_λ(k)` has `u H u⁻¹ ≤ L_λ`; with `μ = u⁻¹ λ u` we get `H ≤ L_μ` and `P_μ = P_λ`.
Then `μ(k^*) ≤ C_G(H)`, so `D` centralises `μ(k^*)`, i.e. `D ≤ L_μ ≤ P_μ`. -/
theorem doubleCentraliser_le_parSubgroup (hred : IsReductive k (Spec[k] A))
    {H : Subgroup (WithConv (A →ₐ[k] k))}
    (hH : IsGCompletelyReducible k A
      (H.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    (c : Cocharacter k (Spec[k] A)) (hHP : H ≤ parSubgroup k k c) :
    Subgroup.centralizer (Subgroup.centralizer (H : Set (WithConv (A →ₐ[k] k))) :
      Set (WithConv (A →ₐ[k] k))) ≤ parSubgroup k k c := by
  obtain ⟨u, hu, hux⟩ := exists_uniSubgroup_conj_eq_limitMapPoints c hred hHP hH
  have huP : u ∈ parSubgroup k k c :=
    (mem_parSubgroup_iff k k c u).mpr ((mem_uniSubgroup_iff k k c u).mp hu).1
  set d := cocharConj u⁻¹ c
  have hHL : H ≤ leviSubgroup k k d := fun x hx => by
    rw [mem_leviSubgroup_conj_iff, inv_inv, ← hux x hx]
    exact limitMapPoints_mem_leviSubgroup c _
  have hcom := commute_cocharEval_of_le_leviSubgroup hHL
  intro g hg
  have hev : ∀ lam : kˣ, cocharEval (k := k) d lam ∈
      Subgroup.centralizer (H : Set (WithConv (A →ₐ[k] k))) := fun lam =>
    Subgroup.mem_centralizer_iff.2 fun x hx => (hcom lam x hx).eq
  have hgL : g ∈ leviSubgroup k k d :=
    (killsIdeal_levi_iff k g).mp ((killsIdeal_dynamicLeviIdeal_iff_commute d g).mpr fun lam =>
      Subgroup.mem_centralizer_iff.1 hg _ (hev lam))
  have hgP : g ∈ parSubgroup k k d :=
    (mem_parSubgroup_iff k k d g).mpr fun a n hn =>
      (mem_leviSubgroup_iff k k d g).mp hgL a n hn.ne
  rw [mem_parSubgroup_conj_iff, inv_inv] at hgP
  have he : g = u⁻¹ * (u * g * u⁻¹) * u := by group
  rw [he]
  exact mul_mem (mul_mem (inv_mem huP) hgP) huP

variable [IsDomain A]

end DoubleCentraliser

/-! ### The identity component -/

section IdentityComponent

/-- `G°(k)` has finite index in `G(k)`. -/
theorem index_killSubgroup_identityComponentIdeal_ne_zero :
    (killSubgroup (k := k) (identityComponentIdeal k A)).index ≠ 0 := by
  have hfin := finite_quotient_identityComponent k A
  have he : killSubgroup (k := k) (identityComponentIdeal k A) =
      ((identityComponent k A).pointsSubgroup (baseSpec k)).comap
        (affinePointsEquiv (R := k) (A := A) (T := k)).toMonoidHom := rfl
  rw [he, Subgroup.index_comap_of_surjective _ (affinePointsEquiv (R := k) (A := A) (T := k)).surjective]
  exact Subgroup.index_ne_zero_of_finite

end IdentityComponent

section FiniteKernel

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- **Commuting images under a homomorphism with finite kernel.** Let `π : G' → G` have finite
kernel on `k`-points and let `X, Y ≤ G'` with `Y` closed and connected. If `π(X)` and `π(Y)`
commute then `X` and `Y` commute: for `x ∈ X` the map `y ↦ [x, y]` sends `Y` to the finite group
`ker π`, so `C_Y(x)` has finite index in the connected group `Y`. -/
theorem commute_of_commute_map_of_finite_ker {B : Type u} [CommRing B] [HopfAlgebra k B]
    (f : B →ₐc[k] A)
    (hfin : ((kPointsPullHom (k := k) f).ker : Set (WithConv (A →ₐ[k] k))).Finite)
    {X Y : Subgroup (WithConv (A →ₐ[k] k))} (hY : IsConnectedClosedPoints Y)
    (hc : ∀ x ∈ X, ∀ y ∈ Y, Commute (kPointsPullHom (k := k) f x) (kPointsPullHom (k := k) f y)) :
    ∀ x ∈ X, ∀ y ∈ Y, Commute x y := by
  classical
  intro x hx
  set π := kPointsPullHom (k := k) f
  have hW : IsZariskiClosedPoints (Subgroup.centralizer ({x} : Set (WithConv (A →ₐ[k] k)))) := by
    rw [← killSubgroup_centraliserSetIdeal]
    intro y hy
    rw [mem_killSubgroup_iff]
    exact fun a ha => hy a fun z hz => (mem_killSubgroup_iff _ _).1 hz a ha
  -- finitely many commutators `y x y⁻¹ x⁻¹`; choose one representative `y` for each
  set c : WithConv (A →ₐ[k] k) → WithConv (A →ₐ[k] k) := fun y => y * x * y⁻¹ * x⁻¹
  have hcfin : (c '' (Y : Set (WithConv (A →ₐ[k] k)))).Finite := by
    refine hfin.subset ?_
    rintro _ ⟨y, hy, rfl⟩
    change π (y * x * y⁻¹ * x⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← (hc x hx y hy).eq]
    group
  let r : WithConv (A →ₐ[k] k) → WithConv (A →ₐ[k] k) :=
    Function.invFunOn c (Y : Set (WithConv (A →ₐ[k] k)))
  have hle := le_of_finite_cosets hY hW (hcfin.toFinset.image r) fun y hy => by
    have hyc : c y ∈ c '' (Y : Set (WithConv (A →ₐ[k] k))) := ⟨y, hy, rfl⟩
    refine ⟨r (c y), Finset.mem_image_of_mem _ (hcfin.mem_toFinset.2 hyc), ?_⟩
    have h1 : r (c y) * x * (r (c y))⁻¹ = y * x * y⁻¹ :=
      mul_right_cancel (Function.invFunOn_eq hyc : c (r (c y)) = c y)
    rw [Subgroup.mem_centralizer_singleton_iff]
    calc (r (c y))⁻¹ * y * x = (r (c y))⁻¹ * (y * x * y⁻¹) * y := by group
      _ = (r (c y))⁻¹ * (r (c y) * x * (r (c y))⁻¹) * y := by rw [h1]
      _ = x * ((r (c y))⁻¹ * y) := by group
  intro y hy
  exact (Subgroup.mem_centralizer_singleton_iff.1 (hle hy)).symm

end FiniteKernel

end GroupScheme
end AlgebraicGeometry
