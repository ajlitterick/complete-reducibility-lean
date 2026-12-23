/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.ReductivePair
import CompleteReducibility.ClosedOrbits
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Tuples with closed orbits in a reductive pair

Let `G = Spec A` be reductive over `k = k̄` (with `UnipotentFixedDimEqLieFixed k A`), `(G, H)` a reductive pair with `H = Spec (A ⧸ I_H)`, and
`x ∈ Hⁿ` with `G · x` closed in `Gⁿ`. Then `G · x ∩ Hⁿ` is a finite union of `H`-orbits, each
closed in `Hⁿ`.

## Cited results (named propositions, never axioms)

* `TupleQuotientMapFinite k A n I`: for `H ≤ G` both reductive, `H^n//H → G^n//G` is finite
  (Martin, J. Algebra 262 (2003), Theorem 1.1; proved in general by Cotner, IMRN 2024, Theorem 1.1).
* `ClosedOrbitsSeparatedByInvariants k B n`: for reductive `H`, two closed `H`-orbits in `H^n` with the same image
  in `H^n//H` coincide (Mumford–Fogarty–Kirwan, GIT, Corollary 1.2; Newstead, Theorem 3.5;
  in characteristic `p` via Haboush's theorem).

## Main result

* `exists_finite_closedOrbits_eq_preimage_orbit`: from `isGCompletelyReducible_of_isReductivePair`
  (modulo `UnipotentFixedDimEqLieFixed`), `gcrIffClosedOrbitTuples` and the two propositions above. `G · x ∩ Hⁿ` is represented by the points `y` of `Hⁿ` with
  `ι ∘ y ∈ G · (ι ∘ x)`, where `ι ∘ y = y.comp (tupleMap (mkₐ I_H))` is the inclusion
  `Hⁿ ↪ Gⁿ` on points; it is injective (`comp_tupleMap_mkₐ_injective`) with image the points of
  `Gⁿ` killing `tupleIdeal I_H` (`range_comp_tupleMap_mk`). `exists_finite_closedOrbits_eq_orbit_inter_zeroLocus` restates
  the result as an equality of subsets of `Gⁿ(k)`.

Faithfulness: invariants are the `G(k)`-fixed functions (`tupleInvariants`), closed sets are
Zariski-closed sets of `k`-points (`IsZariskiClosedPts`). Under the standing hypotheses
(`k = k̄`, coordinate rings reduced of finite type) these agree with the scheme-theoretic notions,
so each cited proposition is a true statement as phrased.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

open scoped TupleConj

/-! ### The cited results -/

section Cited

variable (k : Type u) [Field k] [IsAlgClosed k] (A : Type u) [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [_root_.IsReduced A] (n : Type) [Fintype n] [DecidableEq n]

/-- **Finiteness of `H^n//H → G^n//G`** (stated by Martin, J. Algebra 262 (2003), Theorem 1.1; the
proof there has a gap in positive characteristic, and the theorem is proved by Cotner, Int. Math.
Res. Not. IMRN 2024, Theorem 1.1; see also Bate–Martin–Röhrle, *G-Complete Reducibility, Geometric
Invariant Theory and Spherical Buildings*, Oberwolfach Seminars 57 (2026), Theorem 6.2.1), for the fixed
pair `H = Spec (A ⧸ I) ≤ G = Spec A` over `k = k̄` (coordinate rings reduced of finite type):
if `G` and `H` are reductive, the morphism `H^n//H → G^n//G` is finite, i.e. the comorphism
`tupleInvariantsMap : k[G^n]^G → k[H^n]^H` makes `k[H^n]^H` a finite `k[G^n]^G`-module. (Here the
invariants are the `G(k)`- resp. `H(k)`-fixed functions, which equal the scheme-theoretic
invariants since the `k`-points are dense.) -/
def TupleQuotientMapFinite (I : Ideal A) [I.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I)] : Prop :=
  IsReductive k (Spec[k] A) →
    IsReductive k (Spec[k] (A ⧸ I)) →
      (tupleInvariantsMap (Bialgebra.Quotient.mkBialgHom (R := k) I) :
        tupleInvariants k A n →ₐ[k] tupleInvariants k (A ⧸ I) n).toRingHom.Finite

/-- **Invariants separate closed orbits** (Mumford–Fogarty–Kirwan, Geometric Invariant Theory,
Corollary 1.2; Newstead, Introduction to Moduli Problems and Orbit Spaces, Theorem 3.5; in
characteristic `p` via Haboush's theorem), for the fixed group `H = Spec B` over `k = k̄`, `B`
reduced of finite type, acting on `H^n` by simultaneous conjugation: if `H` is reductive, two
points of `H^n` with closed `H(k)`-orbits and the same image in `H^n//H` lie in the same orbit.
(The scheme-theoretic invariants used by the separation theorem are `H(k)`-fixed, so the statement
holds with `tupleInvariants`.) -/
def ClosedOrbitsSeparatedByInvariants : Prop :=
  IsReductive k (Spec[k] A) →
    ∀ y y' : TupleRing k A n →ₐ[k] k,
      IsClosedOrbit (WithConv (A →ₐ[k] k)) y → IsClosedOrbit (WithConv (A →ₐ[k] k)) y' →
        tupleQuotientPoint y = tupleQuotientPoint y' → y' ∈ MulAction.orbit (WithConv (A →ₐ[k] k)) y

end Cited

/-! ### Finitely many closed orbits -/

section OrbitIntersection

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A] (I_H : Ideal A)
  [I_H.IsHopfIdeal k] {n : Type} [Fintype n] [DecidableEq n]

variable [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced (A ⧸ I_H)]

/-- **`G · x ∩ Hⁿ` is a finite union of closed `H`-orbits**, modulo `UnipotentFixedDimEqLieFixed k A` and the cited
results `TupleQuotientMapFinite` and `ClosedOrbitsSeparatedByInvariants` (for `H`).
Let `G = Spec A` be reductive, possibly disconnected, over `k = k̄`, and
`(G, H)` a reductive pair with `H = Spec (A ⧸ I_H)` reduced and reductive. Let `x ∈ Hⁿ` be such
that `G · x` is closed in `Gⁿ`. Then `G · x ∩ Hⁿ` (the set of `y ∈ Hⁿ` with `ι ∘ y ∈ G · (ι ∘ x)`)
is the union of finitely many `H(k)`-orbits, each of them closed in `Hⁿ`.

The proof does not mention the characteristic, but the hypothesis `UnipotentFixedDimEqLieFixed` can fail in characteristic `2`. -/
theorem exists_finite_closedOrbits_eq_preimage_orbit (h : UnipotentFixedDimEqLieFixed k A)
    (hred : IsReductive k (Spec[k] A)) (hpair : IsReductivePair (k := k) I_H)
    (hredH : IsReductive k (Spec[k] (A ⧸ I_H)))
    (hM : TupleQuotientMapFinite k A n I_H) (hS : ClosedOrbitsSeparatedByInvariants k (A ⧸ I_H) n)
    (x : TupleRing k (A ⧸ I_H) n →ₐ[k] k)
    (hx : IsClosedOrbit (WithConv (A →ₐ[k] k)) (x.comp (tupleMap (Ideal.Quotient.mkₐ k I_H)))) :
    ∃ s : Finset (TupleRing k (A ⧸ I_H) n →ₐ[k] k),
      {y | y.comp (tupleMap (Ideal.Quotient.mkₐ k I_H)) ∈
          MulAction.orbit (WithConv (A →ₐ[k] k)) (x.comp (tupleMap (Ideal.Quotient.mkₐ k I_H)))} =
        ⋃ y ∈ s, MulAction.orbit (WithConv ((A ⧸ I_H) →ₐ[k] k)) y ∧
      ∀ y ∈ s, IsClosedOrbit (WithConv ((A ⧸ I_H) →ₐ[k] k)) y := by
  classical
  set f := Bialgebra.Quotient.mkBialgHom (R := k) I_H
  rw [← coe_mkBialgHom_eq_mkₐ] at hx ⊢
  set π : TupleRing k A n →ₐ[k] TupleRing k (A ⧸ I_H) n := tupleMap (f : A →ₐ[k] A ⧸ I_H)
  set GK := WithConv (A →ₐ[k] k)
  set HK := WithConv ((A ⧸ I_H) →ₐ[k] k)
  set Y := {y : TupleRing k (A ⧸ I_H) n →ₐ[k] k | y.comp π ∈ MulAction.orbit GK (x.comp π)}
  -- (1) every `y ∈ Y` has a closed `H`-orbit
  have step1 : ∀ y ∈ Y, IsClosedOrbit HK y := by
    intro y hy
    have hcl : IsClosedOrbit GK (y.comp π) := (isClosedOrbit_iff_of_mem_orbit hy).2 hx
    have := isReduced_of_isReductive hred
    have hGcr := (gcrIffClosedOrbitTuples hred (y.comp π)).2 hcl
    rw [tuplePointsEquiv_comp_tupleMap_mk, Set.range_comp', ← MonoidHom.map_closure] at hGcr
    exact (gcrIffClosedOrbitTuples hredH y).1 (isGCompletelyReducible_of_isReductivePair I_H h hred hpair _ hGcr)
  -- (2) all `tupleQuotientPoint y`, `y ∈ Y`, lie over `tupleQuotientPoint (ι ∘ x)`
  set qx := tupleQuotientPoint (x.comp π)
  have step2 : ∀ y ∈ Y, (tupleQuotientPoint y).comp (tupleInvariantsMap f) = qx := by
    intro y hy
    rw [tupleQuotientPoint_comp_invRestrict]
    exact tupleQuotientPoint_eq_of_mem_orbit hy
  -- (3) finitely many such values, by Martin's theorem
  set T := {φ : tupleInvariants k (A ⧸ I_H) n →ₐ[k] k | φ.comp (tupleInvariantsMap f) = qx}
  have hT : T.Finite := by
    let _ : Algebra (tupleInvariants k A n) (tupleInvariants k (A ⧸ I_H) n) :=
      (tupleInvariantsMap f : tupleInvariants k A n →ₐ[k] _).toRingHom.toAlgebra
    let _ : Algebra (tupleInvariants k A n) k := qx.toRingHom.toAlgebra
    have : Module.Finite (tupleInvariants k A n) (tupleInvariants k (A ⧸ I_H) n) := hM hred hredH
    let e : T → (tupleInvariants k (A ⧸ I_H) n →ₐ[tupleInvariants k A n] k) := fun φ =>
      { φ.1.toRingHom with commutes' := fun r => AlgHom.congr_fun φ.2 r }
    have he : Function.Injective e := fun φ ψ h =>
      Subtype.ext (AlgHom.ext fun b => AlgHom.congr_fun h b)
    exact Set.finite_coe_iff.1 (Finite.of_injective e he)
  -- (4) closed orbits with the same value coincide
  have hQ : (tupleQuotientPoint '' Y).Finite := hT.subset (by rintro _ ⟨y, hy, rfl⟩; exact step2 y hy)
  have : Nonempty (TupleRing k (A ⧸ I_H) n →ₐ[k] k) := ⟨x⟩
  choose! r hrY hrq using fun (φ : tupleInvariants k (A ⧸ I_H) n →ₐ[k] k)
    (hφ : φ ∈ tupleQuotientPoint '' Y) => hφ
  have hYorb : ∀ y ∈ Y, ∀ h : HK, h • y ∈ Y := by
    intro y hy h
    simp only [Y, Set.mem_ofPred_eq] at hy ⊢
    rw [← smul_comp_tupleMap, ← MulAction.orbit_eq_iff.2 hy]
    exact MulAction.mem_orbit _ _
  refine ⟨hQ.toFinset.image r, ?_, ?_⟩
  · ext y
    simp only [Set.mem_iUnion, Finset.mem_image, Set.Finite.mem_toFinset, exists_prop]
    constructor
    · intro hy
      have hφ : tupleQuotientPoint y ∈ tupleQuotientPoint '' Y := ⟨y, hy, rfl⟩
      exact ⟨r (tupleQuotientPoint y), ⟨tupleQuotientPoint y, hφ, rfl⟩,
        hS hredH _ _ (step1 _ (hrY _ hφ)) (step1 y hy) (hrq _ hφ)⟩
    · rintro ⟨_, ⟨φ, hφ, rfl⟩, h, rfl⟩
      exact hYorb _ (hrY φ hφ) h
  · intro y hy
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hy
    exact step1 _ (hrY φ (hQ.mem_toFinset.1 hφ))

/-- **The previous result** as an equality of subsets of `Gⁿ(k)`: `G · x ∩ Hⁿ`, with `Hⁿ(k)` the
zero locus of `tupleIdeal I_H`, is the union of the images of finitely many `H(k)`-orbits, each
closed in `Hⁿ`. Same hypotheses as `exists_finite_closedOrbits_eq_preimage_orbit`. -/
theorem exists_finite_closedOrbits_eq_orbit_inter_zeroLocus (h : UnipotentFixedDimEqLieFixed k A)
    (hred : IsReductive k (Spec[k] A)) (hpair : IsReductivePair (k := k) I_H)
    (hredH : IsReductive k (Spec[k] (A ⧸ I_H)))
    (hM : TupleQuotientMapFinite k A n I_H) (hS : ClosedOrbitsSeparatedByInvariants k (A ⧸ I_H) n)
    (x : TupleRing k (A ⧸ I_H) n →ₐ[k] k)
    (hx : IsClosedOrbit (WithConv (A →ₐ[k] k)) (x.comp (tupleMap (Ideal.Quotient.mkₐ k I_H)))) :
    ∃ s : Finset (TupleRing k (A ⧸ I_H) n →ₐ[k] k),
      MulAction.orbit (WithConv (A →ₐ[k] k)) (x.comp (tupleMap (Ideal.Quotient.mkₐ k I_H))) ∩
          zeroLocus ((tupleIdeal I_H : Ideal (TupleRing k A n)) : Set (TupleRing k A n)) =
        ⋃ y ∈ s, (fun z : TupleRing k (A ⧸ I_H) n →ₐ[k] k =>
            z.comp (tupleMap (Ideal.Quotient.mkₐ k I_H))) ''
          MulAction.orbit (WithConv ((A ⧸ I_H) →ₐ[k] k)) y ∧
      ∀ y ∈ s, IsClosedOrbit (WithConv ((A ⧸ I_H) →ₐ[k] k)) y := by
  obtain ⟨s, hs, hc⟩ := exists_finite_closedOrbits_eq_preimage_orbit I_H h hred hpair hredH hM hS x hx
  refine ⟨s, ?_, hc⟩
  ext z
  constructor
  · rintro ⟨hz, hzI⟩
    obtain ⟨y, rfl⟩ := (range_comp_tupleMap_mk (k := k) (S := k) I_H).ge hzI
    have hy : y ∈ ⋃ y ∈ s, MulAction.orbit (WithConv ((A ⧸ I_H) →ₐ[k] k)) y := hs ▸ hz
    obtain ⟨y₀, hy₀, hyo⟩ := Set.mem_iUnion₂.1 hy
    exact Set.mem_iUnion₂.2 ⟨y₀, hy₀, y, hyo, rfl⟩
  · intro hz
    obtain ⟨y₀, hy₀, y, hyo, rfl⟩ := Set.mem_iUnion₂.1 hz
    have hy : y ∈ ⋃ y ∈ s, MulAction.orbit (WithConv ((A ⧸ I_H) →ₐ[k] k)) y :=
      Set.mem_iUnion₂.2 ⟨y₀, hy₀, hyo⟩
    rw [← hs] at hy
    exact ⟨hy, (range_comp_tupleMap_mk (k := k) (S := k) I_H).le ⟨y, rfl⟩⟩

end OrbitIntersection

end GroupScheme

end AlgebraicGeometry
