/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.GIT.Tuples
import AlgGroups.Structure.GIT.ZariskiPoints

/-!
# Invariants and the quotient map `Gⁿ → Gⁿ//G` on `k`-points

* `invariants k Γ R`: for a monoid `Γ` acting on a commutative `k`-algebra `R` by ring
  automorphisms commuting with `k`, the subalgebra of `Γ`-fixed elements.
* `tupleInvariants k A ι`: the `G(k)`-fixed elements of the coordinate ring `A^{⊗ι}` of `G^ι`
  under simultaneous conjugation (`G = Spec A`, `A` a Hopf algebra over the field `k`).
  These are the invariants of the abstract group `G(k)`; for `A` reduced of finite type over
  `k = k̄` they agree with the scheme-theoretic invariants (`G(k)` is dense), but this is not
  proved or used here: every statement below and in `CompleteReducibility.Tuples` is phrased with
  `G(k)`-fixed elements.
* `tupleQuotientPoint y`: the image of a point `y` of `G^ι` in `Gⁿ//G`, i.e. `y` restricted to the
  invariants, and `tupleQuotientPoint_smul`: it is constant on `G(k)`-orbits.
* For a bialgebra map `f : A →ₐc[k] C` (dual to a homomorphism `H = Spec C → G`, e.g. the
  inclusion of a closed subgroup with `C = A ⧸ I_H`): `f^{⊗ι}` is equivariant
  (`tupleMap_smul`, `smul_comp_tupleMap`), so it restricts to
  `tupleInvariantsMap f : k[G^ι]^{G(k)} →ₐ[k] k[H^ι]^{H(k)}` (the comorphism of `H^ι//H → G^ι//G`), with
  `tupleQuotientPoint_comp_invRestrict`: `tupleQuotientPoint (ι ∘ y) = tupleQuotientPoint y ∘ tupleInvariantsMap f`.

Third module of the GIT infrastructure used in `CompleteReducibility.Tuples`.
-/

universe u v w

noncomputable section

namespace AlgebraicGeometry

namespace GroupScheme

section Generic

variable (k : Type u) [CommRing k] (Γ : Type w) [Monoid Γ] (R : Type v) [CommRing R]
  [Algebra k R] [MulSemiringAction Γ R] [SMulCommClass Γ k R]

/-- The `k`-subalgebra of `Γ`-fixed elements of `R`. -/
def invariants : Subalgebra k R where
  carrier := {b | ∀ g : Γ, g • b = b}
  mul_mem' {a b} ha hb g := by rw [smul_mul', ha g, hb g]
  add_mem' {a b} ha hb g := by rw [smul_add, ha g, hb g]
  algebraMap_mem' c g := by rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]

variable {k Γ R}

lemma mem_invariants {b : R} : b ∈ invariants k Γ R ↔ ∀ g : Γ, g • b = b := Iff.rfl

end Generic

section Tuples

open scoped TupleConj

variable (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] (ι : Type) [Fintype ι]
  [DecidableEq ι]

/-- `k[G^ι]^{G(k)}`: the functions on `G^ι` invariant under simultaneous conjugation by `G(k)`. -/
abbrev tupleInvariants : Subalgebra k (TupleRing k A ι) :=
  invariants k (WithConv (A →ₐ[k] k)) (TupleRing k A ι)

variable {k A ι}

/-- The image of a point `y` of `G^ι` in `G^ι//G`: `y` restricted to the invariants. -/
noncomputable def tupleQuotientPoint (y : TupleRing k A ι →ₐ[k] k) : tupleInvariants k A ι →ₐ[k] k :=
  y.comp (tupleInvariants k A ι).val

@[simp]
lemma tupleQuotientPoint_apply (y : TupleRing k A ι →ₐ[k] k) (b : tupleInvariants k A ι) :
    tupleQuotientPoint y b = y b := rfl

/-- `tupleQuotientPoint` is constant on `G(k)`-orbits. -/
@[simp]
lemma tupleQuotientPoint_smul (g : WithConv (A →ₐ[k] k)) (y : TupleRing k A ι →ₐ[k] k) :
    tupleQuotientPoint (g • y) = tupleQuotientPoint y := by
  ext b
  have h := TupleConj.apply_smul_tupleRing g⁻¹ y b.1
  rw [inv_inv] at h
  rw [tupleQuotientPoint_apply, tupleQuotientPoint_apply, ← h, b.2 g⁻¹]

lemma tupleQuotientPoint_eq_of_mem_orbit {y y' : TupleRing k A ι →ₐ[k] k}
    (h : y' ∈ MulAction.orbit (WithConv (A →ₐ[k] k)) y) : tupleQuotientPoint y' = tupleQuotientPoint y := by
  obtain ⟨g, rfl⟩ := h
  exact tupleQuotientPoint_smul g y

/-! ### Restriction along a homomorphism `H → G` -/

variable {C : Type u} [CommRing C] [HopfAlgebra k C] (f : A →ₐc[k] C)

/-- `f^{⊗ι}` intertwines conjugation by `h ∈ H(k)` and by its image in `G(k)`. -/
lemma tupleMap_tupleConj (g : WithConv (C →ₐ[k] k)) (b : TupleRing k A ι) :
    tupleMap (f : A →ₐ[k] C) (tupleConj (pointsComap f g) b) =
      tupleConj g (tupleMap (f : A →ₐ[k] C) b) := by
  have e : (tupleMap (ι := ι) (f : A →ₐ[k] C)).comp (tupleConj (pointsComap f g)).toAlgHom =
      (tupleConj g).toAlgHom.comp (tupleMap (f : A →ₐ[k] C)) :=
    tupleHom_ext fun i => AlgHom.ext fun a => by
      change tupleMap _ (tupleConj (pointsComap f g) (tupleSingle i a)) =
        tupleConj g (tupleMap _ (tupleSingle i a))
      rw [tupleConj_single, tupleMap_single, tupleMap_single, tupleConj_single]
      exact congrArg _ (bialgHom_conjAlgEquiv f g a)
  exact AlgHom.congr_fun e b

lemma tupleMap_smul (g : WithConv (C →ₐ[k] k)) (b : TupleRing k A ι) :
    tupleMap (f : A →ₐ[k] C) (pointsComap f g • b) = g • tupleMap (f : A →ₐ[k] C) b := by
  rw [TupleConj.tupleConj_smul_ring_def, TupleConj.tupleConj_smul_ring_def, ← pointsComap_inv, tupleMap_tupleConj]

/-- On points: pushing `h • y` forward to `G^ι` is conjugating the pushforward of `y`. -/
lemma smul_comp_tupleMap (g : WithConv (C →ₐ[k] k)) (y : TupleRing k C ι →ₐ[k] k) :
    pointsComap f g • y.comp (tupleMap (f : A →ₐ[k] C)) =
      (g • y).comp (tupleMap (f : A →ₐ[k] C)) := by
  refine AlgHom.ext fun b => ?_
  change y (tupleMap _ (tupleConj (pointsComap f g) b)) = y (tupleConj g (tupleMap _ b))
  rw [tupleMap_tupleConj]

/-- The comorphism `k[G^ι]^{G(k)} →ₐ[k] k[H^ι]^{H(k)}` of `H^ι//H → G^ι//G`. -/
noncomputable def tupleInvariantsMap : tupleInvariants k A ι →ₐ[k] tupleInvariants k C ι :=
  ((tupleMap (f : A →ₐ[k] C)).comp (tupleInvariants k A ι).val).codRestrict _ fun b g => by
    change g • tupleMap (f : A →ₐ[k] C) b.1 = tupleMap (f : A →ₐ[k] C) b.1
    rw [← tupleMap_smul, b.2]

@[simp]
lemma tupleInvariantsMap_apply_coe (b : tupleInvariants k A ι) :
    (tupleInvariantsMap f b : TupleRing k C ι) = tupleMap (f : A →ₐ[k] C) b := rfl

/-- `tupleQuotientPoint (ι ∘ y) = tupleQuotientPoint y ∘ tupleInvariantsMap`. -/
lemma tupleQuotientPoint_comp_invRestrict (y : TupleRing k C ι →ₐ[k] k) :
    (tupleQuotientPoint y).comp (tupleInvariantsMap f) = tupleQuotientPoint (y.comp (tupleMap (f : A →ₐ[k] C))) :=
  AlgHom.ext fun _ => rfl

end Tuples

end GroupScheme

end AlgebraicGeometry

end
