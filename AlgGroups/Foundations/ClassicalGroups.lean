/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.IdentityComponent
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The classical groups `SL(V)`, `Sp(V, ω)`, `O(V, q)`, `SO(V, q)` as closed subgroups of `GL(V)`

Over an algebraically closed field `k`, with `V = k^n`, each classical group is defined by its
group of `k`-points in `GL_n(k)` (the subgroup of matrices preserving the relevant structure, in
Mathlib's vocabulary: `LinearMap.BilinForm`, `QuadraticForm`, `Matrix.GeneralLinearGroup.det`) and
then given the structure of a closed subgroup of `GL_n` by its vanishing ideal, a Hopf ideal of
`GLHopf k n` (`AlgebraicGeometry.GroupScheme.vanishingIdeal`).

* `invariantGroup`: the matrices fixing a function of `m` vectors;
* `spGroup ω`, `oGroup q`, `slGroup`: the point groups;
* `matrixGroupIdeal S`: the Hopf ideal of the Zariski closure of a point group `S ≤ GL_n(k)`;
* `spIdeal ω`, `oIdeal q`, `slGroupIdeal`: the ideals of `Sp(V, ω)`, `O(V, q)`, `SL(V)`;
* `soIdeal q`: the ideal of `SO(V, q) = O(V, q)°`, the identity component (kernel of
  `GLHopf k n → GLHopf k n ⧸ I(O) → (GLHopf k n ⧸ I(O)) ⧸ I(O)°`).

These are the reduced subgroups: over `k = k̄` a closed subgroup of `GL_n` that is smooth is
determined by its `k`-points. For `Sp` and for `O(V, q)` with `char k ≠ 2` the defining
equations `ω(gv, gw) = ω(v, w)` and `q(gv) = q(v)` give reduced schemes, so these are the usual
groups. In characteristic 2 the scheme defined by `q(gv) = q(v)` can be non-reduced; the
definitions here give its reduced subgroup, and no scheme-theoretic structure is claimed.
-/

universe u

namespace AlgebraicGeometry

namespace GroupScheme

section ClassicalGroups

variable (k : Type u) [Field k] (n : Type) [Fintype n] [DecidableEq n]

/-- The subgroup of `GL_n(k)` fixing a function `f` of `m` vectors of `k^n`: the matrices `g`
with `f (g v₁, …, g v_m) = f (v₁, …, v_m)` for all `v`. -/
def invariantGroup {X : Type*} (m : Type) (f : (m → n → k) → X) :
    Subgroup (Matrix.GeneralLinearGroup n k) where
  carrier := {g | ∀ vs : m → n → k, f (fun i => g.1.mulVec (vs i)) = f vs}
  mul_mem' {g h} hg hh vs := by
    have : (fun i => (g * h).1.mulVec (vs i)) = fun i => g.1.mulVec (h.1.mulVec (vs i)) := by
      funext i; simp [Matrix.mulVec_mulVec]
    rw [this, hg (fun i => h.1.mulVec (vs i)), hh vs]
  one_mem' vs := by simp
  inv_mem' {g} hg vs := by
    have h1 := hg (fun i => g⁻¹.1.mulVec (vs i))
    have : (fun i => g.1.mulVec (g⁻¹.1.mulVec (vs i))) = vs := by
      funext i; simp [Matrix.mulVec_mulVec]
    rw [this] at h1
    exact h1.symm

lemma mem_invariantGroup_iff {X : Type*} (m : Type) (f : (m → n → k) → X)
    (g : Matrix.GeneralLinearGroup n k) :
    g ∈ invariantGroup k n m f ↔ ∀ vs : m → n → k, f (fun i => g.1.mulVec (vs i)) = f vs :=
  Iff.rfl

/-- The symplectic group `Sp(V, ω)` of a bilinear form `ω` on `V = k^n` (intended for `ω`
nondegenerate alternating), at the level of `k`-points: the `g ∈ GL_n(k)` with
`ω(gv, gw) = ω(v, w)`. -/
def spGroup (ω : LinearMap.BilinForm k (n → k)) : Subgroup (Matrix.GeneralLinearGroup n k) :=
  invariantGroup k n (Fin 2) (fun vs => ω (vs 0) (vs 1))

/-- The orthogonal group `O(V, q)` of a quadratic form `q` on `V = k^n`, at the level of
`k`-points: the `g ∈ GL_n(k)` with `q(gv) = q(v)`. (No restriction on the characteristic.) -/
def oGroup (q : QuadraticForm k (n → k)) : Subgroup (Matrix.GeneralLinearGroup n k) :=
  invariantGroup k n (Fin 1) (fun vs => q (vs 0))

/-- The special linear group `SL(V)` at the level of `k`-points: `det g = 1`. -/
def slGroup : Subgroup (Matrix.GeneralLinearGroup n k) :=
  (Matrix.GeneralLinearGroup.det (n := n) (R := k)).ker

/-- A subgroup of `GL_n(k)` as a subgroup of the `k`-points `WithConv (GLHopf k n →ₐ[k] k)`. -/
noncomputable def matrixPoints (S : Subgroup (Matrix.GeneralLinearGroup n k)) :
    Subgroup (WithConv (GLHopf k n →ₐ[k] k)) :=
  S.map (GLHopf.pointsEquiv k k n).symm.toMonoidHom

/-- The Hopf ideal of `GLHopf k n` of the Zariski closure of a subgroup `S ≤ GL_n(k)`. -/
noncomputable def matrixGroupIdeal (S : Subgroup (Matrix.GeneralLinearGroup n k)) :
    Ideal (GLHopf k n) :=
  vanishingIdeal k (GLHopf k n) (matrixPoints k n S)

instance isHopfIdeal_matrixGroupIdeal (S : Subgroup (Matrix.GeneralLinearGroup n k)) :
    (matrixGroupIdeal k n S).IsHopfIdeal k :=
  isHopfIdeal_vanishingIdeal k (GLHopf k n) _

instance isReduced_matrixGroupIdeal (S : Subgroup (Matrix.GeneralLinearGroup n k)) :
    _root_.IsReduced (GLHopf k n ⧸ matrixGroupIdeal k n S) :=
  isReduced_quotient_vanishingIdeal k (GLHopf k n) _

/-- The (reduced) Hopf ideal of `Sp(V, ω) ≤ GL(V)`. -/
noncomputable abbrev spIdeal (ω : LinearMap.BilinForm k (n → k)) : Ideal (GLHopf k n) :=
  matrixGroupIdeal k n (spGroup k n ω)

/-- The (reduced) Hopf ideal of `O(V, q) ≤ GL(V)`. -/
noncomputable abbrev oIdeal (q : QuadraticForm k (n → k)) : Ideal (GLHopf k n) :=
  matrixGroupIdeal k n (oGroup k n q)

/-- The (reduced) Hopf ideal of `SL(V) ≤ GL(V)`: the vanishing ideal of `SL_n(k)`. (It is the
ideal `(det - 1)` of `slIdeal` once the latter is known to be radical.) -/
noncomputable abbrev slGroupIdeal : Ideal (GLHopf k n) :=
  matrixGroupIdeal k n (slGroup k n)

variable [IsAlgClosed k]

/-- The Hopf ideal of `SO(V, q) = O(V, q)°`: the kernel of `GLHopf k n → (GLHopf k n ⧸ I(O)) ⧸
I(O)°`, where `I(O)°` is the ideal of the identity component of `O(V, q)`. -/
noncomputable def soIdeal (q : QuadraticForm k (n → k)) : Ideal (GLHopf k n) :=
  RingHom.ker
    ((Bialgebra.Quotient.mkBialgHom (R := k)
        (identityComponentIdeal k (GLHopf k n ⧸ oIdeal k n q))).comp
      (Bialgebra.Quotient.mkBialgHom (R := k) (oIdeal k n q))).toAlgHom.toRingHom

instance isHopfIdeal_soIdeal (q : QuadraticForm k (n → k)) : (soIdeal k n q).IsHopfIdeal k :=
  isHopfIdeal_ker_bialgHom _

end ClassicalGroups

end GroupScheme

end AlgebraicGeometry
