import CompleteReducibility.CitedResults
import CompleteReducibility.MathlibBridge
import AlgGroups.Foundations.ClassicalGroups
import AlgGroups.Foundations.GLReductive.Main

/-!
# `G`-complete reducibility in the classical groups, in terms of `V = k^n`

For `k = k̄` and a closed subgroup `G = Spec (GLHopf k n ⧸ I)` of `GL_n` (given by a Hopf ideal
`I`), a closed subgroup of `G` is given by a Hopf ideal `K'` of `GLHopf k n ⧸ I`. This file
defines, for such a pair `(I, K')`:

* `IsCRInClosed k n I K'`: `K'` is `G`-completely reducible;
* `IsCRInGL k n I K'`: `K'`, regarded as a closed subgroup of `GL_n`, is `GL_n`-completely
  reducible;
* `pullMatrixGroup k n I K'`: its `k`-points as a subgroup of `GL_n(k)`;

and proves that `IsCRInGL` is semisimplicity of `V` (`isCRInGL_iff_isSemisimpleRepresentation`,
from Serre's theorem for `GL_n`), and the case `G = SL(V)` of the classical equivalence
(`isCRInClosed_slGroupIdeal_iff`), modulo `GCRIffNormalSubgroupCR` (Bate–Martin–Röhrle,
J. reine angew. Math. 621 (2008), Prop. 2.8).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

section ClassicalGCR

variable (k : Type u) [Field k] [IsAlgClosed k] (n : Type) [Fintype n] [DecidableEq n]
  (I : Ideal (GLHopf k n)) [I.IsHopfIdeal k] (K' : Ideal (GLHopf k n ⧸ I)) [K'.IsHopfIdeal k]

/-- The closed subgroup `K'` of `G = Spec (GLHopf k n ⧸ I)` is `G`-completely reducible. -/
def IsCRInClosed : Prop :=
  IsGCompletelyReducible k (GLHopf k n ⧸ I)
    ((killSubgroup (k := k) K').map
      (Spec.mapMulEquiv (R := k) (S := GLHopf k n ⧸ I) (T := k)).toMonoidHom)

/-- The `k`-points of the closed subgroup `K'` of `G = Spec (GLHopf k n ⧸ I) ≤ GL_n`, as a
subgroup of `GL_n(k)`. -/
noncomputable def pullMatrixGroup : Subgroup (Matrix.GeneralLinearGroup n k) :=
  ((killSubgroup (k := k) K').map
    (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I))).map
    (GLHopf.pointsEquiv k k n).toMonoidHom

/-- The closed subgroup `K'` of `G ≤ GL_n`, regarded as a closed subgroup of `GL_n`, is
`GL_n`-completely reducible. -/
def IsCRInGL : Prop :=
  IsGCompletelyReducible k (GLHopf k n)
    (((killSubgroup (k := k) K').map
      (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I))).map
      (Spec.mapMulEquiv (R := k) (S := GLHopf k n) (T := k)).toMonoidHom)

omit [IsAlgClosed k] in
/-- **Serre's theorem for `GL(V)`, for a closed subgroup of a closed subgroup**: `K'` is
`GL_n`-completely reducible iff `k^n` is a semisimple representation of its points. -/
theorem isCRInGL_iff_isSemisimpleRepresentation :
    IsCRInGL k n I K' ↔ (GL.representation k (pullMatrixGroup k n I K')).IsSemisimpleRepresentation := by
  rw [← GL.isGCompletelyReducible_iff_isSemisimpleRepresentation]
  unfold IsCRInGL pullMatrixGroup
  rw [Subgroup.map_map, Subgroup.map_map, Subgroup.map_map]
  have : (GL.ofMatrix k).toMonoidHom.comp (GLHopf.pointsEquiv k k n).toMonoidHom =
      (Spec.mapMulEquiv (R := k) (S := GLHopf k n) (T := k)).toMonoidHom := by
    ext y
    simp [GL.ofMatrix]
  rw [this]


/-! ### `SL(V)` -/

omit [IsAlgClosed k] in
/-- Evaluating the determinant function on a point of `GL_n` gives the determinant of the
matrix. -/
lemma eval_detPoly (f : WithConv (GLHopf k n →ₐ[k] k)) :
    f.ofConv (matToGL k n (detPoly k n)) = ((GLHopf.pointsEquiv k k n f : Matrix n n k)).det := by
  calc f.ofConv (matToGL k n (detPoly k n))
      = ((f.ofConv.comp (matToGL k n)).toRingHom.mapMatrix (genericMatrix k n)).det :=
        RingHom.map_det (f.ofConv.comp (matToGL k n)).toRingHom (genericMatrix k n)
    _ = ((GLHopf.pointsEquiv k k n f : Matrix n n k)).det := by
        congr 1

omit [IsAlgClosed k] in
/-- A point killing the ideal of `SL_n(k)` has determinant `1`, i.e. is a point of `SL_n(k)`. -/
lemma det_eq_one_of_killsIdeal_slGroupIdeal (g : WithConv (GLHopf k n →ₐ[k] k))
    (hg : KillsIdeal k (GLHopf k n) (slGroupIdeal k n) g) :
    ((GLHopf.pointsEquiv k k n g : Matrix n n k)).det = 1 := by
  have hmem : matToGL k n (detPoly k n) - 1 ∈ slGroupIdeal k n := by
    intro h hh
    obtain ⟨M, hM, rfl⟩ := hh
    have h1 : (Matrix.GeneralLinearGroup.det M : kˣ) = 1 := hM
    have h2 : ((M : Matrix n n k)).det = 1 := by
      have := congrArg (fun u : kˣ => (u : k)) h1
      simpa using this
    simp only [map_sub, map_one]
    rw [eval_detPoly]
    simp [h2]
  have := hg _ hmem
  rw [map_sub, map_one, eval_detPoly, sub_eq_zero] at this
  exact this

/-- **Complete reducibility in `SL(V)`**: for `G = SL(V)` and `K'` a closed subgroup of `G`, `K'` is
`G`-completely reducible iff `k^n` is a semisimple representation of its points. This uses
`GCRIffNormalSubgroupCR` (Bate–Martin–Röhrle, J. reine angew. Math. 621 (2008), Prop. 2.8) for the
normal subgroup `SL(V) ≤ GL(V)`. -/
theorem isCRInClosed_slGroupIdeal_iff (hP : GCRIffNormalSubgroupCR k (GLHopf k n))
    (K' : Ideal (GLHopf k n ⧸ slGroupIdeal k n)) [K'.IsHopfIdeal k] :
    IsCRInClosed k n (slGroupIdeal k n) K' ↔
      (GL.representation k (pullMatrixGroup k n (slGroupIdeal k n) K')).IsSemisimpleRepresentation := by
  rw [← isCRInGL_iff_isSemisimpleRepresentation]
  refine (hP inferInstance (slGroupIdeal k n) inferInstance ?_ K').symm
  intro g m hm
  rw [mem_killSubgroup_iff] at hm ⊢
  intro a ha
  have hdet := det_eq_one_of_killsIdeal_slGroupIdeal k n m hm
  -- the conjugate has determinant `1`, hence lies in `SL_n(k)` and kills the vanishing ideal
  have hconj : g * m * g⁻¹ ∈ matrixPoints k n (slGroup k n) := by
    refine ⟨(GLHopf.pointsEquiv k k n) (g * m * g⁻¹), ?_, by simp⟩
    change Matrix.GeneralLinearGroup.det ((GLHopf.pointsEquiv k k n) (g * m * g⁻¹)) = 1
    apply Units.ext
    simp only [map_mul, map_inv, Matrix.GeneralLinearGroup.val_det_apply, Units.val_mul]
    rw [hdet, mul_one, ← Matrix.GeneralLinearGroup.val_det_apply]
    simp only [Units.val_one, Units.val_inv_eq_inv_val]
    exact mul_inv_cancel₀ (Units.ne_zero _)
  exact ha _ hconj

end ClassicalGCR

end GroupScheme

end AlgebraicGeometry
