import Papers.OnRelativeCompleteReducibility.GL.GroundField.GroundFlags
import Papers.OnRelativeCompleteReducibility.GL.Weights.FlagTransport
import Papers.OnRelativeCompleteReducibility.Rationality.Descent.Enlargement

/-! # The split F-model of GL, in geometric coordinates -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

namespace Model

variable {F k : Type u} [Field F] [Field k] [Algebra F k] {n : ℕ}

section Model

variable (F k) (n : ℕ)

abbrev Coord := k ⊗[F] GLHopf F (Fin n)

abbrev Point := Points (Spec[k] (Coord F k n)) (baseSpec k)

/-- Recover ordinary geometric GL coordinates. -/
noncomputable abbrev points : Point F k n →* Pt k (Fin n) :=
  affinePoints (fromScalar F k (Fin n))

lemma bijective : Function.Bijective (points F k n) :=
  AffineChange.points_bijective (scalarEquiv F k (Fin n))

lemma domain [IsAlgClosed k] : IsDomain (Coord F k n) := by
  have := isDomain_glHopf k n
  exact (scalarEquiv F k (Fin n)).symm.toAlgEquiv.toMulEquiv.isDomain _

lemma reductive [IsAlgClosed k] : IsReductive k (Spec[k] (Coord F k n)) := by
  have := domain F k n
  exact isReductive_of_bialgEquiv (scalarEquiv F k (Fin n)).symm (glHopf_isReductive k n)

end Model

variable {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin n)))}
  {P Q : Subgroup (Point F k n)} {H : Subgroup (Pt k (Fin n))}
  {c : Cocharacter k (Spec[k] (Coord F k n))}
  {D E : Set (Submodule F (Fin n → F))}

variable (F) in
/-- The same subgroup scheme in the base-changed coordinate algebra. -/
noncomputable abbrev acting (K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin n)))) :=
  K.preimage (fromScalar F k (Fin n))

variable (F) in
/-- Definition 5.1 for a subgroup of the usual geometric GL points. -/
def RelativeCR (K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin n))))
    (H : Subgroup (Pt k (Fin n))) : Prop :=
  IsRelativelyGCompletelyReducibleOver F (acting F K) (H.comap (points F k n))

noncomputable abbrev geometric (P : Subgroup (Point F k n)) := P.map (points F k n)

noncomputable abbrev flag (P : Subgroup (Point F k n)) := steps (geometric P)

lemma geometric_le : geometric P ≤ geometric Q ↔ P ≤ Q := by
  rw [geometric,geometric,Subgroup.map_le_iff_le_comap,
    Subgroup.comap_map_eq_self_of_injective (bijective F k n).1]

lemma geometric_parabolic (c : Cocharacter k (Spec[k] (Coord F k n))) :
    geometric (F := F) (k := k) (n := n) (dynamicParabolic k (Coord F k n) c) =
      dynamicParabolic k _ (cocharPush (fromScalar F k (Fin n)) c) :=
  AffineChange.map_parabolic (scalarEquiv F k (Fin n)) c

lemma geometric_levi (c : Cocharacter k (Spec[k] (Coord F k n))) :
    geometric (F := F) (k := k) (n := n) (dynamicLevi k (Coord F k n) c) =
      dynamicLevi k _ (cocharPush (fromScalar F k (Fin n)) c) :=
  AffineChange.map_levi (scalarEquiv F k (Fin n)) c

lemma parabolic (hp : IsRParabolic k (Coord F k n) P) :
    IsRParabolic k _ (geometric P) := by
  obtain ⟨c,rfl⟩ := hp
  exact ⟨_,geometric_parabolic c⟩

lemma flag_le (hp : IsRParabolic k (Coord F k n) P) : flag P ⊆ flag Q ↔ Q ≤ P := by
  rw [← geometric_le]
  refine ⟨fun h => ?_,steps_anti⟩
  rw [← flagStab_steps_field (parabolic hp)]
  exact (le_flagStab_steps _).trans (flagStab_anti h)

lemma flag_eq (hp : IsRParabolic k (Coord F k n) P) (hq : IsRParabolic k (Coord F k n) Q) :
    flag P = flag Q ↔ P = Q := by
  rw [le_antisymm_iff, le_antisymm_iff, and_comm]
  exact and_congr (flag_le hq) (flag_le hp)

lemma stable_flag (hp : IsRParabolic k (Coord F k n) P) :
    Stable H (flag P) ↔ H.comap (points F k n) ≤ P := by
  rw [stable_iff,flag,flagStab_steps_field (parabolic hp),← geometric_le]
  change H ≤ geometric P ↔ (H.comap _).map _ ≤ geometric P
  rw [Subgroup.map_comap_eq_self_of_surjective (bijective F k n).2]

lemma flag_extension (d : Cocharacter F (Spec[F] (GLHopf F (Fin n)))) :
    flag (F := F) (k := k) (n := n) (dynamicParabolic k (Coord F k n) (cocharExt k d)) =
      extendSpace k '' steps (dynamicParabolic F _ d) := by
  rw [flag,geometric_parabolic]
  exact steps_extendChar k d

end Model

end AlgebraicGeometry.GroupScheme.«GL»
