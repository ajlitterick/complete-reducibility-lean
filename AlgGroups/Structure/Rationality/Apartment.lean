import AlgGroups.Structure.Disconnected.ConnectedActor
import AlgGroups.Structure.Kempf.TorusLattice
import AlgGroups.Structure.Rationality.IntermediateField

/-! # The lattice of E-rational cocharacters in one geometric torus -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u

namespace AlgebraicGeometry.GroupScheme

variable {F E k A B : Type u} [Field F] [Field E] [Field k]
  [Algebra F E] [Algebra F k] [Algebra E k] [IsScalarTower F E k]
  [CommRing A] [HopfAlgebra F A] [CommRing B] [HopfAlgebra k B]
  {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A))}
  {f : (k ⊗[F] A) →ₐc[k] B}
local notation:max "Gr" => (k ⊗[F] A)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

variable (E K) in
abbrev YOver := { c : Cocharacter k (Spec[k] Gr) // YIn E K c }

variable (E K f) in
noncomputable def actorPoints : Subgroup (Pt B) := (pointsOver E K).comap (pull f)

noncomputable def ConnectedActor.lift (ha : ConnectedActor K f) (x : YOver E K) :
    Cocharacter k (Spec[k] B) := (ha.full _ x.2.2).choose

omit [Algebra F E] [IsScalarTower F E k] in
theorem ConnectedActor.lift_eq (ha : ConnectedActor K f) (x : YOver E K) :
    cocharPush f (ha.lift x) = x.val :=
  (ha.full _ x.2.2).choose_spec

variable [IsAlgClosed k]

omit [IsAlgClosed k] in
theorem yIn_zero (E : Type u) [Field E] [Algebra F E] [Algebra E k] [IsScalarTower F E k]
    (K : ClosedSubgroupScheme (Spec[k] Gr)) :
    YIn E K (trivialCocharacter k (Spec[k] Gr)) := by
  have h := rationalIn_trivial (K := K) (F := F)
  refine ⟨?_,h.2⟩
  obtain ⟨a,ha⟩ := h.1
  rw [← ha]
  intro y n
  rw [cocharAlg_cocharExt_one_tmul,laurentMap_coeff]
  exact ⟨algebraMap F E _,IsScalarTower.algebraMap_apply F E k _⟩

variable {T : Ideal B} [T.IsHopfIdeal k] {hT : IsTorus k (Spec[k] (B ⧸ T))}
  {L : Submodule ℤ (CocharLattice k T)}

/-- The E-rational points of the cocharacter lattice form a submodule.
No splitting hypothesis on the chosen geometric torus T is needed. -/
def IsRationalLattice (E : Type u) [Field E] [Algebra F E] [Algebra E k] [IsScalarTower F E k]
    (K : ClosedSubgroupScheme (Spec[k] Gr)) (f : Gr →ₐc[k] B)
    (hT : IsTorus k (Spec[k] (B ⧸ T))) (L : Submodule ℤ (CocharLattice k T)) : Prop :=
  ∀ y, y ∈ L ↔ YIn E K (cocharPush f (torusCochar T hT y))

variable (E K f hT) in
theorem exists_rationalLattice [Algebra.FiniteType k B] [IsDomain (B ⧸ T)] :
    ∃ L : Submodule ℤ (CocharLattice k T), IsRationalLattice E K f hT L := by
  let D : AddSubgroup (CocharLattice k T) :=
    { carrier := {y | YIn E K (cocharPush f (torusCochar T hT y))}
      zero_mem' := by
        change YIn E K _
        rw [show cocharPush f (torusCochar T hT 0) = trivialCocharacter k _ from
          cochar_ext_eval fun t => by rw [push_eval,torusCochar_zero,map_one,cocharEval_trivialCocharacter]]
        exact yIn_zero E K
      add_mem' := fun {x y} hx hy =>
        YIn.combine hx hy (m := 1) (n := 1) fun t => by
          simp only [push_eval,torusCochar_add,map_mul,zpow_one]
      neg_mem' := fun {x} hx =>
        YIn.combine hx hx (m := -1) (n := 0) fun t => by
          simp only [push_eval,torusCochar_neg,map_inv,zpow_neg_one,zpow_zero,mul_one] }
  exact ⟨D.toIntSubmodule, fun _ => Iff.rfl⟩

noncomputable def IsRationalLattice.chart (hL : IsRationalLattice E K f hT L)
    (i : actorPoints E K f) (y : L) : YOver E K :=
  ⟨cocharConj (pull f i.val) (cocharPush f (torusCochar T hT y)),
    ((hL _).mp y.property).conj i.property⟩

theorem IsRationalLattice.lift_chart (hL : IsRationalLattice E K f hT L)
    (ha : ConnectedActor K f) (i : actorPoints E K f) (y : L) :
    ha.lift (hL.chart i y) = cocharConj i.val (torusCochar T hT y) := by
  apply ha.push_inj
  rw [ha.lift_eq,WeightFiltration.cocharPush_cocharConj]
  rfl

theorem IsRationalLattice.inj (hL : IsRationalLattice E K f hT L)
    (ha : ConnectedActor K f) (i : actorPoints E K f) :
    Function.Injective (hL.chart i) := by
  intro x y he
  have h := congrArg (fun z : YOver E K => cocharConj i.val⁻¹ (ha.lift z)) he
  simp only [hL.lift_chart,cocharConj_cocharConj,inv_mul_cancel,cocharConj_one] at h
  exact Subtype.ext (torusCochar_inj T hT h)

end AlgebraicGeometry.GroupScheme
