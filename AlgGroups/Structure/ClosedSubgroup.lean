import AlgGroups.Structure.TorusCent
import AlgGroups.Structure.SubgroupClassSurjective

/-!
# Closed subgroups of an affine algebraic group

Let `G = Spec A` be an affine group scheme over a field `k`. This file bundles a Hopf ideal of `A` as a
closed subgroup of `G`, so that theorems can be stated about subgroups `H ≤ G` and not about ideals. It is a
layer over the existing results, which stay in terms of Hopf ideals: every notion below unfolds to the one for
the ideal `H.ideal`, and `ClosedSubgroup.of I` turns an ideal into a closed subgroup.

* `GPoints k A`: the group `G(k)`, as algebra maps `A → k`.
* `ClosedSubgroup k A`: a closed subgroup of `G`, possibly not reduced. The order is containment of subgroups,
  the reverse of the order of the ideals.
* `H.points`: the subgroup `H(k)` of `G(k)`. `H` coerces to it, and `g ∈ H` means `g ∈ H(k)`.
* `H.toScheme`: `H` as a `ClosedSubgroupScheme`; containment agrees (`toScheme_le_toScheme_iff`).
* `H.IsConnected`, `H.IsReductive`, `H.IsTorus`, `H.IsMaximalTorus`, `H.IsBorel`.
* `H.conj g`: the conjugate `g H g⁻¹`.
* `H.incl : H(k) → G(k)`, and `H.map X`, a closed subgroup `X` of `H` as a closed subgroup of `G`.

As examples of statements in this form: any two maximal tori of a connected group are conjugate
(`IsMaximalTorus.exists_eq_conj`), and so are any two Borel subgroups (`IsBorel.exists_eq_conj`).
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

/-- The group `G(k)` of `k`-points of `G = Spec A`, as algebra maps `A → k` under convolution. -/
abbrev GPoints (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] : Type u :=
  WithConv (A →ₐ[k] k)

/-- A closed subgroup of `G = Spec A`, given by a Hopf ideal of `A`. It need not be reduced. -/
@[ext]
structure ClosedSubgroup (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] where
  /-- The ideal of functions vanishing on the subgroup. -/
  ideal : Ideal A
  /-- The ideal is a Hopf ideal. -/
  isHopfIdeal : ideal.IsHopfIdeal k

namespace ClosedSubgroup

attribute [instance] ClosedSubgroup.isHopfIdeal

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- The closed subgroup `Spec (A ⧸ I)` of a Hopf ideal `I`. -/
def of (I : Ideal A) [h : I.IsHopfIdeal k] : ClosedSubgroup k A := ⟨I, h⟩

@[simp]
lemma ideal_of (I : Ideal A) [I.IsHopfIdeal k] : (of (k := k) I).ideal = I := rfl

/-! ### Containment -/

/-- `H ≤ K` means that `H` is contained in `K`, that is, `K.ideal ≤ H.ideal`. -/
instance : PartialOrder (ClosedSubgroup k A) where
  le H K := K.ideal ≤ H.ideal
  le_refl H := le_refl H.ideal
  le_trans _ _ _ h₁ h₂ := le_trans h₂ h₁
  le_antisymm _ _ h₁ h₂ := ClosedSubgroup.ext (le_antisymm h₂ h₁)

lemma le_iff_ideal_le {H K : ClosedSubgroup k A} : H ≤ K ↔ K.ideal ≤ H.ideal := Iff.rfl

/-- `G` as a closed subgroup of itself. -/
instance : OrderTop (ClosedSubgroup k A) where
  top :=
    { ideal := ⊥
      isHopfIdeal :=
        { counit_eq_zero := fun _ ha => by rw [Ideal.mem_bot.mp ha, map_zero]
          map_mkQ_comul_eq_zero := fun _ ha => by rw [Ideal.mem_bot.mp ha, map_zero, map_zero]
          antipode_mem := fun _ ha => by rw [Ideal.mem_bot.mp ha, map_zero]; exact zero_mem _ } }
  le_top H := (bot_le : (⊥ : Ideal A) ≤ H.ideal)

@[simp]
lemma ideal_top : (⊤ : ClosedSubgroup k A).ideal = ⊥ := rfl

/-! ### Points -/

/-- The subgroup `H(k)` of `G(k)`. -/
noncomputable def points (H : ClosedSubgroup k A) : Subgroup (GPoints k A) :=
  killSubgroup (k := k) H.ideal

noncomputable instance : CoeOut (ClosedSubgroup k A) (Subgroup (GPoints k A)) := ⟨points⟩

instance : Membership (GPoints k A) (ClosedSubgroup k A) := ⟨fun H g => g ∈ H.points⟩

@[simp]
lemma mem_points {H : ClosedSubgroup k A} {g : GPoints k A} : g ∈ H.points ↔ g ∈ H := Iff.rfl

/-- `g ∈ H(k)` iff `g` kills the ideal of `H`. -/
lemma mem_iff {H : ClosedSubgroup k A} {g : GPoints k A} : g ∈ H ↔ ∀ a ∈ H.ideal, g.ofConv a = 0 :=
  mem_killSubgroup_iff H.ideal g

lemma points_mono {H K : ClosedSubgroup k A} (h : H ≤ K) : H.points ≤ K.points :=
  fun _ hg => mem_iff.mpr fun a ha => mem_iff.mp hg a (h ha)

/-- Over an algebraically closed field, containment of a reduced closed subgroup is seen on points. -/
lemma le_iff_points_le [IsAlgClosed k] [Algebra.FiniteType k A] {H K : ClosedSubgroup k A}
    [_root_.IsReduced (A ⧸ H.ideal)] : H ≤ K ↔ H.points ≤ K.points :=
  ⟨points_mono, fun h => le_of_forall_killsIdeal (k := k) K.ideal H.ideal
    fun _ hg => mem_iff.mp (h (mem_iff.mpr hg))⟩

/-! ### The group scheme -/

/-- `H` as a group scheme over `k`. -/
noncomputable abbrev toOver (H : ClosedSubgroup k A) : Over (Spec ↧k) := (Spec ↧(A ⧸ H.ideal)).asOver (Spec ↧k)

/-- `H` as a closed subgroup scheme of `Spec A`. -/
noncomputable def toScheme (H : ClosedSubgroup k A) :
    ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)) :=
  ClosedSubgroupScheme.ofHopfIdeal k A H.ideal

/-- Containment agrees with containment of closed subgroup schemes. -/
lemma toScheme_le_toScheme_iff {H K : ClosedSubgroup k A} : H.toScheme ≤ K.toScheme ↔ H ≤ K :=
  ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff H.ideal K.ideal

/-! ### Classes of closed subgroups -/

/-- `H` is reduced and connected: its coordinate ring `A ⧸ H.ideal` is a domain. -/
def IsConnected (H : ClosedSubgroup k A) : Prop := IsDomain (A ⧸ H.ideal)

/-- `H` is reductive (not necessarily connected). -/
def IsReductive (H : ClosedSubgroup k A) : Prop := GroupScheme.IsReductive k H.toOver

/-- `H` is a torus. -/
def IsTorus (H : ClosedSubgroup k A) : Prop := IsTorusIdeal k A H.ideal

/-- `H` is a maximal torus of `G`: maximal among the tori contained in `G`. -/
def IsMaximalTorus (H : ClosedSubgroup k A) : Prop := Maximal IsTorus H

/-- `H` is a Borel subgroup of `G`. -/
def IsBorel (H : ClosedSubgroup k A) : Prop := IsBorelIdeal k A H.ideal

lemma IsTorus.isConnected {H : ClosedSubgroup k A} (h : H.IsTorus) : H.IsConnected := h.isDomain

lemma IsMaximalTorus.isTorus {H : ClosedSubgroup k A} (h : H.IsMaximalTorus) : H.IsTorus := h.1

/-- `IsMaximalTorus` agrees with the notion for ideals. -/
lemma isMaximalTorus_iff {H : ClosedSubgroup k A} :
    H.IsMaximalTorus ↔ IsMaxTorusIdeal k A H.ideal := by
  constructor
  · intro h
    refine ⟨h.1, fun J hJ hle => ?_⟩
    exact le_antisymm hle (h.2 (y := ⟨J, hJ.isHopfIdeal⟩) hJ hle)
  · intro h
    refine ⟨h.toIsTorusIdeal, fun K hK hle => ?_⟩
    exact (h.eq_of_le K.ideal hK hle).ge

/-- A Borel subgroup is a maximal connected solvable closed subgroup. -/
lemma isBorel_iff {H : ClosedSubgroup k A} :
    H.IsBorel ↔ Maximal
      (fun K : ClosedSubgroup k A => K.IsConnected ∧ Group.IsSolvable (GPoints k (A ⧸ K.ideal))) H := by
  constructor
  · rintro ⟨_, hd, hs, hmax⟩
    refine ⟨⟨hd, hs⟩, fun K hK hle => ?_⟩
    have : IsDomain (A ⧸ K.ideal) := hK.1
    exact (hmax K.ideal hK.2 hle).ge
  · intro h
    refine ⟨H.isHopfIdeal, h.1.1, h.1.2, fun J hJ hd hs hle => ?_⟩
    exact le_antisymm hle (h.2 (y := ⟨J, hJ⟩) ⟨hd, hs⟩ hle)

/-! ### Conjugation -/

section Conj

variable [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]

/-- The conjugate `g H g⁻¹`. -/
noncomputable def conj (H : ClosedSubgroup k A) (g : GPoints k A) : ClosedSubgroup k A where
  ideal := Ideal.comap (conjAlgEquiv g).toRingHom H.ideal
  isHopfIdeal := by
    let φ : A →ₐc[k] (A ⧸ H.ideal) :=
      (Bialgebra.Quotient.mkBialgHom H.ideal).comp (conjBialgEquiv g).toBialgHom
    have hker : RingHom.ker φ.toAlgHom.toRingHom =
        Ideal.comap (conjAlgEquiv g).toRingHom H.ideal := by
      ext a
      change Ideal.Quotient.mk H.ideal (conjAlgEquiv g a) = 0 ↔ conjAlgEquiv g a ∈ H.ideal
      exact Ideal.Quotient.eq_zero_iff_mem
    exact hker ▸ isHopfIdeal_ker_bialgHom φ

lemma ideal_conj (H : ClosedSubgroup k A) (g : GPoints k A) :
    (H.conj g).ideal = Ideal.comap (conjAlgEquiv g).toRingHom H.ideal := rfl

/-- `x ∈ g H g⁻¹` iff `g⁻¹ x g ∈ H`. -/
lemma mem_conj {H : ClosedSubgroup k A} {g x : GPoints k A} : x ∈ H.conj g ↔ g⁻¹ * x * g ∈ H := by
  rw [mem_iff, mem_iff]
  constructor
  · intro h a ha
    have h1 := AlgHom.congr_fun (comp_conjAlgEquiv_symm x g) a
    change x.ofConv ((conjAlgEquiv g).symm a) = (g⁻¹ * x * g).ofConv a at h1
    rw [← h1]
    refine h _ ?_
    change conjAlgEquiv g ((conjAlgEquiv g).symm a) ∈ H.ideal
    rwa [AlgEquiv.apply_symm_apply]
  · intro h a ha
    have h1 := AlgHom.congr_fun (comp_conjAlgEquiv_symm x g) (conjAlgEquiv g a)
    change x.ofConv ((conjAlgEquiv g).symm (conjAlgEquiv g a)) =
      (g⁻¹ * x * g).ofConv (conjAlgEquiv g a) at h1
    rw [AlgEquiv.symm_apply_apply] at h1
    rw [h1]
    exact h _ ha

/-- `(g H g⁻¹)(k) = g H(k) g⁻¹`. -/
lemma points_conj (H : ClosedSubgroup k A) (g : GPoints k A) :
    (H.conj g).points = conjSubgroup g H.points := by
  ext x
  rw [mem_conjSubgroup_iff]
  exact mem_conj

/-- A conjugate of a maximal torus is a maximal torus. -/
lemma IsMaximalTorus.conj {T : ClosedSubgroup k A} (hT : T.IsMaximalTorus) (g : GPoints k A) :
    (T.conj g).IsMaximalTorus :=
  isMaximalTorus_iff.mpr ((isMaximalTorus_iff.mp hT).conj g)

end Conj

section Conjugacy

variable [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A]

/-- **Maximal tori are conjugate**: if `S` and `T` are maximal tori of a connected group `G`, then
`S = g T g⁻¹` for some `g ∈ G(k)`. -/
theorem IsMaximalTorus.exists_eq_conj {S T : ClosedSubgroup k A} (hS : S.IsMaximalTorus)
    (hT : T.IsMaximalTorus) : ∃ g : GPoints k A, S = T.conj g := by
  have hS' := isMaximalTorus_iff.mp hS
  have hT' := isMaximalTorus_iff.mp hT
  have := hS'.isDomain
  have := hT'.isDomain
  obtain ⟨g, hg⟩ := maximalTori_conjugate (k := k) S.ideal hS'.isTorus hS'.forall_eq
    T.ideal hT'.isTorus hT'.forall_eq
  exact ⟨g, ClosedSubgroup.ext hg.symm⟩

/-- **Borel subgroups are conjugate**: if `B` and `B'` are Borel subgroups of a connected group `G`, then
`B = g B' g⁻¹` for some `g ∈ G(k)`. -/
theorem IsBorel.exists_eq_conj {B B' : ClosedSubgroup k A} (hB : B.IsBorel) (hB' : B'.IsBorel) :
    ∃ g : GPoints k A, B = B'.conj g := by
  obtain ⟨g, hg⟩ := borelIdeals_conjugate (k := k) hB' hB
  exact ⟨g, ClosedSubgroup.ext hg.symm⟩

end Conjugacy

/-! ### Subgroups of a subgroup -/

/-- The inclusion `H(k) → G(k)`. -/
noncomputable def incl (H : ClosedSubgroup k A) : GPoints k (A ⧸ H.ideal) →* GPoints k A :=
  kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) H.ideal)

lemma incl_injective (H : ClosedSubgroup k A) : Function.Injective H.incl :=
  kPointsPullHom_mk_injective H.ideal

lemma range_incl (H : ClosedSubgroup k A) : H.incl.range = H.points := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    exact mem_iff.mpr (killsIdeal_kPointsPullHom_mk H.ideal x)
  · intro hg
    exact exists_kPointsPullHom_mk_eq H.ideal (mem_iff.mp hg)

/-- A closed subgroup `X` of `H`, as a closed subgroup of `G`. -/
noncomputable def map (H : ClosedSubgroup k A) (X : ClosedSubgroup k (A ⧸ H.ideal)) : ClosedSubgroup k A where
  ideal := X.ideal.comap (Ideal.Quotient.mk H.ideal)
  isHopfIdeal := isHopfIdeal_comap_mk H.ideal X.ideal

lemma map_le (H : ClosedSubgroup k A) (X : ClosedSubgroup k (A ⧸ H.ideal)) : H.map X ≤ H := by
  intro a ha
  change Ideal.Quotient.mk H.ideal a ∈ X.ideal
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  exact zero_mem _

/-- The points of `X ≤ H` in `G(k)` are the image of `X(k) ≤ H(k)`. -/
lemma points_map (H : ClosedSubgroup k A) (X : ClosedSubgroup k (A ⧸ H.ideal)) :
    (H.map X).points = X.points.map H.incl := by
  ext g
  constructor
  · intro hg
    have hgH : g ∈ H := points_mono (H.map_le X) hg
    obtain ⟨x, rfl⟩ := exists_kPointsPullHom_mk_eq H.ideal (mem_iff.mp hgH)
    refine ⟨x, mem_iff.mpr fun b hb => ?_, rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact mem_iff.mp hg a hb
  · rintro ⟨x, hx, rfl⟩
    exact mem_iff.mpr fun a ha => mem_iff.mp hx (Ideal.Quotient.mk H.ideal a) ha

/-! ### Closed connected subgroups of `G(k)` -/

/-- The closed subgroup with a given group of points: the Zariski closure of `X ≤ G(k)`. -/
noncomputable def closure (X : Subgroup (GPoints k A)) : ClosedSubgroup k A :=
  of (vanishingIdeal k A X)

lemma points_closure {X : Subgroup (GPoints k A)} (hX : IsZariskiClosedPoints X) :
    (closure X).points = X :=
  killSubgroup_vanishingIdeal_eq hX

lemma isConnected_closure {X : Subgroup (GPoints k A)} (hX : IsConnectedClosedPoints X) :
    (closure X).IsConnected :=
  (Ideal.Quotient.isDomain_iff_prime _).mpr hX.2

lemma IsConnected.isConnectedClosedPoints [IsAlgClosed k] [Algebra.FiniteType k A]
    {H : ClosedSubgroup k A} (hH : H.IsConnected) : IsConnectedClosedPoints H.points := by
  have : IsDomain (A ⧸ H.ideal) := hH
  exact isConnectedClosedPoints_killSubgroup_of_isDomain H.ideal

end ClosedSubgroup

end GroupScheme
end AlgebraicGeometry
