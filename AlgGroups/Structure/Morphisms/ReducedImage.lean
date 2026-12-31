import AlgGroups.Structure.Borel.ChevalleyQuotient
import AlgGroups.Structure.Lie.FixedUnipotent
import AlgGroups.Structure.Radical.RadicalImage
import AlgGroups.Structure.Radical.UnipotentRadicalParabolic
import AlgGroups.Structure.Subgroups.SubgroupClassSurjective

/-! # Reduced images and common quotients -/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)

/-- Factor a map from a reduced group through the reduced closed image.
Used for N → f(N) and K → f(K). -/
theorem image_projection [_root_.IsReduced A] (f : B →ₐc[k] A) :
    let R := vanishingIdeal k B (pull f).range
    ∃ q : (B ⧸ R) →ₐc[k] A, Function.Surjective (pull q) ∧
      (inc R).comp (pull q) = pull f := by
  intro R
  have h (b : B) (hb : b ∈ R) : f b = 0 := by
    apply eq_zero_of_forall_ofConv (k := k)
    intro x
    exact (mem_vanishingIdeal_iff k B _ b).mp hb _ ⟨x,rfl⟩
  let q := quotLiftBialgHom R f h
  have eq : (inc R).comp (pull q) = pull f := by
    rw [← kPointsPullHom_comp, show q.comp (mkH R) = f from
      BialgHom.ext (quotLiftBialgHom_mk R f h)]
  refine ⟨q,?_,eq⟩
  intro y
  have hy : KillsIdeal k B (RingHom.ker f.toAlgHom.toRingHom) (inc R y) := by
    intro b hb
    apply killsIdeal_kPointsPullHom_mk R y
    apply (mem_vanishingIdeal_iff k B _ b).mpr
    rintro _ ⟨x,rfl⟩
    change x.ofConv (f b) = 0
    rw [show f b = 0 from hb,map_zero]
  obtain ⟨x,hx⟩ := exists_kPointsPullHom_eq_of_killsIdeal_ker f hy
  exact ⟨x,kPointsPullHom_mk_injective R (by rw [← MonoidHom.comp_apply,eq,hx])⟩

/-- Inside f(N), quotient by f(C). Pulling this quotient back to N gives
kernel C exactly. No identification of f(C) with a larger centraliser is needed. -/
theorem common_quotient [_root_.IsReduced B] (f : B →ₐc[k] A)
    (hs : Function.Surjective (pull f)) (X : Subgroup (Pt A)) (hn : X.Normal)
    (C : Subgroup (Pt A)) (hc : C = centralizer (X : Set (Pt A)))
    (hk : (pull f).ker ≤ C) :
    ∃ (Q : Type u) (_ : CommRing Q) (_ : HopfAlgebra k Q) (_ : Algebra.FiniteType k Q)
      (_ : _root_.IsReduced Q) (p : Q →ₐc[k] B), Function.Surjective (pull p) ∧
        (pull p).ker = C.map (pull f) ∧ (pull (f.comp p)).ker = C := by
  let J := vanishingIdeal k A C
  have hJ : V J = C := by
    refine le_antisymm ?_ (le_killSubgroup_vanishingIdeal C)
    intro x hx
    rw [hc]
    apply (killsIdeal_centraliserSetIdeal_kPoints_iff k A X x).mp
    exact killsIdeal_of_mem_killSubgroup_vanishingIdeal
      (fun y hy => (killsIdeal_centraliserSetIdeal_kPoints_iff k A X y).mpr (hc.le hy)) hx
  let L := imageHopfIdeal f J
  have hL : V L = C.map (pull f) := by
    conv_rhs => rw [← hJ]
    ext x
    simp only [mem_map,mem_killSubgroup_iff]
    exact killsIdeal_imageHopfIdeal_iff f J x
  have hC : C.Normal := by rw [hc]; infer_instance
  have hl : (V L).Normal := hL.symm ▸ hC.map _ hs
  obtain ⟨Q,_,_,_,_,p,_,hp,hker,_⟩ := exists_affine_quotient_of_normal L
    (fun g x hx => (mem_killSubgroup_iff _ _).mp
      (hl.conj_mem _ ((mem_killSubgroup_iff _ _).mpr hx) g))
  have he : (pull p).ker = C.map (pull f) := by
    rw [← hL]
    exact SetLike.ext fun x => (MonoidHom.mem_ker.trans (hker x)).trans
      (mem_killSubgroup_iff _ _).symm
  refine ⟨Q,inferInstance,inferInstance,inferInstance,inferInstance,p,hp,he,?_⟩
  change (pull p).ker.comap (pull f) = C
  rw [he,Subgroup.comap_map_eq_self hk]

end AlgebraicGeometry.GroupScheme
