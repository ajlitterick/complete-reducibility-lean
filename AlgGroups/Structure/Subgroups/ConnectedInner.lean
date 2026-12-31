import AlgGroups.Structure.Disconnected.FiniteSupplements.Affine
import AlgGroups.Structure.Radical.Commuting
import AlgGroups.Structure.SimpleFactors.Generation
import AlgGroups.Structure.Subgroups.NormalisedReductive
import AlgGroups.Structure.Tori.TorusGeneration

/-! # The connected normaliser acts by inner automorphisms

The connected normaliser acts on the reductive subgroup by inner automorphisms.
-/
open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "inc" I:max => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)

open Subgroup

private theorem reductive_inner [IsDomain A] (hA : IsReductive k (Spec[k] A))
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] [hi : (V I).Normal]
    (hI : IsReductive k (Spec[k] (A ⧸ I))) (x : Pt A) :
    ∃ y ∈ V I, ∀ z ∈ V I, Commute (y⁻¹ * x) z := by
  classical
  let H := V I ⊔ centralizer (V I : Set (Pt A))
  have h (c : Cocharacter k (Spec[k] A)) (t : kˣ) : cocharEval (k := k) c t ∈ H := by
    obtain ⟨n,e,d,b,hn,he,hd,hb,eq⟩ := exists_centralising_mul_cochar_of_normalises I hI c
      (fun _ z hz => hi.conj_mem z hz _)
    obtain ⟨s,rfl⟩ := CentreQuotient.units_pow_surj n hn t
    rw [← he,eq]
    exact H.mul_mem (mem_sup_right (mem_centralizer_iff.mpr fun z hz => hd z hz s)) (mem_sup_left (hb s))
  obtain ⟨T,hT⟩ := exists_isMaxTorusIdeal (k := k) A
  have := hT.isHopfIdeal
  have := hT.isDomain
  let E := Spec.mapMulEquiv (R := k) (S := A) (T := k)
  have ht := (torus_points_le_iff_cocharEval T hT.isTorus (S := H.map E.toMonoidHom)).mpr
    (fun c _ t => ⟨_,h c t,rfl⟩)
  have hh : ⊤ ≤ H := by
    rw [← closure_killSubgroup_union_rootPtSet_eq_top T hA hT,Subgroup.closure_le]
    rintro z (hz|⟨α,hα,b,rfl⟩)
    · obtain ⟨w,hw,he⟩ := ht ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal T _).mpr
        ((mem_killSubgroup_iff T z).mp hz))
      exact E.injective he ▸ hw
    obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset ({0,1,-1} : Finset k)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha
    let s := Units.mk0 a ha.1
    have hs : (s : k)^2 ≠ 1 := by
      change a ^ 2 ≠ 1
      rw [sq]
      exact fun he => (mul_self_eq_one_iff.mp he).elim ha.2.1 ha.2.2
    obtain ⟨γ,hγ,he⟩ := exists_cocharLatticeOf_eq T hT.isTorus ((weylRootDatum T hA hT).coroot α)
    let y := b / ((s : k)^2 - 1)
    have hy : (s : k)^2 * y + -y = b := by
      rw [← sub_eq_add_neg,← sub_one_mul]
      exact mul_div_cancel₀ _ (sub_ne_zero.mpr hs)
    have hm := H.mul_mem (h γ s) (H.inv_mem (h (cocharConj (rootPt T hA hT hα y) γ) s))
    rw [cocharEval_cocharConj,mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc,← mul_assoc,
      torusPt_mul_rootPt_mul_inv T hA hT hα _ (cocharEval_kills T γ hγ s),
      torusPtChar_coroot T hA hT hα hγ he,← rootPt_neg T hA hT hα,← rootPt_add T hA hT hα,hy] at hm
    exact hm
  obtain ⟨y,hy,w,hw,rfl⟩ := mem_sup_of_normal_left.mp (hh (mem_top x))
  refine ⟨y,hy,?_⟩
  rw [inv_mul_cancel_left]
  exact fun z hz => (mem_centralizer_iff.mp hw z hz).symm

theorem connected_inner [IsDomain A]
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] [hi : (V I).Normal]
    (hI : IsReductive k (Spec[k] (A ⧸ I))) (x : Pt A) :
    ∃ y ∈ V I, ∀ z ∈ V I, Commute (y⁻¹ * x) z := by
  obtain ⟨B,_,_,_,_,f,_,hs,hk,_,hr⟩ := isReductive_quotient_unipotentRadical (k := k) (A := A)
  let p := kPointsPullHom (k := k) f
  let U := unipotentRadicalIdeal k A
  have hker : p.ker = V U := SetLike.ext fun x =>
    (MonoidHom.mem_ker.trans (hk x)).trans (mem_killSubgroup_iff _ _).symm
  have hu : (V U).Normal := hker ▸ p.normal_ker
  have : IsDomain (A ⧸ U) := (unipotentRadical_spec (k := k) (A := A)).1
  have hU : IsUnipotent k (Spec[k] (A ⧸ U)) := (unipotentRadical_spec (k := k) (A := A)).2.2.1
  have htriv (a : Pt A) (ha : a ∈ V I) (he : p a = 1) : a = 1 := by
    have haU := (mem_killSubgroup_iff U a).mpr ((hk a).mp he)
    refine eq_one_of_isSemisimplePoint_of_isUnipotentPoint (isSemisimplePoint_of_central I hI ha ?_)
      (isUnipotentPoint_of_killsIdeal hU ((hk a).mp he))
    exact fun b hb => (commute_of_isReductive_of_isUnipotent I U hI hU
      (fun g _ z hz => hu.conj_mem z hz g) (fun g _ z hz => hi.conj_mem z hz g) hb haU).symm
  let J := imageHopfIdeal f I
  have eq : V J = (V I).map p := by
    ext y
    simp only [mem_killSubgroup_iff, Subgroup.mem_map]
    exact killsIdeal_imageHopfIdeal_iff f I y
  have hj : (V J).Normal := eq.symm ▸ hi.map p hs
  have : IsDomain (B ⧸ J) := Ideal.Quotient.isDomain J
  have hJ := isReductive_quotient_of_normal J hr (fun g z hz => hj.conj_mem z hz g)
  obtain ⟨b,hb,hc⟩ := reductive_inner hr J hJ (p x)
  obtain ⟨y,hy,rfl⟩ := eq.le hb
  refine ⟨y,hy,fun z hz => ?_⟩
  have c := hc (p z) (eq.ge ⟨z,hz,rfl⟩)
  have hh := htriv _ ((V I).mul_mem (hi.conj_mem z hz (y⁻¹ * x)) ((V I).inv_mem hz)) (by
    simp only [map_mul,map_inv]
    rw [c.eq]
    group)
  exact mul_right_cancel (mul_right_cancel (show
    (y⁻¹ * x) * z * (y⁻¹ * x)⁻¹ * z⁻¹ = z * (y⁻¹ * x) * (y⁻¹ * x)⁻¹ * z⁻¹ by rw [hh]; group))

end AlgebraicGeometry.GroupScheme
