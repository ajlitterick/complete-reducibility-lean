import AlgGroups.Foundations.Dimension
import AlgGroups.Foundations.HopfPoints
import AlgGroups.Foundations.IdentityComponent

/-! # Dimension of orbit maps with prescribed fibres

Noetherianity gives a finite set of equations detecting whether two
points have the same image. For fibres given by stabiliser cosets,
translation identifies each fibre with the stabiliser. The generic
fibre theorem then determines its dimension. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme


variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)


theorem finite_orbit_equations {R : Type u} [CommRing R] [Algebra k R]
    (θ : R →ₐ[k] B) :
    ∃ s : Finset R, ∀ g h : Pt B, (∀ f ∈ s, g.ofConv (θ f) = h.ofConv (θ f)) →
      ∀ f, g.ofConv (θ f) = h.ofConv (θ f) := by
  let d (f : R) := θ f ⊗ₜ[k] (1 : B) - (1 : B) ⊗ₜ[k] θ f
  let I (f : R) := Ideal.span {d f}
  have : Algebra.FiniteType k (B ⊗[k] B) := algebraFiniteType_tensorProduct
  have : IsNoetherianRing (B ⊗[k] B) := Algebra.FiniteType.isNoetherianRing k _
  have hc : IsCompactElement (⨆ f, I f) :=
    (Submodule.fg_iff_compact _).mp (Ideal.fg_of_isNoetherianRing _)
  obtain ⟨s,hs⟩ := hc.exists_finset_of_le_iSup I le_rfl
  refine ⟨s,fun g h hgh f => ?_⟩
  let e := Algebra.TensorProduct.lift g.ofConv h.ofConv (fun _ _ => Commute.all _ _)
  have he (a : R) : I a ≤ RingHom.ker e.toRingHom ↔ g.ofConv (θ a) = h.ofConv (θ a) := by
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    change e (d a) = 0 ↔ _
    simp [e,d,sub_eq_zero]
  exact (he f).mp ((le_iSup I f).trans (hs.trans (iSup_le fun a =>
    iSup_le fun ha => (he a).mpr (hgh a ha))))

variable [IsAlgClosed k]

/-- The reduced ideal of a set of equations whose zero set is a group. -/
theorem radical_of_point_equations (I : Ideal B) (S : Subgroup (Pt B))
    (h : ∀ x : Pt B, KillsIdeal k B I x ↔ x ∈ S) :
    I.radical = vanishingIdeal k B S := by
  ext a
  constructor
  · rintro ⟨n,hn⟩ g hg
    exact eq_zero_of_pow_eq_zero (n := n) (by rw [← map_pow]; exact (h g).mpr hg _ hn)
  · intro ha
    have hn : IsNilpotent (Ideal.Quotient.mk I a) := by
      apply isNilpotent_of_forall_algHom_eq_zero (k := k)
      intro φ
      let g : Pt B := toConv (φ.comp (Ideal.Quotient.mkₐ k I))
      apply ha g
      exact (h g).mp fun b hb => by
        change φ (Ideal.Quotient.mk I b) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb,map_zero]
    obtain ⟨n,hn⟩ := hn
    exact ⟨n,Ideal.Quotient.eq_zero_iff_mem.mp (by rwa [map_pow])⟩

section Fibre

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R] [IsDomain B]

omit [IsAlgClosed k] [IsDomain B] [Algebra.FiniteType k B] [Algebra.FiniteType k R] in
theorem fibre_iff (C : Subalgebra k B) (g h : Pt B) :
    KillsIdeal k B ((RingHom.ker (g.ofConv.comp C.val).toRingHom).map C.val.toRingHom) h ↔
      ∀ a : C, h.ofConv a.1 = g.ofConv a.1 := by
  change Ideal.map _ _ ≤ RingHom.ker h.ofConv.toRingHom ↔ _
  rw [Ideal.map_le_iff_le_comap]
  constructor
  · intro hker a
    have hz := hker (x := a - algebraMap k C (g.ofConv a.1)) (by
      change g.ofConv (C.val (a - algebraMap k C (g.ofConv a.1))) = 0
      rw [map_sub,AlgHom.commutes,map_sub,AlgHom.commutes,Algebra.algebraMap_self,
        RingHom.id_apply]; exact sub_self _)
    change h.ofConv (C.val (a - algebraMap k C (g.ofConv a.1))) = 0 at hz
    rw [map_sub,AlgHom.commutes,map_sub,AlgHom.commutes,Algebra.algebraMap_self,
      RingHom.id_apply,sub_eq_zero] at hz
    exact hz
  · intro he a ha
    change h.ofConv a.1 = 0
    rw [he]
    exact ha

theorem orbit_dimension (θ : R →ₐ[k] B) (S : Subgroup (Pt B))
    (hf : ∀ x y : Pt B, (∀ a, x.ofConv (θ a) = y.ofConv (θ a)) ↔ y⁻¹ * x ∈ S) :
    algDim (R ⧸ RingHom.ker θ.toRingHom) + algDim (B ⧸ vanishingIdeal k B S) = algDim B := by
  let C := θ.range
  have : Algebra.FiniteType k C :=
    Algebra.FiniteType.of_surjective θ.rangeRestrict θ.rangeRestrict_surjective
  obtain ⟨s,hs,hfib⟩ := fiber_dimension_generic C.val Subtype.val_injective
  obtain ⟨g',hg⟩ := exists_algHom_ne_zero_of_isReduced (k := k)
    (A := B) (show s.1 ≠ 0 from fun e => hs (Subtype.ext e))
  let g : Pt B := toConv g'
  obtain ⟨_,hd⟩ := hfib (g.ofConv.comp C.val) hg
  let I := (RingHom.ker (g.ofConv.comp C.val).toRingHom).map C.val.toRingHom
  let J := I.map (leftTransAlgEquiv g).toRingHom
  have he : J.radical = vanishingIdeal k B S := by
    apply radical_of_point_equations
    intro x
    have e : KillsIdeal k B J x ↔ KillsIdeal k B I (g*x) := by
      change I.map _ ≤ RingHom.ker x.ofConv.toRingHom ↔ _
      rw [Ideal.map_le_iff_le_comap]
      change (∀ ⦃a⦄, a ∈ I → (x.ofConv.comp (leftTransAlgHom g)) a = 0) ↔ _
      rw [comp_leftTransAlgHom]
      exact ⟨fun h a ha => h ha,fun h a ha => h a ha⟩
    have hf' := hf (g*x) g
    rw [inv_mul_cancel_left] at hf'
    rw [e,fibre_iff C g,← hf']
    constructor
    · intro h a
      exact h (θ.rangeRestrict a)
    · rintro h ⟨_,a,rfl⟩
      exact h a
  have heq : algDim (R ⧸ RingHom.ker θ.toRingHom) = algDim C :=
    algDim_eq_of_ringEquiv (Ideal.quotientKerEquivRange θ).toRingEquiv
  rw [heq,
    ← he,algDim_quotient_radical,← algDim_eq_of_ringEquiv
      (Ideal.quotientEquiv I J (leftTransAlgEquiv g).toRingEquiv rfl)]
  exact hd.symm

omit [IsAlgClosed k] [Algebra.FiniteType k B] in
theorem orbit_dimension_lt (θ ψ : R →ₐ[k] B)
    (h : RingHom.ker θ.toRingHom < RingHom.ker ψ.toRingHom) :
    algDim (R ⧸ RingHom.ker ψ.toRingHom) < algDim (R ⧸ RingHom.ker θ.toRingHom) := by
  let I := RingHom.ker θ.toRingHom
  let J := RingHom.ker ψ.toRingHom
  have : IsDomain (R ⧸ I) := (Ideal.Quotient.isDomain_iff_prime _).mpr (RingHom.ker_isPrime _)
  have : J.IsPrime := RingHom.ker_isPrime _
  have htop : J.map (Ideal.Quotient.mk I) ≠ ⊤ :=
    (Ideal.isPrime_map_quotientMk_of_isPrime h.le).ne_top
  have hn : J.map (Ideal.Quotient.mk I) ≠ ⊥ := by
    intro he
    apply h.not_ge
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact Ideal.mem_bot.mp (he ▸ Ideal.mem_map_of_mem _ ha)
  rw [← algDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE h.le)]
  exact algDim_quotient_lt_of_ne_bot (k := k) hn htop

end Fibre

end AlgebraicGeometry.GroupScheme
