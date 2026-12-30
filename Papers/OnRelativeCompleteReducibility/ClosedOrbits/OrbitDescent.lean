import Papers.OnRelativeCompleteReducibility.ClosedOrbits.OrbitComponents
import Papers.OnRelativeCompleteReducibility.ClosedOrbits.OrbitLimit

/-! # Relative Hilbert–Mumford for an arbitrary reductive source

The entire component argument is made in the source. Neither a
monomorphism nor an assumed normality in the target is needed. -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

open DisconnectedKempf

namespace RelativeOrbit

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] {I : Type}
  {v w x : I → WithConv (A →ₐ[k] k)}

variable (φ : A →ₐc[k] B)

lemma range_quotient (J : Ideal B) [J.IsHopfIdeal k] :
    (kPointsPullHom (k := k) ((Bialgebra.Quotient.mkBialgHom (R := k) J).comp φ)).range =
      (killSubgroup (k := k) J).map (kPointsPullHom (k := k) φ) := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,(mem_killSubgroup_iff _ _).mpr (killsIdeal_kPointsPullHom_mk J x),rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,rfl⟩ := exists_kPointsPullHom_mk_eq J ((mem_killSubgroup_iff _ _).mp hy)
    exact ⟨x,rfl⟩

variable [IsAlgClosed k]

lemma push_comp {C : Type u} [CommRing C] [HopfAlgebra k C]
    (ψ : B →ₐc[k] C) (c : Cocharacter k (Spec[k] C)) :
    cocharPush (ψ.comp φ) c = cocharPush φ (cocharPush ψ c) := by
  apply cochar_ext_eval
  intro t
  rw [← kPointsPullHom_cocharEval,← kPointsPullHom_cocharEval,← kPointsPullHom_cocharEval]
  rfl

variable [Algebra.FiniteType k A] [Algebra.FiniteType k B]

section Extension

variable {C : Type*} [Group C] (p : C →* WithConv (A →ₐ[k] k)) (S : Subgroup C) [S.Normal]

/-- Passing to a finite extension of the acting group neither loses
boundary points nor turns a destabilising limit back into a conjugate. -/
lemma finite_extension [Finite I] [IsDomain B] (hred : IsReductive k (Spec[k] B))
    (hi : S.index ≠ 0) (hr : (kPointsPullHom (k := k) φ).range = S.map p)
    (hx : InClosure p.range v x) (hne : ∀ g ∈ p.range, x ≠ conjTuples I g v) :
    ∃ (c : Cocharacter k (Spec[k] B))
      (hP : ∀ i, v i ∈ parSubgroup k k (cocharPush φ c)),
      ∀ g ∈ p.range,
        (fun i => limitMapPoints (cocharPush φ c) ⟨v i,hP i⟩) ≠ conjTuples I g v := by
  obtain ⟨g,hg⟩ := finite_union p S hi hx
  rw [← hr] at hg
  have he : ∀ a ∈ (kPointsPullHom (k := k) φ).range,
      conjTuples I (p g)⁻¹ x ≠ conjTuples I a v := by
    rw [hr]
    rintro _ ⟨a,_,rfl⟩
    exact move_boundary (S := p.range) (p.range.inv_mem ⟨g,rfl⟩) hne _ ⟨a,rfl⟩
  obtain ⟨c,hP,hn⟩ := connected φ hred hg he
  have hcl := limit_in_closure φ c hP
  rw [hr] at hcl hn
  refine ⟨c,hP,?_⟩
  rintro _ ⟨a,rfl⟩ ha
  obtain ⟨b,hb,eq⟩ := no_other_component p S φ hi hr hcl a ha
  exact hn b hb eq

end Extension

/-- For a reductive source, a nonclosed orbit admits a cocharacter
limit outside the orbit. The cocharacter is taken in the given
source and acts on the original tuple. -/
theorem finite_hilbert_mumford [Finite I] (hred : IsReductive k (Spec[k] B))
    (hx : InClosure (kPointsPullHom (k := k) φ).range v x)
    (hne : ∀ g ∈ (kPointsPullHom (k := k) φ).range, x ≠ conjTuples I g v) :
    ∃ (c : Cocharacter k (Spec[k] B))
      (hP : ∀ i, v i ∈ parSubgroup k k (cocharPush φ c)),
      ∀ g ∈ (kPointsPullHom (k := k) φ).range,
        (fun i => limitMapPoints (cocharPush φ c) ⟨v i,hP i⟩) ≠ conjTuples I g v := by
  classical
  have _ := isReduced_of_isReductive hred
  let J := identityComponentIdeal k B
  let π := Bialgebra.Quotient.mkBialgHom (R := k) J
  have : IsDomain (B ⧸ J) := (Ideal.Quotient.isDomain_iff_prime _).mpr
    (identityComponentIdeal_mem_minimalPrimes k B).1.1
  let S := killSubgroup (k := k) J
  have hi : S.index ≠ 0 := index_killSubgroup_identityComponentIdeal_ne_zero
  let p := kPointsPullHom (k := k) φ
  have hr : (kPointsPullHom (k := k) (π.comp φ)).range = S.map p := range_quotient φ J
  obtain ⟨c,hc⟩ := finite_extension (π.comp φ) p S
    (isReductive_quotient_identityComponentIdeal hred) hi hr hx hne
  rw [push_comp] at hc
  exact ⟨cocharPush π c,hc⟩

end RelativeOrbit

end AlgebraicGeometry.GroupScheme
