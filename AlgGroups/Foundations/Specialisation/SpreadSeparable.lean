import AlgGroups.Foundations.Specialisation.IntegralSpecialisation

/-! # Spreading out a separable equation -/

open Polynomial

universe u

namespace FrobeniusDescent

variable {F k K L : Type u} [Field F] [Field k] [Algebra F k] [Field K] [Algebra F K]
  [Field L] [Algebra K L]

variable (F) in
theorem spread {p : K[X]} (hm : p.Monic) (hp : p.Separable) :
    ∃ s : Finset K, ∀ D : Subalgebra F K, (s : Set K) ⊆ D →
      ∃ q : Polynomial D, q.Monic ∧ q.Separable ∧ q.map (algebraMap D K) = p := by
  classical
  obtain ⟨u,v,he⟩ := hp
  refine ⟨p.coeffs ∪ u.coeffs ∪ v.coeffs,fun D hd => ?_⟩
  have lift (r : K[X]) (hr : r.coeffs ⊆ p.coeffs ∪ u.coeffs ∪ v.coeffs) :
      ∃ t : Polynomial D, t.map (algebraMap D K) = r := by
    rw [← Polynomial.mem_lifts,Polynomial.lifts_iff_coeffs_subset_range]
    exact fun a ha => ⟨⟨a,hd (hr ha)⟩,rfl⟩
  obtain ⟨q,hq⟩ := lift p (by intro a ha; simp [ha])
  obtain ⟨a,ha⟩ := lift u (by intro a ha; simp [ha])
  obtain ⟨b,hb⟩ := lift v (by intro a ha; simp [ha])
  have hi : Function.Injective (algebraMap D K) := Subtype.val_injective
  refine ⟨q,monic_of_injective hi (by rwa [hq]),⟨a,b,?_⟩,hq⟩
  apply Polynomial.map_injective _ hi
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,← derivative_map,
    hq,ha,hb,Polynomial.map_one]
  exact he

variable (F) in
theorem spread_root {x : L} (hx : IsSeparable K x) :
    ∃ s : Finset K, ∀ D : Subalgebra F K, (s : Set K) ⊆ D →
      ∃ q : Polynomial D, q.Monic ∧ q.Separable ∧ aeval x q = 0 := by
  obtain ⟨s,hs⟩ := spread F (minpoly.monic hx.isIntegral) hx
  refine ⟨s,fun D hd => ?_⟩
  obtain ⟨q,hq,hsep,he⟩ := hs D hd
  exact ⟨q,hq,hsep,by rw [← aeval_map_algebraMap K,he,minpoly.aeval]⟩

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra F A] [Algebra F B]
    [Algebra A B]

theorem specialise_root (f : A →ₐ[F] F) (g : B →ₐ[F] k)
    (he : ∀ a, g (algebraMap A B a) = algebraMap F k (f a))
    {x : B} {q : Polynomial A} (hs : q.Separable) (hq : aeval x q = 0) :
    IsSeparable F (g x) := by
  have ht : (algebraMap F k).comp f.toRingHom = g.toRingHom.comp (algebraMap A B) :=
    RingHom.ext fun a => (he a).symm
  have h : aeval (g x) (q.map f.toRingHom) = 0 := by
    exact (map_aeval_eq_aeval_map ht q x).symm.trans (by rw [hq,map_zero])
  exact (hs.map (f := f.toRingHom)).of_dvd (minpoly.dvd F _ h)

end FrobeniusDescent
