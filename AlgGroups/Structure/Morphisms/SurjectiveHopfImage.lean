import AlgGroups.Structure.RootDatum.BialgEquivTransport

/-! # Hopf ideals under surjective bialgebra homomorphisms -/

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] {A B : Type u} [CommRing A] [CommRing B]
    [HopfAlgebra k A] [HopfAlgebra k B]

theorem isHopfIdeal_map_surjective (f : A →ₐc[k] B) (hs : Function.Surjective f)
    (J : Ideal A) [J.IsHopfIdeal k] : (J.map f.toAlgHom.toRingHom).IsHopfIdeal k := by
  let I := RingHom.ker f.toAlgHom.toRingHom
  have : I.IsHopfIdeal k := isHopfIdeal_ker_bialgHom f
  let e := quotBialgEquivOfSurjective I f hs (fun _ => Iff.rfl)
  have := isHopfIdeal_map_mk (k := k) I J
  have hh := isHopfIdeal_map_bialgEquiv e (J.map (Ideal.Quotient.mk I))
  have he : (e : (A ⧸ I) →+* B).comp (Ideal.Quotient.mk I) = f.toAlgHom.toRingHom :=
    RingHom.ext fun _ => rfl
  rwa [Ideal.map_map,he] at hh

end AlgebraicGeometry.GroupScheme
