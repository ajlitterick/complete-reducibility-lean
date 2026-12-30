import Papers.OnRelativeCompleteReducibility.Parabolics.Products.ProductParabolics

/-! # Compatible direct factors of the acting subgroup -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]
  {p q : Spec[R] A ⟶ Spec[R] A} [IsMonHom p] [IsMonHom q]
  {K L M : ClosedSubgroupScheme (Spec[R] A)}
  {H : Subgroup (Points (Spec[R] A) (baseSpec R))}

/-- Only the test scheme Gₘ is needed to recognise the acting factors. -/
structure ProjectsTo (p : Spec[R] A ⟶ Spec[R] A) [IsMonHom p]
    (K L : ClosedSubgroupScheme (Spec[R] A)) : Prop where
  sub : L.pointsSubgroup (Gm R) ≤ K.pointsSubgroup (Gm R)
  fixed : ∀ x ∈ L.pointsSubgroup (Gm R), homPoints p _ x = x
  proj : ∀ x ∈ K.pointsSubgroup (Gm R), homPoints p _ x ∈ L.pointsSubgroup (Gm R)

namespace ProductProjections

variable (h : ProductProjections p q)
include h

lemma projects_of_product
    (hl : ∀ x ∈ L.pointsSubgroup (Gm R), homPoints p _ x = x)
    (hm : ∀ x ∈ M.pointsSubgroup (Gm R), homPoints q _ x = x)
    (hk : ∀ x, x ∈ K.pointsSubgroup (Gm R) ↔
      ∃ y ∈ L.pointsSubgroup (Gm R), ∃ z ∈ M.pointsSubgroup (Gm R), y * z = x) :
    ProjectsTo p K L ∧ ProjectsTo q K M := by
  constructor
  · refine ⟨fun x hx => (hk _).mpr ⟨x, hx, 1, (M.pointsSubgroup _).one_mem, mul_one _⟩,
      hl, fun x hx => ?_⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := (hk _).mp hx
    rwa [map_mul, hl y hy, ← hm z hz, h.symm.kill, mul_one]
  · refine ⟨fun x hx => (hk _).mpr ⟨1, (L.pointsSubgroup _).one_mem, x, hx, one_mul _⟩,
      hm, fun x hx => ?_⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := (hk _).mp hx
    rwa [map_mul, hm z hz, ← hl y hy, h.kill, one_mul]

lemma assemble (hl : ProjectsTo p K L) (hm : ProjectsTo q K M)
    (a : Cocharacter R L.carrier) (b : Cocharacter R M.carrier) :
    ∃ c : Cocharacter R K.carrier,
      Cocharacter.map R p (K.cocharacter R c) = L.cocharacter R a ∧
      Cocharacter.map R q (K.cocharacter R c) = M.cocharacter R b := by
  let f := (L.cocharacter R a).hom
  let g := (M.cocharacter R b).hom
  have hf : f ∈ L.pointsSubgroup (Gm R) := ⟨a.hom, rfl⟩
  have hg : g ∈ M.pointsSubgroup (Gm R) := ⟨b.hom, rfl⟩
  have ep : f ≫ p = f := hl.fixed _ hf
  have eq : g ≫ q = g := hm.fixed _ hg
  have hfg : IsMonHom (f * g) := isMonHom_mul_of_commute f g fun T x y => by
    simpa only [homPoints_apply, Category.assoc, ep, eq] using h.commute (x ≫ f) (y ≫ g)
  obtain ⟨c, hc⟩ := (K.exists_cocharacter_iff_hom_mem (R := R) ⟨f * g⟩).mpr
    ((K.pointsSubgroup _).mul_mem (hl.sub hf) (hm.sub hg))
  refine ⟨c, ?_, ?_⟩ <;> rw [hc] <;> apply Cocharacter.ext
  · change homPoints p _ (f * g) = f
    rw [map_mul, hl.fixed _ hf, ← hm.fixed _ hg, h.symm.kill, mul_one]
  · change homPoints q _ (f * g) = g
    rw [map_mul, hm.fixed _ hg, ← hl.fixed _ hf, h.kill, one_mul]

end ProductProjections

namespace ProjectsTo

variable (hl : ProjectsTo p K L)
include hl

lemma cocharacter (c : Cocharacter R K.carrier) :
    ∃ a : Cocharacter R L.carrier, L.cocharacter R a = Cocharacter.map R p (K.cocharacter R c) :=
  (L.exists_cocharacter_iff_hom_mem _).mpr (hl.proj _ ⟨c.hom, rfl⟩)

lemma ambient (a : Cocharacter R L.carrier) :
    ∃ c : Cocharacter R K.carrier, K.cocharacter R c = L.cocharacter R a :=
  (K.exists_cocharacter_iff_hom_mem _).mpr (hl.sub ⟨a.hom, rfl⟩)

lemma map_fixed (a : Cocharacter R L.carrier) :
    Cocharacter.map R p (L.cocharacter R a) = L.cocharacter R a :=
  Cocharacter.ext R (hl.fixed _ ⟨a.hom, rfl⟩)

end ProjectsTo
end AlgebraicGeometry.GroupScheme
