import AlgGroups.Structure.Dynamic.DynamicScheme

/-! # Polynomial extensions of invertible matrices

When the entries of an orbit and of its inverse are polynomial, the
two matrices are already mutually inverse over the polynomial ring.
This criterion is used on the image of a nondegenerate representation. -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] {m : ℕ}
local notation:max "ι" => Fin m
local notation:max "A" => GLHopf k ι
local notation:max "E" R:max => GLHopf.pointsEquiv k R ι
local notation:max "j" => RingHom.mapMatrix (m := ι) (AlgHom.toRingHom (polyT k k))

private theorem poly_mul_one {M N : Matrix ι ι (Polynomial k)}
    (h : j M * j N = 1) : M * N = 1 := by
  have hi : Function.Injective j := Matrix.map_injective (polyT_injective k k)
  exact hi (by rw [map_mul,map_one,h])

private theorem exists_poly_matrix (g : WithConv (A →ₐ[k] GmHopf k))
    (h : ∀ a b, ∃ p, polyT k k p = g.ofConv (glX k ι a b)) :
    ∃ M : Matrix ι ι (Polynomial k), j M = (E (GmHopf k) g).val := by
  choose f hf using h
  exact ⟨Matrix.of f,Matrix.ext fun a b => hf a b⟩

theorem mem_parSubgroup_of_poly_entries
    (c : Cocharacter k (Spec[k] A)) (x : WithConv (A →ₐ[k] k))
    (h : ∀ a b, ∃ p, polyT k k p = (orbitHom k k c x).ofConv (glX k ι a b))
    (h' : ∀ a b, ∃ p, polyT k k p = (orbitHom k k c x⁻¹).ofConv (glX k ι a b)) :
    x ∈ parSubgroup k k c := by
  obtain ⟨M,hM⟩ := exists_poly_matrix _ h
  obtain ⟨N,hN⟩ := exists_poly_matrix _ h'
  rw [map_inv,map_inv] at hN
  have hMN : M * N = 1 := poly_mul_one (by rw [hM,hN];exact Units.val_inv _)
  have hNM : N * M = 1 := poly_mul_one (by rw [hN,hM];exact Units.inv_val _)
  let U : Matrix.GeneralLinearGroup ι (Polynomial k) := ⟨M,N,hMN,hNM⟩
  let g := (E (Polynomial k)).symm U
  refine ⟨g,(E (GmHopf k)).injective (Units.ext ?_)⟩
  refine Eq.trans ?_ (show j (E (Polynomial k) g).val = _ from ?_)
  · exact Matrix.ext fun a b => convPost_ofConv_apply k (polyT k k) g (glX k ι a b)
  · rw [show E (Polynomial k) g = U from MulEquiv.apply_symm_apply _ _]
    exact hM

end AlgebraicGeometry.GroupScheme
