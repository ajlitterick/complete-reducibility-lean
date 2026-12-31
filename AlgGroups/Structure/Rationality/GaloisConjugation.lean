import AlgGroups.Structure.Dynamic.CommutingFiltrations
import AlgGroups.Structure.Rationality.DerivedStability
import AlgGroups.Structure.Rationality.FiltrationOrbit

/-! # The Galois action on cocharacters, parabolics and Levi witnesses -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

open WeightFiltration

variable {F k A : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing A] [HopfAlgebra F A]
local notation:max "Gr" => (k ⊗[F] A)
local notation:max "Pt" => WithConv ((k ⊗[F] A) →ₐ[k] k)

variable (γ δ : k ≃ₐ[F] k) (c : Cocharacter k (Spec[k] (k ⊗[F] A)))

noncomputable def twistCochar : Cocharacter k (Spec[k] Gr) :=
  (exists_conjugate γ c).choose

theorem twistCochar_proj :
    ∀ n x, wtProj (A := Gr) (twistCochar γ c) n (semi γ x) = semi γ (wtProj c n x) :=
  (exists_conjugate γ c).choose_spec

theorem twistCochar_coeff (a : A) (n : ℤ) :
    (cocharAlg (A := Gr) k (twistCochar γ c) (1 ⊗ₜ[F] a)).coeff n =
      γ ((cocharAlg (A := Gr) k c (1 ⊗ₜ[F] a)).coeff n) :=
  coeff_conjugate (twistCochar_proj γ c) a n

theorem twist_eval (t : kˣ) :
    twist γ (cocharEval (k := k) (A := Gr) c t) =
      cocharEval (k := k) (A := Gr) (twistCochar γ c) (Units.map γ.toAlgHom.toMonoidHom t) := by
  apply (extPts F k A k).injective
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro a
  have he : cocharAlg (A := Gr) k (twistCochar γ c) (1 ⊗ₜ[F] a) =
      laurentMap F γ.toAlgHom (cocharAlg (A := Gr) k c (1 ⊗ₜ[F] a)) := by
    ext n
    rw [twistCochar_coeff, laurentMap_coeff]
    rfl
  rw [extPts_apply, extPts_apply, twist_apply, cocharEval_apply, cocharEval_apply,
    twist_laurent, he]

theorem twist_mul (x : Pt) : twist γ (twist δ x) = twist (γ * δ) x := by
  apply (extPts F k A k).injective
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro a
  rw [extPts_apply, extPts_apply, twist_apply, twist_apply, twist_apply]
  rfl

theorem twist_one (x : Pt) : twist (1 : k ≃ₐ[F] k) x = x := by
  apply (extPts F k A k).injective
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro a
  rw [extPts_apply, extPts_apply, twist_apply]
  rfl

theorem twist_mem {H : Subgroup (Points (Spec[k] Gr) (baseSpec k))}
    (hf : IsDefinedOver F H) {x : Pt} (hx : x ∈ algPoints (A := Gr) H) :
    twist γ x ∈ algPoints (A := Gr) H := by
  obtain ⟨hc, I, hi⟩ := hf
  apply hc
  rw [hi]
  intro y hy
  apply eq_zero_of_mem_map (twist γ x).ofConv.toLinearMap _ hy
  intro a ha
  change (twist γ x).ofConv (1 ⊗ₜ[F] a) = 0
  have hm : 1 ⊗ₜ[F] a ∈ vanishingIdeal k Gr (algPoints (A := Gr) H) := by
    rw [hi]
    exact Ideal.mem_map_of_mem _ ha
  rw [twist_apply, hm x hx, map_zero]

theorem twist_units_surj : Function.Surjective (Units.map γ.toAlgHom.toMonoidHom) := by
  intro u
  refine ⟨Units.map γ.symm.toAlgHom.toMonoidHom u, Units.ext ?_⟩
  exact γ.apply_symm_apply _

variable [IsAlgClosed k]

theorem twistCochar_mul : twistCochar (A := A) γ (twistCochar δ c) = twistCochar (γ * δ) c := by
  apply cochar_ext_eval
  intro t
  obtain ⟨u,rfl⟩ := twist_units_surj (γ * δ) t
  rw [← twist_eval, ← twist_mul, twist_eval, twist_eval]
  rfl

theorem twistCochar_one : twistCochar (1 : k ≃ₐ[F] k) c = c := by
  apply cochar_ext_eval
  intro t
  exact (twist_eval (1 : k ≃ₐ[F] k) c t).symm.trans (twist_one _)

theorem twistCochar_conj (x : Pt) :
    twistCochar (A := A) γ (cocharConj x c) = cocharConj (twist γ x) (twistCochar γ c) := by
  apply cochar_ext_eval
  intro t
  obtain ⟨u,rfl⟩ := twist_units_surj γ t
  rw [← twist_eval, cocharEval_cocharConj, cocharEval_cocharConj, ← twist_eval, map_mul,
    map_mul, map_inv]

variable [_root_.IsReduced (k ⊗[F] A)] [Algebra.FiniteType F A]

theorem twist_mem_par {x : Pt} (hx : x ∈ parSubgroup k k c) :
    twist γ x ∈ parSubgroup (A := Gr) k k (twistCochar γ c) := by
  apply (mem_parSubgroup_iff_wtFil _).mpr
  intro i y hy
  obtain ⟨z,rfl⟩ : ∃ z, semi γ z = y := ⟨_, semi_inv γ y⟩
  have he := rightConv_semi γ (f := x.ofConv.toLinearMap) (g := (twist γ x).ofConv.toLinearMap)
    (twist_apply γ x) z
  rw [rightConv_point, rightConv_point] at he
  change rightTransAlgHom (twist γ x) (semi γ z) = semi γ (rightTransAlgHom x z) at he
  rw [he, mem_wtFil_conjugate_iff (twistCochar_proj γ c)]
  exact (mem_parSubgroup_iff_wtFil _).mp hx i z
    ((mem_wtFil_conjugate_iff (twistCochar_proj γ c)).mp hy)

end AlgebraicGeometry.GroupScheme
