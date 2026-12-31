import AlgGroups.Structure.Lie.AdjointTuples
import ReductiveReps.GIT.VectorOrbitBoundary

/-!
# The normaliser action on a basis tuple

If h stabilises the subspace Y, its action on a linear map Y → 𝔤 is
conjugation by Ad(h). The inclusion Y → 𝔤 is fixed by this action.
For h normalising the actor as well, it preserves the orbit of that
inclusion and therefore also the boundary.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme
open VectorOrbit

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {Y : Submodule k (PointDerivation k A)} {I : Type} (e : Module.Basis I k Y)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" J:max => killSubgroup (k := k) J
local notation:max "mkH" J:max => Bialgebra.Quotient.mkBialgHom (R := k) J
local notation:max "inc" J:max => kPointsPullHom (k := k) (mkH J)
local notation "r" => adjoint k A I
local notation "b" => (fun i => (e i : PointDerivation k A))

private noncomputable def onBasis (g : Pt A) (p : Module.End k Y) :
    Module.End k (I → PointDerivation k A) where
  toFun w i := AdRep k A g ((e.constr k w) (p (e i)))
  map_add' w z := by
    funext i
    rw [map_add,LinearMap.add_apply,map_add]
    rfl
  map_smul' a w := by
    funext i
    rw [map_smul,LinearMap.smul_apply,map_smul]
    rfl

private lemma onBasis_apply (g : Pt A) (p : Module.End k Y)
    (w : I → PointDerivation k A) (x : Y) :
    e.constr k (onBasis e g p w) x = AdRep k A g (e.constr k w (p x)) := by
  have he : e.constr k (onBasis e g p w) = (AdRep k A g).comp ((e.constr k w).comp p) := by
    apply e.ext
    intro i
    rw [Module.Basis.constr_basis]
    rfl
  rw [he]
  rfl

private lemma onBasis_conj (g x : Pt A) (p : Module.End k Y)
    (hp : ∀ y : Y, (p y : PointDerivation k A) = AdRep k A g⁻¹ y) :
    onBasis e g p (r x b) = r (g * x * g⁻¹) b := by
  have he : e.constr k (r x b) = (AdRep k A x).comp Y.subtype := by
    apply e.ext
    intro i
    rw [Module.Basis.constr_basis]
    rfl
  funext i
  change AdRep k A g (e.constr k (r x b) (p (e i))) = AdRep k A (g*x*g⁻¹) (e i)
  rw [he,LinearMap.comp_apply,Submodule.subtype_apply,hp,map_mul,map_mul,mul_apply_eq_comp,
    mul_apply_eq_comp]

variable [IsAlgClosed k] [Algebra.FiniteType k A] (J : Ideal A) [J.IsHopfIdeal k]
  [_root_.IsReduced (A ⧸ J)] (H : Subgroup (WithConv (A →ₐ[k] k)))
local notation "ρJ" => (MonoidHom.comp r (inc J) :
  Representation k (Pt (A ⧸ J)) (I → PointDerivation k A))

/-- A linear substitution preserving the orbit boundary implements
conjugation of the acting group along the orbit map. -/
theorem boundary_change_basis
    (hn : H ≤ normaliserPoints k J)
    (hy : ∀ g ∈ H, ∀ y ∈ Y, AdRep k A g y ∈ Y)
    (g : Pt A) (hg : g ∈ H) :
    ∃ T : Module.End k (I → PointDerivation k A),
      Set.MapsTo T (boundary ρJ b) (boundary ρJ b) ∧
      ∀ x : Pt A, T (r x b) = r (g * x * g⁻¹) b := by
  let p (z : Pt A) (hz : z ∈ H) : Module.End k Y := (AdRep k A z⁻¹).restrict (hy _ (inv_mem hz))
  let T (z : Pt A) (hz : z ∈ H) : Module.End k (I → PointDerivation k A) := onBasis e z (p z hz)
  have hc (z : Pt A) (hz : z ∈ H) (x : Pt A) : T z hz (r x b) = r (z * x * z⁻¹) b :=
    onBasis_conj e z x _ fun _ => rfl
  have horb (z : Pt A) (hz : z ∈ H) : Set.MapsTo (T z hz) (orbit ρJ b) (orbit ρJ b) := by
    rintro _ ⟨x,rfl⟩
    have hx := ((mem_normaliserPoints_iff J z).mp (hn hz) _
      (killsIdeal_kPointsPullHom_mk J x)).1
    obtain ⟨y,he⟩ := exists_kPointsPullHom_mk_eq J hx
    refine ⟨y,?_⟩
    change r (inc J y) b = T z hz (r (inc J x) b)
    rw [hc z hz,he]
  have hleft (w : I → PointDerivation k A) : T g⁻¹ (inv_mem hg) (T g hg w) = w := by
    funext i
    have hi : p g hg (p g⁻¹ (inv_mem hg) (e i)) = e i := by
      apply Subtype.ext
      change AdRep k A g⁻¹ (AdRep k A g⁻¹⁻¹ (e i)) = _
      rw [inv_inv,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
    change AdRep k A g⁻¹ (e.constr k (onBasis e g (p g hg) w) (p g⁻¹ (inv_mem hg) (e i))) = _
    rw [onBasis_apply,hi,Module.Basis.constr_basis,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,
      map_one,one_apply_eq_self]
  refine ⟨T g hg,?_,hc g hg⟩
  rintro w ⟨hw,hw'⟩
  refine ⟨hw.linear (T g hg) (fun _ hx => horb g hg hx),fun h => hw' ?_⟩
  have hw'' := horb g⁻¹ (inv_mem hg) h
  rwa [hleft] at hw''

end AlgebraicGeometry.GroupScheme
