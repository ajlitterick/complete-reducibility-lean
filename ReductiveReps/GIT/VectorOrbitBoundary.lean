import AlgGroups.Foundations.Algebra.GenericOpenPoint
import AlgGroups.Structure.GIT.VectorPolynomials
import ReductiveReps.GIT.OrbitLimit

/-!
# Regular functions on a vector orbit and its boundary

A single lifting lemma gives both openness of the orbit map and openness
of an orbit in its closure. For optimality, the space used to represent
the boundary must also be stable under changes of basis preserving it.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.VectorOrbit

variable {k V A : Type u} [Field k] [AddCommGroup V] [Module k V]
  [CommRing A] [HopfAlgebra k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
variable {ρ : Representation k (WithConv (A →ₐ[k] k)) V} {v : V}

/-- The orbit of a vector for a linear action. -/
def orbit (ρ : Representation k (Pt A) V) (v : V) : Set V :=
  Set.range fun g => ρ g v

/-- Boundary inside the affine space. -/
def boundary (ρ : Representation k (Pt A) V) (v : V) : Set V :=
  {x | InClosure k (orbit ρ v) x ∧ x ∉ orbit ρ v}

lemma move_boundary (v : V) (g : Pt A) :
    Set.MapsTo (ρ g) (boundary ρ v) (boundary ρ v) := by
  rintro x ⟨hx,hn⟩
  refine ⟨hx.linear (ρ g) ?_,?_⟩
  · rintro _ ⟨y,rfl⟩
    exact ⟨g*y,by dsimp only; rw [map_mul,mul_apply_eq_comp]⟩
  · rintro ⟨y,hy⟩
    apply hn
    refine ⟨g⁻¹*y,?_⟩
    change ρ y v = ρ g x at hy
    dsimp only
    rw [map_mul,mul_apply_eq_comp,hy,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,
      one_apply_eq_self]

private noncomputable def perm (ρ : Representation k (Pt A) V) : Pt A →* Equiv.Perm V where
  toFun g := ⟨ρ g,ρ g⁻¹,
    fun x => by rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self],
    fun x => by rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self]⟩
  map_one' := Equiv.ext fun x => by change ρ 1 x = x; rw [map_one,one_apply_eq_self]
  map_mul' g h := Equiv.ext fun x => by
    change ρ (g*h) x = ρ g (ρ h x)
    rw [map_mul,mul_apply_eq_comp]

variable [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A]

/-- Every basic neighbourhood of the identity maps onto a neighbourhood
of the starting point inside the orbit closure. -/
theorem open_at_one (hρ : IsRational ρ) (v : V) (b : A)
    (hb : (1 : Pt A).ofConv b ≠ 0) :
    ∃ f ∈ polynomials k V, f v ≠ 0 ∧ ∀ y, InClosure k (orbit ρ v) y → f y ≠ 0 →
      ∃ z : Pt A, z.ofConv b ≠ 0 ∧ ρ z v = y := by
  let F := polynomials k V
  obtain ⟨θ,hθ⟩ := exists_orbit_algHom (A := A) F (fun g => ρ g v)
    (fun _ hf => regular_orbit hρ v hf)
  let R := θ.range
  obtain ⟨q,hq⟩ := GenericFibre.exists_open_point (k := k) (R := R) (B := A)
    Subtype.val_injective
  let x := toConv q
  have ht (z : Pt A) : z.ofConv (leftTransAlgHom x⁻¹ b) = (x⁻¹*z).ofConv b :=
    AlgHom.congr_fun (comp_leftTransAlgHom z x⁻¹) b
  have h0 := ht x
  rw [inv_mul_cancel] at h0
  obtain ⟨⟨a,⟨f,rfl⟩⟩,ha,hs⟩ := hq _ (h0.symm ▸ hb)
  refine ⟨_,polynomial_comp f.2 (ρ x),?_,?_⟩
  · rw [← hθ]
    exact ha
  intro y hy hn
  let ψ := (Pi.evalAlgHom k (fun _ => k) (ρ x y)).comp F.val
  have he : RingHom.ker θ.rangeRestrict.toRingHom ≤ RingHom.ker ψ.toRingHom := by
    intro p hp
    have hp' : θ p = 0 := congrArg Subtype.val
      (show θ.rangeRestrict p = 0 from hp)
    apply hy _ (polynomial_comp p.2 (ρ x))
    rintro _ ⟨g,rfl⟩
    change p.val (ρ x (ρ g v)) = 0
    rw [← mul_apply_eq_comp,← map_mul,← hθ,hp',map_zero]
  let τ := AlgHom.liftOfSurjective θ.rangeRestrict θ.rangeRestrict_surjective ψ he
  have hτ (p : F) : τ (θ.rangeRestrict p) = p.val (ρ x y) :=
    AlgHom.liftOfSurjective_apply _ _ _ _ _
  obtain ⟨q',he',hb'⟩ := hs τ ((hτ f).trans_ne hn)
  let z := toConv q'
  have hid : ρ z v = ρ x y := by
    apply separates (k := k)
    intro p hp
    exact (hθ ⟨p,hp⟩ z).symm.trans
      ((he' (θ.rangeRestrict ⟨p,hp⟩)).trans (hτ ⟨p,hp⟩))
  refine ⟨x⁻¹*z,by rw [← ht]; exact hb',?_⟩
  rw [map_mul,mul_apply_eq_comp,hid,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,
    one_apply_eq_self]

variable [FiniteDimensional k V]

/-- A rational representation detecting the boundary, with linear
substitutions on the argument acting by linear substitutions on the
coordinates whenever they preserve that boundary. -/
theorem boundary_rep (hρ : IsRational ρ) (v : V) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module k W) (_ : FiniteDimensional k W)
      (σ : Representation k (Pt A) W) (ev : V → W),
      IsRational σ ∧ (∀ g x, σ g (ev x) = ev (ρ g x)) ∧
      (∀ l : Module.Dual k W, (fun x => l (ev x)) ∈ polynomials k V) ∧ ev v ≠ 0 ∧
      (∀ x ∈ boundary ρ v, ev x = 0) ∧
      ∀ T : Module.End k V, Set.MapsTo T (boundary ρ v) (boundary ρ v) →
        ∀ l : Module.Dual k W, ∃ m : Module.Dual k W, ∀ x, l (ev (T x)) = m (ev x) := by
  obtain ⟨f,hf,hv,hb⟩ := open_at_one hρ v 1 (by rw [map_one]; exact one_ne_zero)
  let S := boundary ρ v
  let P := {p : V → k | ∃ T : Module.End k V, Set.MapsTo T S S ∧ p = fun x => f (T x)}
  let F := Submodule.span k P
  have : FiniteDimensional k (Submodule.span k
      (Set.range fun T : Module.End k V => fun x => f (T x))) := finite_span_linear hf
  have : FiniteDimensional k F := Submodule.finiteDimensional_of_le (Submodule.span_mono
    (show P ⊆ Set.range (fun T : Module.End k V => fun x => f (T x)) from by
      rintro _ ⟨T,_,rfl⟩
      exact ⟨T,rfl⟩))
  have hmem : f ∈ F := Submodule.subset_span ⟨LinearMap.id,fun _ hx => hx,rfl⟩
  have hF : F ≤ (polynomials k V).toSubmodule := Submodule.span_le.mpr (by
    rintro _ ⟨T,_,rfl⟩
    exact polynomial_comp hf T)
  have hs (T : Module.End k V) (ht : Set.MapsTo T S S) (p : V → k) (hp : p ∈ F) :
      (fun x => p (T x)) ∈ F := by
    induction hp using Submodule.span_induction with
    | mem p h =>
      obtain ⟨U,hU,rfl⟩ := h
      exact Submodule.subset_span ⟨U.comp T,hU.comp ht,rfl⟩
    | zero => exact F.zero_mem
    | add _ _ _ _ h₁ h₂ => exact F.add_mem h₁ h₂
    | smul c _ _ h => exact F.smul_mem c h
  obtain ⟨σ,ev,hr,he,hev,hdual⟩ := exists_rationalRep_dual (perm ρ) F
    (fun g => hs (ρ g) (move_boundary v g))
    (fun _ hp x => regular_orbit hρ x (hF hp))
  refine ⟨Module.Dual k F,inferInstance,inferInstance,inferInstance,σ,ev,hr,he,?_,?_,?_,?_⟩
  · intro l
    obtain ⟨p,hp⟩ := hdual l
    simp only [hp,hev]
    exact hF p.2
  · intro hz
    apply hv
    exact (hev v ⟨f,hmem⟩).symm.trans (by rw [hz]; rfl)
  · intro x hx
    ext p
    rw [hev]
    have vanishes (q : V → k) (hq : q ∈ F) : q x = 0 := by
      induction hq using Submodule.span_induction with
      | mem q hq =>
        obtain ⟨T,hT,rfl⟩ := hq
        by_contra hn
        obtain ⟨z,_,hz⟩ := hb (T x) (hT hx).1 hn
        exact (hT hx).2 ⟨z,hz⟩
      | zero => rfl
      | add _ _ _ _ h₁ h₂ => rw [Pi.add_apply,h₁,h₂,add_zero]
      | smul _ _ _ h => rw [Pi.smul_apply,h,smul_zero]
    exact vanishes p.1 p.2
  · intro T hT l
    obtain ⟨p,hp⟩ := hdual l
    let q : F := ⟨_,hs T hT p.1 p.2⟩
    refine ⟨(Module.Dual.eval k F) q,fun x => ?_⟩
    rw [hp,hev]
    exact (hev x q).symm

end AlgebraicGeometry.GroupScheme.VectorOrbit
