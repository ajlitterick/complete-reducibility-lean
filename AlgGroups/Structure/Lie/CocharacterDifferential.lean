import AlgGroups.Structure.Dynamic.Pushforward
import AlgGroups.Structure.RootDatum.PositiveCorootInvariance

/-! # Transporting the differential of a cocharacter -/
open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    [CommRing B] [HopfAlgebra k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

theorem cocharDer_push (f : B →ₐc[k] A) (c : Cocharacter k (Spec[k] A)) :
    cocharDer k (cocharPush f c) = PointDerivation.map f (cocharDer k c) := by
  ext a
  rw [PointDerivation.map_apply,cocharDer_apply,cocharDer_apply,cocharAlg_cocharPush]

variable [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]

theorem cocharDer_conj (g : Pt A) (c : Cocharacter k (Spec[k] A)) :
    cocharDer k (cocharConj g c) = Ad g (cocharDer k c) := by
  have he : cocharConj g c = cocharPush (conjBialgEquiv g).toBialgHom c := by
    apply cochar_ext_eval
    intro t
    rw [cocharEval_cocharConj]
    exact ((WithConv.ofConv_injective (comp_conjAlgEquiv (cocharEval c t) g)).symm.trans
      (kPointsPullHom_cocharEval_map (conjBialgEquiv g).toBialgHom c t))
  rw [he,cocharDer_push]
  ext a
  rfl

theorem Ad_cocharDer_eq_of_commute (g : Pt A) (c : Cocharacter k (Spec[k] A))
    (h : ∀ t : kˣ, Commute g (cocharEval c t)) : Ad g (cocharDer k c) = cocharDer k c := by
  have he : cocharConj g c = c := cochar_ext_eval fun t => by
    rw [cocharEval_cocharConj,(h t).eq,mul_inv_cancel_right]
  rw [← cocharDer_conj,he]

/-- Transport invariance under all automorphisms stabilising c. -/
theorem fixed_after_conjugation (g : Pt A) (c d : Cocharacter k (Spec[k] A))
    (hf : ∀ e : A ≃ₐc[k] A,
      (∀ t, pull e.toBialgHom (cocharEval (cocharConj g c) t) = cocharEval (cocharConj g c) t) →
      ∀ t, pull e.toBialgHom (cocharEval d t) = cocharEval d t)
    (e : A ≃ₐc[k] A) (he : ∀ t, pull e.toBialgHom (cocharEval c t) = cocharEval c t) :
    ∀ t, pull e.toBialgHom (cocharEval (cocharConj g⁻¹ d) t) = cocharEval (cocharConj g⁻¹ d) t := by
  let f := ((conjBialgEquiv g).trans e).trans (conjBialgEquiv g⁻¹)
  have h (x : Pt A) :
      pull f.toBialgHom x = g * pull e.toBialgHom (g⁻¹ * x * g) * g⁻¹ := by
    have hx : pull (conjBialgEquiv g⁻¹).toBialgHom x = g⁻¹ * x * g := by
      simpa using (WithConv.ofConv_injective (comp_conjAlgEquiv x g⁻¹) :
        pull (conjBialgEquiv g⁻¹).toBialgHom x = g⁻¹ * x * (g⁻¹)⁻¹)
    rw [← hx]
    exact WithConv.ofConv_injective (comp_conjAlgEquiv (pull e.toBialgHom (pull (conjBialgEquiv g⁻¹).toBialgHom x)) g)
  have h' := hf f (fun t => by rw [h,cocharEval_cocharConj,← mul_assoc g⁻¹,
    inv_mul_cancel_left,inv_mul_cancel_right,he])
  intro t
  rw [cocharEval_cocharConj,inv_inv]
  have ht := h' t
  rw [h,mul_inv_eq_iff_eq_mul,← eq_inv_mul_iff_mul_eq,← mul_assoc] at ht
  exact ht

end AlgebraicGeometry.GroupScheme
