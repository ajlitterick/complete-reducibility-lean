import AlgGroups.Structure.AffineActions.CoordinateMaps
import AlgGroups.Structure.GIT.KostantRosenlicht
import AlgGroups.Structure.GIT.ZariskiPoints

/-! # Closed unipotent orbits on affine varieties

Apply Kostant–Rosenlicht on the dual of a finite-dimensional subcomodule
containing a generating set of the coordinate algebra.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme WithConv
open scoped MonoidalCategory MonObj TensorProduct
universe u
namespace AffineDynamics

variable {k A D : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    [CommRing D] [Algebra k D] (α : Action (Spec[k] A) (Spec[k] D))
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)

private theorem eval_coordinates (x : D →ₐ[k] k) (g : Pt A) (d : D) :
    x ((coordinates α).toAutHom g d) = actAlg α g⁻¹ x d := by
  rw [← coactAlg_eval]
  change x (TensorProduct.rid k D (g.ofConv.toLinearMap.lTensor D (coactAlg α d))) =
    joinAlg x g (coactAlg α d)
  generalize coactAlg α d = z
  induction z using TensorProduct.inductionOn with
  | add v w hv hw => rw [map_add,map_add,map_add,hv,hw,map_add]
  | tmul d a => simp [TensorProduct.rid_tmul,joinAlg_tmul,mul_comm]

variable {n : ℕ} {M : Submodule k D} (b : Module.Basis (Fin n) k M)

private noncomputable def ev (x : D →ₐ[k] k) (i : Fin n) : k := x (b i).val

private theorem ev_dot (x : D →ₐ[k] k) (v : Fin n → k) :
    dotProduct (ev b x) v = x (b.equivFun.symm v).val := by
  rw [Module.Basis.equivFun_symm_apply]
  simp [dotProduct,ev,mul_comm]

private theorem ev_injective (s : Finset D) (hs : Algebra.adjoin k (s : Set D) = ⊤)
    (hm : ∀ a ∈ s, a ∈ M) : Function.Injective (ev b) := by
  intro x y he
  apply AlgHom.ext_of_adjoin_eq_top hs
  intro d hd
  have h := congrArg (fun w => dotProduct w (b.equivFun ⟨d,hm d hd⟩)) he
  rwa [ev_dot,ev_dot,LinearEquiv.symm_apply_apply] at h

private theorem equivariant (W : (coordinates α).Subcomodule)
    (b : Module.Basis (Fin n) k W.toSubmodule) (x : D →ₐ[k] k) (g : Pt A) :
    (dualComodule (subcomoduleCoords W b)).toAutHom g (ev b x) = ev b (actAlg α g x) := by
  have h (v : Fin n → k) :
      dotProduct ((dualComodule (subcomoduleCoords W b)).toAutHom g (ev b x)) v =
        dotProduct (ev b (actAlg α g x)) v := by
    rw [dualComodule_toAutHom_dotProduct,ev_dot,ev_dot,subcomoduleCoords_toAutHom,
      eval_coordinates,inv_inv]
  funext i
  simpa using h (Pi.single i 1)

theorem isZariskiClosedPts_orbit_of_unipotent [IsAlgClosed k] [Algebra.FiniteType k A]
    [IsDomain A] [Algebra.FiniteType k D] (hu : IsUnipotent k (Spec[k] A)) (x : D →ₐ[k] k) :
    IsZariskiClosedPts (Set.range fun g : Pt A => actAlg α g x) := by
  classical
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := k) (A := D)
  obtain ⟨W,_,hw⟩ := (coordinates α).exists_fg_subcomodule_containing s
  let b := Module.finBasis k W.toSubmodule
  let ρ := dualComodule (subcomoduleCoords W b)
  have hi := ev_injective b s hs hw
  rw [isZariskiClosedPts_iff_ptsClosure_eq]
  refine Set.Subset.antisymm ?_ (subset_ptsClosure _)
  intro z hz
  suffices h : ∃ g, ρ.toAutHom g (ev b x) = ev b z by
    obtain ⟨g,hg⟩ := h
    exact ⟨g,hi ((equivariant α W b x g).symm.trans hg)⟩
  apply kostant_rosenlicht hu
  intro p hp
  let d := MvPolynomial.aeval (fun i => (b i).val) p
  have he (y : D →ₐ[k] k) : y d = MvPolynomial.eval (ev b y) p := by
    have hh : y.comp (MvPolynomial.aeval fun i => (b i).val) =
        MvPolynomial.aeval (ev b y) := by
      ext
      simp [ev]
    exact AlgHom.congr_fun hh p
  rw [← he]
  apply hz d
  rintro _ ⟨g,rfl⟩
  rw [he,← equivariant]
  exact hp g

end AffineDynamics
