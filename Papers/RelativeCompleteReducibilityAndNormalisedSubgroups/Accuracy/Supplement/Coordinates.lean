import Mathlib.LinearAlgebra.TensorProduct.Prod
import AlgGroups.Foundations.Algebra.ComplementaryIdempotents
import AlgGroups.Structure.Products.AffineProductPoints
import AlgGroups.Structure.Subgroups.LawsOnPoints

/-! # The two tori making up the group in the obstruction to Lemma 7.1 -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Obstruction

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {R S : Type u} [CommRing R] [Algebra F R] [CommRing S] [Algebra F S]

abbrev D (F : Type u) [Field F] := GmHopf F ⊗[F] GmHopf F

/-- The parameter records the square of the representative. -/
def Coords (_ : Fˣ) := D F × D F

variable (a : Fˣ)
noncomputable instance : CommRing (Coords a) := inferInstanceAs (CommRing (D F × D F))
noncomputable instance : Algebra F (Coords a) := inferInstanceAs (Algebra F (D F × D F))

instance : Algebra.FiniteType F (D F) := algebraFiniteType_tensorProduct
instance : Algebra.FiniteType F (Coords a) := inferInstanceAs (Algebra.FiniteType F (D F × D F))

theorem domain_gm : IsDomain (k ⊗[F] GmHopf F) := by
  have hi : Function.Injective (GmHopf.baseChangeToBialgHom F k) := by
    refine Function.LeftInverse.injective (g := GmHopf.baseChangeFromBialgHom F k) ?_
    intro x
    exact congrArg (fun f => f.hom x) (gmBaseChangeHopfIso F k).hom_inv_id
  exact Function.Injective.isDomain (GmHopf.baseChangeToBialgHom F k).toAlgHom hi

theorem domain_D [IsAlgClosed k] : IsDomain (k ⊗[F] D F) := by
  have := domain_gm (F := F) (k := k)
  let e := (Algebra.TensorProduct.cancelBaseChange F k k (k ⊗[F] GmHopf F) (GmHopf F)).trans
    (Algebra.TensorProduct.assoc F F k k (GmHopf F) (GmHopf F))
  have : IsDomain ((k ⊗[F] GmHopf F) ⊗[k] (k ⊗[F] GmHopf F)) :=
    isDomain_tensorProduct_of_isAlgClosed
  exact Function.Injective.isDomain e.symm e.symm.injective

noncomputable def chart (i : Bool) : Coords a →ₐ[F] D F :=
  if i then AlgHom.snd F (D F) (D F) else AlgHom.fst F (D F) (D F)

noncomputable def diag : D F →ₐ[F] Coords a :=
  (AlgHom.id F (D F)).prod (AlgHom.id F (D F))

noncomputable def tag : Coords a := ((0,1) : D F × D F)

@[simp]
theorem chart_diag (i : Bool) (x : D F) : chart a i (diag a x) = x := by cases i <;> rfl

@[simp]
theorem chart_tag (i : Bool) : chart a i (tag a) = if i then 1 else 0 := by cases i <;> rfl

theorem tag_idem : tag a * tag a = tag a :=
  Prod.ext (zero_mul _) (one_mul _)

theorem chart_ext {x y : Coords a} (h : ∀ i, chart a i x = chart a i y) : x = y :=
  Prod.ext (h false) (h true)

instance [IsAlgClosed k] : _root_.IsReduced (k ⊗[F] Coords a) := by
  have := domain_D (F := F) (k := k)
  let e := TensorProduct.prodRight F k k (D F) (D F)
  let φ := (extendAlgHom k (chart a false)).prod (extendAlgHom k (chart a true))
  have he (x : k ⊗[F] Coords a) : φ x = e x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,hx,hy]; exact (map_add e x y).symm
    | tmul c x =>
      exact (Prod.ext (extendAlgHom_tmul (chart a false) c x)
        (extendAlgHom_tmul (chart a true) c x)).trans
          (TensorProduct.prodRight_tmul F k k (D F) (D F) c x).symm
  exact isReduced_of_injective φ fun x y h => e.injective ((he x).symm.trans (h.trans (he y)))

noncomputable def torusPoint (u v : Rˣ) : D F →ₐ[F] R :=
  Algebra.TensorProduct.productMap (GmHopf.evalUnit F u) (GmHopf.evalUnit F v)

theorem torus_natural (f : R →ₐ[F] S) (u v : Rˣ) :
    f.comp (torusPoint u v) = torusPoint (Units.map f u) (Units.map f v) := by
  have h (u : Rˣ) : f.comp (GmHopf.evalUnit F u) = GmHopf.evalUnit F (Units.map f u) := by
    apply GmHopf.algHom_ext F
    simp
  apply Algebra.TensorProduct.ext'
  intro x y
  rw [torusPoint,torusPoint,AlgHom.comp_apply,Algebra.TensorProduct.productMap_apply_tmul,
    Algebra.TensorProduct.productMap_apply_tmul,map_mul,← AlgHom.comp_apply,h,
    ← AlgHom.comp_apply,h]

abbrev Data (R : Type u) [CommRing R] := Bool × Rˣ × Rˣ

noncomputable def point (p : Data R) : Coords a →ₐ[F] R :=
  (torusPoint p.2.1 p.2.2).comp (chart a p.1)

theorem point_natural (f : R →ₐ[F] S) (p : Data R) :
    f.comp (point a p) = point a (p.1,Units.map f p.2.1,Units.map f p.2.2) := by
  rw [point,← AlgHom.comp_assoc,torus_natural,point]

theorem point_tag (p : Data R) : point a p (tag a) = if p.1 then 1 else 0 := by
  rw [point,AlgHom.comp_apply,chart_tag]
  split <;> simp

theorem point_surjective (f : Coords a →ₐ[F] k) : ∃ p : Data k, point a p = f := by
  obtain ⟨u,v,he⟩ : ∃ u v : kˣ, torusPoint u v = f.comp (diag a) := by
    let e := (AffineProduct.points (k := F) (A := GmHopf F) (B := GmHopf F) k).trans
      (MulEquiv.prodCongr (Gm.pointsEquiv F k) (Gm.pointsEquiv F k))
    obtain ⟨⟨u,v⟩,h⟩ := e.symm.surjective (toConv (f.comp (diag a)))
    exact ⟨u,v,congrArg WithConv.ofConv h⟩
  rcases ChartLaw.point_of_prod (R := D F) f with h|h
  · exact ⟨(false,u,v),by rw [point,he]; exact h⟩
  · exact ⟨(true,u,v),by rw [point,he]; exact h⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Obstruction
