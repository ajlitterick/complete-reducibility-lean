import AlgGroups.Structure.G2.Integral.PairIsomorphism
import AlgGroups.Structure.G2.Integral.LocalGeneration

/-! # Fibres of the first column of a simultaneous isometry -/

open Matrix

namespace SplitG2

variable {R : Type*} [CommRing R]

/-- A null vector admitting a partner with unit pairing. -/
abbrev PrimitiveNull (R : Type*) [CommRing R] :=
  {x : V R // q x = 0 ∧ ∃ y, B x y = 1}

abbrev Isometries (R : Type*) [CommRing R] := {g : Transform R // Preserves g}

def firstNullColumn (g : Isometries R) : PrimitiveNull R :=
  ⟨g.val (unitAxis R 0),by rw [g.property.quad]; simp [q,unitAxis],
    g.val (unitAxis R 6),by rw [g.property.pair]; simp [B,unitAxis]⟩

abbrev FirstFibre (x : V R) :=
  {g : Transform R // Preserves g ∧ g (unitAxis R 0) = x}

def transportFibre {x y : V R} (u : Transform R) (hu : Preserves u) (h : u x = y) :
    FirstFibre x ≃ FirstFibre y where
  toFun g := ⟨u * g.val,hu.mul g.property.1,by rw [mul_apply_eq_comp,g.property.2,h]⟩
  invFun g := ⟨u⁻¹ * g.val,hu.inv.mul g.property.1,by
    rw [mul_apply_eq_comp,g.property.2,inverse_sends h]⟩
  left_inv g := Subtype.ext (inv_mul_cancel_left _ _)
  right_inv g := Subtype.ext (mul_inv_cancel_left _ _)

lemma chartWord_unitAxis (p : Fin 5 → R) : chartWord p (unitAxis R 0) = unitAxis R 0 := by
  unfold unitAxis
  exact chartWord_first p

def assembleFibre (p : (Fin 5 → R) × pairStabilizer R) : FirstFibre (unitAxis R 0) :=
  have h : FixesEnds p.2.val := p.2.property
  ⟨chartWord p.1 * p.2.val,(chartWord_preserves p.1).mul h.toPreserves,by
    rw [mul_apply_eq_comp,h.first,chartWord_unitAxis]⟩

lemma assembleFibre_last (p : (Fin 5 → R) × pairStabilizer R) :
    (assembleFibre p).val (unitAxis R 6) = chart p.1 := by
  have h : FixesEnds p.2.val := p.2.property
  change (chartWord p.1 * p.2.val) (unitAxis R 6) = _
  rw [mul_apply_eq_comp,h.last]
  rfl

theorem assembleFibre_bijective : Function.Bijective (assembleFibre (R := R)) := by
  constructor
  · rintro ⟨p,a⟩ ⟨s,b⟩ he
    have h := congrArg (fun g => parameters (g.val (unitAxis R 6))) he
    rw [assembleFibre_last,assembleFibre_last,parameters_chart,parameters_chart] at h
    change p = s at h
    subst s
    have h' : chartWord p * a.val = chartWord p * b.val := congrArg Subtype.val he
    exact congrArg (Prod.mk p) (Subtype.ext (mul_left_cancel h'))
  · rintro ⟨g,hg,h0⟩
    let p := parameters (g (unitAxis R 6))
    have h6 : g (unitAxis R 6) 6 = 1 := by
      rw [← unitAxis_last (g _),← h0,hg.pair]
      simp [B,unitAxis]
    have hq : q (g (unitAxis R 6)) = 0 := by rw [hg.quad]; simp [q,unitAxis]
    have h : FixesEnds ((chartWord p)⁻¹ * g) := by
      refine ⟨(chartWord_preserves p).inv.mul hg,?_,?_⟩
      · rw [mul_apply_eq_comp,h0,inverse_sends (chartWord_unitAxis p)]
      · rw [mul_apply_eq_comp,inverse_sends (chartWord_parameters hq h6)]
    exact ⟨⟨p,_,h⟩,Subtype.ext (mul_inv_cancel_left (chartWord p) g)⟩

noncomputable def fixedVectorParameters (R : Type*) [CommRing R] :
    FirstFibre (unitAxis R 0) ≃ (Fin 5 → R) × SpecialLinearGroup (Fin 2) R :=
  (Equiv.ofBijective _ assembleFibre_bijective).symm.trans
    (Equiv.prodCongr (Equiv.refl _) (pairBlockIso R).toEquiv.symm)

lemma primitive_transitive [IsLocalRing R] (x : PrimitiveNull R) :
    ∃ u : Transform R, Preserves u ∧ u x.val = unitAxis R 0 := by
  obtain ⟨y,hy⟩ := x.property.2
  obtain ⟨v,-,hv,h0⟩ := roots_elementary.unit_pivot x.property.1 hy
  obtain ⟨u,-,hu,he⟩ := roots_elementary.unit_first ((hv.quad _).trans x.property.1) h0
  exact ⟨u*v,hu.mul hv,he⟩

def columnFibre (x : PrimitiveNull R) :
    {g : Isometries R // firstNullColumn g = x} ≃ FirstFibre x.val where
  toFun g := ⟨g.val.val,g.val.property,congrArg Subtype.val g.property⟩
  invFun g := ⟨⟨g.val,g.property.1⟩,Subtype.ext g.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def localParameters (R : Type*) [CommRing R] [IsLocalRing R] :
    Isometries R ≃ PrimitiveNull R × (Fin 5 → R) × SpecialLinearGroup (Fin 2) R :=
  (Equiv.sigmaFiberEquiv firstNullColumn).symm.trans (Equiv.sigmaEquivProdOfEquiv fun x =>
    let h := primitive_transitive x
    (columnFibre x).trans ((transportFibre h.choose h.choose_spec.1 h.choose_spec.2).trans
      (fixedVectorParameters R)))

end SplitG2
