import AlgGroups.Structure.Kempf.GaloisOptimum
import AlgGroups.Structure.Kempf.TorusLattice

/-! # Restricting the state functions and the Weyl form to a sublattice -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u

namespace AlgebraicGeometry.GroupScheme

open RationalKempf

variable {k B : Type u} [Field k] [CommRing B] [HopfAlgebra k B] [IsAlgClosed k]
  {T : Ideal B} [T.IsHopfIdeal k] (hT : IsTorus k (Spec[k] (B ⧸ T)))
  (L : Submodule ℤ (CocharLattice k T))
  {X J : Type*} {e : J → L → X} {p : X → Cocharacter k (Spec[k] B)}
  {g : J → WithConv (B →ₐ[k] k)}
  (he : ∀ i y, p (e i y) = cocharConj (g i) (torusCochar T hT y))
  {m n : Cocharacter k (Spec[k] B) → ℤ}

include he in
private theorem torus_forms (hm : IsStateFunction T m) :
    ∃ S₀ : Finset (L →+ ℤ), ∀ i, ∃ S ⊆ S₀, ∀ y t,
      t ≤ m (p (e i y)) ↔ ∀ f ∈ S, t ≤ f y := by
  classical
  let ev : CharLattice k T → (L →+ ℤ) :=
    fun χ => (AddMonoidHom.eval χ).comp L.subtype.toAddMonoidHom
  obtain ⟨Φ,hΦ⟩ := hm.states
  refine ⟨Φ.image ev,fun i => ?_⟩
  obtain ⟨D,hD,hd⟩ := hΦ (g i)⁻¹
  refine ⟨D.image ev,Finset.image_mono _ hD,fun y t => ?_⟩
  have hconj : cocharConj (g i)⁻¹ (p (e i y)) = torusCochar T hT y := by
    rw [he,cocharConj_cocharConj,inv_mul_cancel,cocharConj_one]
  have hmem : CocharFactorsThrough T (cocharConj (g i)⁻¹ (p (e i y))) :=
    hconj.symm ▸ torusCochar_mem T hT y
  obtain ⟨h₁,χ,hχ,h₂⟩ := hd _ hmem
  have hc := (cocharLatticeOf_eq_of_eq T hconj hmem (torusCochar_mem T hT y)).trans
    (torusCochar_coord T hT y)
  rw [hc] at h₁ h₂
  constructor
  · intro ht f hf
    obtain ⟨ψ,hψ,rfl⟩ := Finset.mem_image.mp hf
    exact ht.trans (h₁ ψ hψ)
  · intro ht
    rw [h₂]
    exact ht _ (Finset.mem_image_of_mem ev hχ)

include he in
theorem torus_states (hm : IsStateFunction T m) (hn : IsStateFunction T n) :
    FiniteStates e (fun x t => 0 < t ∧ t ≤ m (p x) ∧ 0 ≤ n (p x)) := by
  obtain ⟨S₀,hS⟩ := torus_forms hT L he hm
  obtain ⟨C₀,hC⟩ := torus_forms hT L he hn
  refine ⟨S₀,C₀,fun i => ?_⟩
  obtain ⟨S,hs,h⟩ := hS i
  obtain ⟨C,hc,h'⟩ := hC i
  exact ⟨S,hs,C,hc,fun y t => and_congr_right' (and_congr (h y t) (h' y 0))⟩

variable [IsDomain B] [Algebra.FiniteType k B] [IsDomain (B ⧸ T)]

theorem torus_form (ht : IsMaxTorusIdeal k B T) :
    ∃ b : LinearMap.BilinForm ℤ L, (∀ x y, b x y = b y x) ∧
      (∀ x, x ≠ 0 → 0 < b x x) ∧
      ∀ (g : WithConv (B →ₐ[k] k)) (x : L),
        ⌊weylLength ht (cocharConj g (torusCochar T ht.isTorus x)) ^ 2⌋ = b x x := by
  obtain ⟨b,hs,hb⟩ := exists_bilinForm_weylNormSq ht
  refine ⟨b.compl₁₂ L.subtype L.subtype,fun x y => hs x y,fun x hx => ?_, fun g x => ?_⟩
  · change 0 < b x.val x.val
    rw [hb]
    exact weylNormSq_pos ht (Subtype.coe_ne_coe.mpr hx)
  · change _ = b x.val x.val
    rw [weylLength_cocharConj,weylLength_sq ht _ (torusCochar_mem _ _ _),torusCochar_coord,
      Int.floor_intCast,hb]

end AlgebraicGeometry.GroupScheme
