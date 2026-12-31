import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Shear
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Twist

/-! # Factoring a normaliser element as a repeated isometry times a centraliser element -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

open Subgroup
variable {D : ClassicalForm k W} {ρ : Representation k Γ W}

/-- Diagonal embedding on linear automorphisms. -/
def repeatMap (k : Type u) (W : Type v) [Field k] [AddCommGroup W] [Module k W] :
    (W ≃ₗ[k] W) →* ((W × W) ≃ₗ[k] (W × W)) where
  toFun a := a.prodCongr a
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma repeat_apply (a : W ≃ₗ[k] W) (z : W × W) :
    repeatMap k W a z = (a z.1, a z.2) := rfl

lemma repeat_injective : Function.Injective (repeatMap k W) := by
  intro a b h
  exact LinearEquiv.ext fun x => congrArg Prod.fst (DFunLike.congr_fun h (x,0))

lemma repeat_range (ρ : Representation k Γ W) :
    (action (ρ.prod ρ)).range = (action ρ).range.map (repeatMap k W) := by
  rw [← MonoidHom.range_comp]
  rfl

lemma repeat_isometry (hd : D.B.Nondegenerate) {a : W ≃ₗ[k] W} (ha : a ∈ isometries D) :
    repeatMap k W a ∈ isometries (orthSum hd hd (same D)) :=
  ⟨fun x y => congrArg₂ (· + ·) (ha.1 x.1 y.1) (ha.1 x.2 y.2),
    fun x => congrArg₂ (· + ·) (ha.2 x.1) (ha.2 x.2)⟩

private lemma normalise_column [IsAlgClosed k] [Nontrivial W] (hd : D.B.Nondegenerate)
    {n : (W × W) ≃ₗ[k] (W × W)} (hi : n ∈ isometries (orthSum hd hd (same D)))
    {A : W ≃ₗ[k] W} {a b c d : k} (hh : ∀ z, n z = A.prodCongr A (blocks a b c d z)) :
    ∃ r : k, ∃ hr : r ≠ 0, A.trans (LinearEquiv.smulOfNeZero k W r hr) ∈ isometries D := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (a^2+c^2) (n := 2) (by norm_num)
  have hB (x y : W) : r^2 * D.B (A x) (A y) = D.B x y := by
    rw [hr]
    simpa [hh,blocks,pow_two,add_mul,mul_assoc] using hi.1 (x,0) (y,0)
  have h₀ : r ≠ 0 := by
    obtain ⟨x,y,hxy⟩ := pair_nonzero hd
    intro he
    exact hxy (by rw [← hB,he]; simp)
  refine ⟨r,h₀,?_,?_⟩
  · intro x y
    change D.B (r • A x) (r • A y) = D.B x y
    simpa [pow_two,mul_assoc] using hB x y
  · intro x
    change D.Q (r • A x) = D.Q x
    rw [QuadraticMap.map_smul,← pow_two,hr]
    simpa [hh,blocks,QuadraticMap.map_smul,add_mul,pow_two] using hi.2 (x,0)

/-- This uses full isometries on W. In the orthogonal case such an
isometry need not belong to SO(W). -/
theorem normaliser_factor [FiniteDimensional k W] [IsAlgClosed k] [Nontrivial W]
    (hd : D.B.Nondegenerate) (hr : NoSub ρ)
    {n : (W × W) ≃ₗ[k] (W × W)} (hn : n ∈ normalizer ((action (ρ.prod ρ)).range : Set _))
    (hi : n ∈ isometries (orthSum hd hd (same D))) :
    ∃ r ∈ isometries D, ∃ f ∈ commutant (ρ.prod ρ) ⊓ isometries (orthSum hd hd (same D)),
      n = repeatMap k W r * f := by
  obtain ⟨A,a,b,c,d,hh⟩ := normalising_blocks hr hn
  obtain ⟨r,hr,hi'⟩ := normalise_column hd hi hh
  let R := A.trans (LinearEquiv.smulOfNeZero k W r hr)
  let f := (repeatMap k W R)⁻¹ * n
  have hf (z : W × W) : f z = r⁻¹ • blocks a b c d z := by
    change (repeatMap k W R).symm (n z) = _
    rw [LinearEquiv.symm_apply_eq,hh]
    change A.prodCongr A _ = (r • A (r⁻¹ • (blocks a b c d z).1),
      r • A (r⁻¹ • (blocks a b c d z).2))
    rw [map_smul,map_smul,smul_inv_smul₀ hr,smul_inv_smul₀ hr]
    rfl
  refine ⟨R,hi',f,⟨?_,(isometries _).mul_mem ((isometries _).inv_mem (repeat_isometry hd hi')) hi⟩,by simp [f]⟩
  apply mem_commutant.mpr
  intro g z
  rw [hf, hf, blocks_commute, map_smul]

theorem normaliser_two [FiniteDimensional k W] [IsAlgClosed k] [Nontrivial W]
    (hd : D.B.Nondegenerate) (hr : NoSub ρ) (h₂ : (2:k) = 0)
    {n : (W × W) ≃ₗ[k] (W × W)} (hn : n ∈ normalizer ((action (ρ.prod ρ)).range : Set _))
    (hi : n ∈ isometries (orthSum hd hd (same D))) :
    ∃ r ∈ isometries D, ∃ t : k, n = repeatMap k W r * shear W t := by
  obtain ⟨r,hr',f,hf,he⟩ := normaliser_factor hd hr hn hi
  obtain ⟨t,rfl⟩ := (centraliser_two hd hr h₂ f).mp hf
  exact ⟨r,hr',t,he⟩

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
