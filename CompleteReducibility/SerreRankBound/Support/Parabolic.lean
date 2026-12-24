/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.BaseConjugacy
import AlgGroups.Structure.Isogeny.PointHom
import ReductiveReps.SL2.ExtSimple
import CompleteReducibility.LinearlyReductiveExtension
import CompleteReducibility.SerreRankBound.Support.Grading

/-!
# Parabolic subgroups which contain the image of a homomorphism

Let `G = Spec A` be connected reductive over an algebraically closed field `k`.

* `GCR X`: the subgroup `X` of `G(k)` is `G`-completely reducible. This is `IsGCompletelyReducible`, for a subgroup of `WithConv (A →ₐ[k] k)`.
* `Conjugation.conjHom φ u`: the homomorphism `φ` followed by conjugation with `u`.
* `LeviProjection.LIrr c Y`: a subgroup `Y` of the Levi subgroup `L_c` is `L_c`-irreducible. Then it is `G`-completely reducible (`LIrr.gcr`).
* `LeviProjection.exists_limHom`: if the image of `φ : Y → G` lies in `P_c`, then the composite of `φ` with the projection `P_c → L_c` is a homomorphism of algebraic groups.
* `SerreBound.Minimal c X`: the parabolic subgroup `P_c` is minimal among those containing `X`. Then the image of `X` in `L_c` is irreducible (`Minimal.lirr`).
* `LeviTorus.exists_isMaxTorusIdeal_of_levi`, `LeviProjection.exists_maxTorus_pair`: maximal tori which contain given tori or cocharacters.
* `Dominance.exists_dominant`: every functional on the characters of `T` is dominant for some base with the given Cartan matrix.
* `LeviProjection.tor_upper`, `tor_lower`, `tor_wy`: relations between the elements `diag(t, t⁻¹)`, `x(s)`, `y(s)` and the Weyl group element of `SL₂`.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped TensorProduct MonoidalCategory MonObj

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The subgroup `X` of `G(k)`, `G = Spec A`, is `G`-completely reducible. -/
def GCR {A : Type u} [CommRing A] [HopfAlgebra k A] (X : Subgroup (WithConv (A →ₐ[k] k))) : Prop :=
  IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)

section Commute
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

omit [Algebra.FiniteType k A] [IsDomain A] in
lemma mem_leviSubgroup_iff_commute (c : Cocharacter k (Spec[k] A)) (g : WithConv (A →ₐ[k] k)) :
    g ∈ leviSubgroup k k c ↔ ∀ s : kˣ, Commute (cocharEval (k := k) c s) g := by
  rw [← killsIdeal_levi_iff, killsIdeal_dynamicLeviIdeal_iff_commute]; rfl

end Commute

/-! ### Conjugation -/

namespace Conjugation

section Conj
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- The homomorphism `φ` followed by conjugation with `u`. -/
noncomputable def conjHom {B : Type u} [CommRing B] [HopfAlgebra k B] (φ : A →ₐc[k] B) (u : WithConv (A →ₐ[k] k)) : A →ₐc[k] B :=
  φ.comp (conjBialgEquiv u).toBialgHom

theorem conjHom_apply {B : Type u} [CommRing B] [HopfAlgebra k B] (φ : A →ₐc[k] B) (u : WithConv (A →ₐ[k] k)) (a : A) :
    conjHom φ u a = φ (conjAlgEquiv u a) := rfl

theorem conjHom_points {B : Type u} [CommRing B] [HopfAlgebra k B] (φ : A →ₐc[k] B) (u : WithConv (A →ₐ[k] k)) (g : WithConv (B →ₐ[k] k)) :
    kPointsPullHom (k := k) (conjHom φ u) g = u * kPointsPullHom (k := k) φ g * u⁻¹ :=
  WithConv.ofConv_injective (comp_conjAlgEquiv (kPointsPullHom (k := k) φ g) u)

/-- Conjugation by `u` on points over a reduced algebra, tested at points. -/
theorem conj_point {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [_root_.IsReduced B] (x : WithConv (A →ₐ[k] B)) (u : WithConv (A →ₐ[k] k)) :
    convPost k A (Algebra.ofId k B) u * x * (convPost k A (Algebra.ofId k B) u)⁻¹ = WithConv.toConv (x.ofConv.comp (conjAlgEquiv u).toAlgHom) := by
  refine WithConv.ofConv_injective (AlgHom.ext fun a => eq_of_forall_point (k := k) fun g => ?_)
  have h1 : convPost k A g.ofConv (convPost k A (Algebra.ofId k B) u) = u := WithConv.ofConv_injective (AlgHom.ext fun y => by
    rw [Graded.convPost_ofConv, Graded.convPost_ofConv]; exact g.ofConv.commutes _)
  have h2 : convPost k A g.ofConv (convPost k A (Algebra.ofId k B) u * x * (convPost k A (Algebra.ofId k B) u)⁻¹) = u * convPost k A g.ofConv x * u⁻¹ := by
    rw [map_mul, map_mul, map_inv, h1]
  refine (Graded.convPost_ofConv g.ofConv _ a).symm.trans ?_
  rw [h2, ← comp_conjAlgEquiv]
  exact Graded.convPost_ofConv g.ofConv x _

end Conj

end Conjugation

/-! ### Irreducible subgroups of a Levi subgroup -/

namespace LeviProjection

section Irreducible
open LinearlyReductiveExtension

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- `Y ≤ L_c` is `L_c`-irreducible: if `d` commutes with `c` and `Y ≤ P_d` then `L_c ≤ P_d`. -/
def LIrr (c : Cocharacter k (Spec[k] A)) (Y : Subgroup (WithConv (A →ₐ[k] k))) : Prop :=
  Y ≤ leviSubgroup k k c ∧ ∀ d : Cocharacter k (Spec[k] A),
    (∀ s t : kˣ, cocharEval (k := k) c s * cocharEval (k := k) d t = cocharEval (k := k) d t * cocharEval (k := k) c s) →
      Y ≤ parSubgroup k k d → leviSubgroup k k c ≤ parSubgroup k k d

/-- An `L_c`-irreducible subgroup is `H`-completely reducible. -/
theorem LIrr.gcr [IsDomain A] (hred : IsReductive k (Spec[k] A)) {c : Cocharacter k (Spec[k] A)} {Y : Subgroup (WithConv (A →ₐ[k] k))}
    (h : LIrr c Y) : GCR Y := by
  let J := dynamicLeviIdeal k A c
  let X : Subgroup (WithConv ((A ⧸ J) →ₐ[k] k)) := Y.comap (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J))
  have hX : X.map (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J)) = Y := by
    refine Subgroup.map_comap_eq_self fun x hx => ?_
    exact exists_kPointsPullHom_mk_eq J ((killsIdeal_levi_iff k x).2 (h.1 hx))
  rw [GCR, ← hX]
  refine isGCompletelyReducible_of_levi c hred X (isGCompletelyReducible_of_isGIrreducible k _ fun d₀ hd₀ => ?_)
  obtain ⟨d, hd, rfl⟩ : ∃ d hd, cocharRestrict J d hd = d₀ :=
    ⟨_, _, cocharRestrict_cocharOfQuotient J d₀ (cocharFactorsThrough_cocharOfQuotient_self J d₀)⟩
  have hiff : ∀ y : WithConv ((A ⧸ J) →ₐ[k] k), Spec.mapMulEquiv y ∈ dynamicParabolic k (A ⧸ J) (cocharRestrict J d hd) ↔
      kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J) y ∈ parSubgroup k k d := fun y => by
    rw [mem_dynamicParabolic_mapMulEquiv_iff, ← killsIdeal_parabolic_iff, ← map_mk_dynamicParabolicIdeal (J := J) d hd, killsIdeal_map_mk_iff,
      killsIdeal_parabolic_iff]
  have hcd : ∀ s t : kˣ, cocharEval (k := k) c s * cocharEval (k := k) d t = cocharEval (k := k) d t * cocharEval (k := k) c s := fun s t =>
    (mem_leviSubgroup_iff_commute c _).mp ((killsIdeal_levi_iff k _).mp ((cocharFactorsThrough_iff_forall_cocharEval _ d).mp hd t)) s
  have h1 := h.2 d hcd (by
    rw [← hX]
    rintro _ ⟨y, hy, rfl⟩
    exact (hiff y).1 (hd₀ ⟨y, hy, rfl⟩))
  rw [eq_top_iff]
  intro y _
  obtain ⟨y, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A ⧸ J) (T := k)).surjective y
  exact (hiff y).2 (h1 ((killsIdeal_levi_iff k _).1 (killsIdeal_kPointsPullHom_mk J y)))

section Lim
variable [IsDomain A] {S : Type u} [CommRing S] [HopfAlgebra k S] [Algebra.FiniteType k S] [IsDomain S]

/-- **The projection to the Levi subgroup** of a homomorphism with values in `P_c`. -/
theorem exists_limHom (c : Cocharacter k (Spec[k] A)) (φ : A →ₐc[k] S) (hφ : ∀ x, kPointsPullHom (k := k) φ x ∈ parSubgroup k k c) :
    ∃ ψ : A →ₐc[k] S, ∀ x, kPointsPullHom (k := k) ψ x = limitMapPoints c ⟨kPointsPullHom (k := k) φ x, hφ x⟩ := by
  have key : ∀ (x : WithConv (S →ₐ[k] k)) a, x.ofConv (φ (dynCoeff k c 0 a)) = (limitMapPoints c ⟨kPointsPullHom (k := k) φ x, hφ x⟩).ofConv a := fun x a =>
    (limitMapPoints_ofConv_apply c ⟨kPointsPullHom (k := k) φ x, hφ x⟩ a).symm
  let f : A →ₐ[k] S := AlgHom.ofLinearMap ((φ : A →ₐ[k] S).toLinearMap ∘ₗ dynCoeffLin c 0)
    (eq_of_forall_point (k := k) fun x => by rw [map_one x.ofConv]; exact (key x 1).trans (map_one _))
    fun a b => eq_of_forall_point (k := k) fun x => by
      rw [map_mul x.ofConv]
      exact (key x _).trans ((map_mul _ _ _).trans (congrArg₂ _ (key x a).symm (key x b).symm))
  have hf : ∀ x : WithConv (S →ₐ[k] k), WithConv.toConv (x.ofConv.comp f) = limitMapPoints c ⟨kPointsPullHom (k := k) φ x, hφ x⟩ := fun x =>
    WithConv.ofConv_injective (AlgHom.ext fun a => key x a)
  obtain ⟨ψ, hψ⟩ := exists_bialgHom_of_points f fun x y => by
    rw [hf, hf, hf, ← map_mul]
    congr 1
    exact Subtype.ext (map_mul _ _ _)
  refine ⟨ψ, fun x => ?_⟩
  rw [← hf]
  exact WithConv.ofConv_injective (AlgHom.ext fun a => congrArg x.ofConv (hψ a))

end Lim

end Irreducible

section Matrices
open Matrix Polynomial SL2Poly SL2Restricted SL2Ext Module.End SL2Restricted.IsRestricted

variable {p : ℕ} [Fact p.Prime] [CharP k p] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

omit [IsAlgClosed k] [Fact p.Prime] [CharP k p] [FiniteDimensional k V] in
theorem tor_upper (ω : SpecialLinearGroup (Fin 2) k →* Module.End k V) (s : kˣ) (t : k) :
    ω (tor s) * ω (upper t) = ω (upper (((s ^ (2 * 1 : ℤ) : kˣ) : k) * t)) * ω (tor s) := by
  rw [← map_mul, ← map_mul]
  congr 1
  apply ext_fin <;> simp only [mul_fin] <;> simp [upper, tor]
  field_simp
omit [IsAlgClosed k] [Fact p.Prime] [CharP k p] [FiniteDimensional k V] in
theorem tor_lower (ω : SpecialLinearGroup (Fin 2) k →* Module.End k V) (s : kˣ) (t : k) :
    ω (tor s) * ω (lower t) = ω (lower (((s ^ (2 * -1 : ℤ) : kˣ) : k) * t)) * ω (tor s) := by
  rw [← map_mul, ← map_mul]
  congr 1
  apply ext_fin <;> simp only [mul_fin] <;> simp [lower, tor]
  field_simp

/-- The nontrivial Weyl group element. -/
def wy (k : Type u) [Field k] : SpecialLinearGroup (Fin 2) k := ⟨!![0, 1; -1, 0], by simp [det_fin_two]⟩

omit [IsAlgClosed k] in
theorem tor_wy (t : kˣ) : tor t * wy k = wy k * tor t⁻¹ := by
  apply ext_fin <;> simp only [mul_fin] <;> simp [tor, wy]

end Matrices

end LeviProjection

namespace LeviTorus

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- A torus in the centraliser of a cocharacter lies in a maximal torus containing the cocharacter. -/
theorem exists_isMaxTorusIdeal_of_levi {S : Ideal A} (hS : IsTorusIdeal k A S) (c : Cocharacter k (Spec[k] A)) (h : dynamicLeviIdeal k A c ≤ S) :
    ∃ J : Ideal A, IsMaxTorusIdeal k A J ∧ J ≤ S ∧ CocharFactorsThrough J c := by
  have _ : IsDomain (A ⧸ dynamicLeviIdeal k A c) := isDomain_dynamicLevi c
  have _ : Algebra.FiniteType k (A ⧸ dynamicLeviIdeal k A c) := inferInstance
  obtain ⟨K, hK, hle⟩ := exists_isMaxTorusIdeal_le_of_isTorusIdeal (hS.map_mk (dynamicLeviIdeal k A c) h)
  have hJ := hK.comap_levi c
  refine ⟨_, hJ, ?_, (dynamicLeviIdeal_le_iff_cocharFactorsThrough c hJ).1 fun a ha => ?_⟩
  · rw [← comap_map_mk_of_le h]
    exact Ideal.comap_mono hle
  · rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact K.zero_mem

end LeviTorus

namespace LeviProjection

section Tori
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

section Torus
variable {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

/-- **Commuting cocharacters** lie in a common maximal torus. -/
theorem exists_maxTorus_pair (c d : Cocharacter k (Spec[k] A)) (h : ∀ s t, Commute (cocharEval (k := k) c s) (cocharEval (k := k) d t)) :
    ∃ J : Ideal A, IsMaxTorusIdeal k A J ∧ CocharFactorsThrough J c ∧ CocharFactorsThrough J d := by
  obtain ⟨J, h1, h2, h3⟩ := LeviTorus.exists_isMaxTorusIdeal_of_levi (isTorusIdeal_cocharImageIdeal (k := k) d) c
    ((cocharFactorsThrough_iff_le_cocharImageIdeal _ d).1 ((cocharFactorsThrough_iff_forall_cocharEval _ d).2 fun t => (killsIdeal_dynamicLeviIdeal_iff_commute c _).2 fun s => h s t))
  exact ⟨J, h1, h3, (cocharFactorsThrough_iff_le_cocharImageIdeal J d).2 h2⟩

end Torus

end Tori

end LeviProjection

namespace Dominance

section Group
variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

/-- A homomorphism `f : X(T) → ℤ` is dominant for some base with the given Cartan matrix. -/
lemma exists_dominant (b₀ : (reductiveRootDatum I hred hT).Base) {r : ℕ} (e₀ : Fin r ≃ b₀.support) (f : CharLattice k I →+ ℤ) :
    ∃ (b : (reductiveRootDatum I hred hT).Base) (e : Fin r ≃ b.support), b.cartanMatrix.submatrix e e = b₀.cartanMatrix.submatrix e₀ e₀ ∧
      ∀ j, 0 ≤ f (e j).1.1 := by
  have := finite_rootSet_subtype I hT
  have := isReduced_reductiveRootDatum I hred hT
  have := isCrystallographic_reductiveRootDatum I hred hT
  have := moduleFinite_charLattice I hT.isTorus
  obtain ⟨b, hb⟩ := RootDatum.exists_base_dominant (reductiveRootDatum I hred hT) f
  let e₁ : Fin r ≃ b.support := e₀.trans (b₀.toWeightBasisInt.indexEquiv b.toWeightBasisInt)
  obtain ⟨-, σ, -, h⟩ := RootPairing.Base.exists_weyl_perm b₀ b e₀ e₁
  refine ⟨b, σ.trans e₁, Matrix.ext fun i j => ?_, fun j => hb _ (e₁ (σ j)).2⟩
  have h1 := h i j
  have h2 := (reductiveRootDatum I hred hT).algebraMap_pairingIn ℤ (e₀ i) (e₀ j)
  have h3 := (reductiveRootDatum I hred hT).algebraMap_pairingIn ℤ (e₁ (σ i)) (e₁ (σ j))
  exact h3.trans (h1.symm.trans h2.symm)

end Group

end Dominance

/-! ### Minimal parabolic subgroups -/

namespace SerreBound

section Levels
open LeviProjection LinearlyReductiveExtension
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- `P_c` is minimal among the parabolic subgroups containing `X`. -/
def Minimal (c : Cocharacter k (Spec[k] A)) (X : Subgroup (WithConv (A →ₐ[k] k))) : Prop :=
  X ≤ parSubgroup k k c ∧ ∀ σ : Cocharacter k (Spec[k] A), X ≤ parSubgroup k k σ → parSubgroup k k σ ≤ parSubgroup k k c →
    parSubgroup k k c ≤ parSubgroup k k σ

theorem exists_minimal (N : Subgroup (WithConv (A →ₐ[k] k))) : ∃ c : Cocharacter k (Spec[k] A), Minimal c N := by
  have _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨_, ⟨c, rfl, hNc⟩, hmin⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : _root_.IsNoetherian A A)
    {J : Ideal A | ∃ c : Cocharacter k (Spec[k] A), J = dynamicParabolicIdeal k A c ∧ N ≤ parSubgroup k k c}
    ⟨_, trivialCocharacter k _, rfl, fun n _ => by
      rw [← mem_dynamicParabolic_mapMulEquiv_iff, dynamicParabolic_trivial]; trivial⟩
  refine ⟨c, hNc, fun σ hσ hle y hy => ?_⟩
  have hJ : dynamicParabolicIdeal k A c = dynamicParabolicIdeal k A σ := by
    have _ : IsDomain (A ⧸ dynamicParabolicIdeal k A σ) := isDomain_dynamicParabolic σ
    have h1 : dynamicParabolicIdeal k A c ≤ dynamicParabolicIdeal k A σ := le_of_forall_killsIdeal (k := k) _ _ fun g hg => by
      rw [killsIdeal_parabolic_iff] at hg ⊢
      exact hle hg
    exact h1.eq_of_not_lt (hmin _ ⟨σ, rfl, hσ⟩)
  rw [← killsIdeal_parabolic_iff, ← hJ, killsIdeal_parabolic_iff]; exact hy

/-- The image in the Levi subgroup of a minimal parabolic subgroup is irreducible. -/
theorem Minimal.lirr {c : Cocharacter k (Spec[k] A)} {N : Subgroup (WithConv (A →ₐ[k] k))} (h : Minimal c N) : LIrr c (limitImage c N) := by
  obtain ⟨hNc, hmin⟩ := h
  refine ⟨limitImage_le_leviSubgroup c N, fun d hcd hd₀ => ?_⟩
  obtain ⟨T, hT, c', d', -, -, m, hm⟩ := BMR.exists_dynamicParabolic_nsmul_add_eq_of_commute c d hcd
  obtain ⟨hσ, hPσ, -, hle⟩ := hm m le_rfl
  set σ := T.cocharacter k (m • c' + d')
  have hNσ : N ≤ parSubgroup k k σ := fun n hn => by
    have h1 : limitMapPoints c ⟨n, hNc hn⟩ ∈ limitImage c N := (mem_limitImage_iff c hNc _).2 ⟨n, hn, rfl⟩
    have h2 := limitMapPoints_mem_leviSubgroup c ⟨n, hNc hn⟩
    have h3 := limitMapPoints_inv_mul_mem_uniSubgroup c (hNc hn)
    rw [← mem_dynamicParabolic_mapMulEquiv_iff, hPσ, ← mul_inv_cancel_left (limitMapPoints c ⟨n, hNc hn⟩) n, map_mul]
    exact mul_mem (Subgroup.mem_sup_left ⟨(mem_dynamicParabolic_mapMulEquiv_iff k A d _).2 (hd₀ h1), (mem_dynamicLevi_mapMulEquiv_iff k A c _).2 h2⟩)
      (Subgroup.mem_sup_right ((mem_dynamicUnipotent_mapMulEquiv_iff k A c _).2 h3))
  intro y hyL
  rw [← mem_parSubgroup_iff_of_commute hσ hcd hyL]
  refine hmin σ hNσ (fun x hx => ?_) (leviSubgroup_le_parSubgroup c k hyL)
  rw [← mem_dynamicParabolic_mapMulEquiv_iff] at hx ⊢
  exact hle hx

theorem Minimal.congr {c c' : Cocharacter k (Spec[k] A)} {N : Subgroup (WithConv (A →ₐ[k] k))} (h : Minimal c N)
    (hcc : parSubgroup k k c = parSubgroup k k c') : Minimal c' N := by
  unfold Minimal at h ⊢; rwa [← hcc]

end Levels

end SerreBound

end SerreRankBound
end GroupScheme
end AlgebraicGeometry
