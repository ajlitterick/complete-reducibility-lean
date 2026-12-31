import Mathlib.FieldTheory.PurelyInseparable.Basic
import AlgGroups.Structure.Rationality.GroundSubgroup
import AlgGroups.Structure.Rationality.SeparableDescent
import AlgGroups.Structure.Subgroups.FrobeniusPreimage

/-! # Descent of Galois-stable subgroup schemes up to Frobenius -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme

open WeightFiltration

variable {F k A : Type u} [Field F] [Field k] [Algebra F k]

section Pure

variable [IsPurelyInseparable F k] [CommRing A] [Algebra F A] [Algebra.FiniteType F A]
  (p : ℕ) [ExpChar F p] [ExpChar (k ⊗[F] A) p]
local notation:max "Gr" => (k ⊗[F] A)
local notation "extI" => (Algebra.TensorProduct.includeRight : A →ₐ[F] (k ⊗[F] A))

private theorem power_equations (I : Ideal Gr) :
    ∃ n : ℕ, ∃ J : Ideal A, I.map (iterateFrobenius Gr p n) = J.map extI := by
  have : IsNoetherianRing Gr := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨s,hs⟩ := Ideal.fg_of_isNoetherianRing I
  change Ideal.span (s : Set Gr) = I at hs
  have h (x : Gr) : ∃ n : ℕ, ∃ y : A, extI y = x ^ p^n := by
    let e := Algebra.TensorProduct.comm F k A
    obtain ⟨n,y,hy⟩ := IsPurelyInseparable.exists_pow_pow_mem_range_tensorProduct_of_expChar p (e x)
    exact ⟨n,y,e.injective (by rw [map_pow];exact hy)⟩
  choose m y hy using h
  let n := s.sup m
  let M := I.map (iterateFrobenius Gr p n)
  let J := M.comap (extI).toRingHom
  refine ⟨n,J,le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr le_rfl)⟩
  rw [← hs,Ideal.map_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  have he : iterateFrobenius Gr p n x = extI (y x ^ p^(n - m x)) := by
    rw [iterateFrobenius_def,map_pow,hy,← pow_mul,← pow_add,
      Nat.add_sub_of_le (Finset.le_sup hx)]
  rw [he]
  apply Ideal.mem_map_of_mem
  change extI _ ∈ M
  rw [← he]
  exact Ideal.mem_map_of_mem _ (hs ▸ Ideal.subset_span hx)

end Pure

variable [CommRing A] [HopfAlgebra F A] [IsAlgClosed k] [Algebra.IsAlgebraic F k]
local notation:max "Gr" => (k ⊗[F] A)
local notation:max "Sep" => (separableClosure F k)
local notation:max "Ge" => (k ⊗[separableClosure F k] (separableClosure F k ⊗[F] A))

theorem perfect_ideal [PerfectField F] (I : Ideal Gr)
    (hi : ∀ γ : k ≃ₐ[F] k, ∀ x ∈ I, semi γ x ∈ I) :
    ∃ J : Ideal A, I = extendIdeal F k J := by
  apply descend_separable_ideal I hi
  have hs : Function.Surjective (algebraMap Sep k) :=
    fun x => ⟨⟨x,mem_separableClosure_iff.mpr (Algebra.IsSeparable.isSeparable F x)⟩,rfl⟩
  exact ⟨_,(Ideal.map_comap_of_surjective _
    (Algebra.TensorProduct.includeRight_surjective (Sep ⊗[F] A) hs) _).symm⟩

variable [Algebra.FiniteType F A]

theorem stable_thickening (I : Ideal Gr) [I.IsHopfIdeal k]
    (hi : ∀ γ : k ≃ₐ[F] k, ∀ x ∈ I, semi γ x ∈ I) :
    ∃ (J : Ideal A) (_ : J.IsHopfIdeal F) (_ : (extendIdeal F k J).IsHopfIdeal k),
      extendIdeal F k J ≤ I ∧
        killSubgroup (k := k) (extendIdeal F k J) = killSubgroup (k := k) I := by
  let p := ringExpChar F
  have : ExpChar F p := inferInstanceAs (ExpChar F (ringExpChar F))
  have : ExpChar k p := expChar_of_injective_algebraMap (algebraMap F k).injective p
  have : ExpChar Sep p := expChar_of_injective_algebraMap (algebraMap F Sep).injective p
  have : Nontrivial Gr := (Bialgebra.counitAlgHom k Gr).domain_nontrivial
  have : Nontrivial Ge := (Bialgebra.counitAlgHom k Ge).domain_nontrivial
  have : ExpChar Gr p := expChar_of_injective_algebraMap (algebraMap k Gr).injective p
  have : ExpChar Ge p := expChar_of_injective_algebraMap (algebraMap k Ge).injective p
  let e := (towerEquiv F Sep k A).toAlgEquiv.toAlgHom.toRingHom
  obtain ⟨n,L,hL⟩ := power_equations (F := Sep) (A := Sep ⊗[F] A) p (I.map e)
  let q := iterateFrobenius Gr p n
  have he : e.comp q = (iterateFrobenius Ge p n).comp e :=
    RingHom.ext fun x => map_pow e x _
  have hI : ∀ γ : k ≃ₐ[F] k, ∀ x ∈ I.map q, semi γ x ∈ I.map q := by
    intro γ
    change I.map q ≤ Ideal.comap (semi γ).toRingHom (I.map q)
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change semi γ (x ^ p^n) ∈ I.map q
    rw [map_pow]
    exact Ideal.mem_map_of_mem q (hi _ _ hx)
  obtain ⟨J,hJ⟩ := descend_separable_ideal (I.map q) hI ⟨L,by
    rw [Ideal.map_map,he,← Ideal.map_map]; exact hL⟩
  change I.map q = extendIdeal F k J at hJ
  have hj : (extendIdeal F k J).IsHopfIdeal k :=
    hJ ▸ hopf_frobenius (k := k) p n I
  refine ⟨J,(isHopfIdeal_extendIdeal_iff F k J).mp hj,hj,?_,?_⟩
  · rw [← show I.map q = extendIdeal F k J from hJ]
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    have hp : 0 < p := (expChar_is_prime_or_one F p).elim Nat.Prime.pos
      (fun h => h.symm ▸ Nat.one_pos)
    exact I.pow_mem_of_mem hx _ (pow_pos hp _)
  · apply SetLike.ext
    intro x
    have : (I.map q).IsHopfIdeal k := hopf_frobenius (k := k) p n I
    rw [mem_killSubgroup_iff,← hJ,← mem_killSubgroup_iff]
    exact SetLike.ext_iff.mp (frobenius_points (k := k) p n I) _

end AlgebraicGeometry.GroupScheme
