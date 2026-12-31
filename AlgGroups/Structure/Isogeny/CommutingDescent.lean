import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.RingTheory.Noetherian.Nilpotent
import AlgGroups.Structure.CentreQuotient.Basic
import AlgGroups.Structure.Dynamic.FiltrationRationality
import AlgGroups.Structure.Isogeny.Cocharacters

/-! # Descent of a cocharacter through an inseparable extension

A cocharacter fixed by all Galois elements initially has coefficients
in the purely inseparable closure.
The two pullbacks to the tensor square also commute. In a faithful
representation the difference of the corresponding Laurent matrices is
nilpotent, so a common positive power agrees. Substitution by that power
is injective on Laurent polynomials.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

section Powers

variable {R : Type u} [CommRing R] {idx : Type} [Fintype idx] [DecidableEq idx]

private theorem nil_matrix (M : Matrix idx idx R) (h : ∀ i j, IsNilpotent (M i j)) :
    IsNilpotent M := by
  let S := Set.range fun p : idx × idx => M p.1 p.2
  let I := Ideal.span S
  have hI : I.FG := Submodule.fg_span (Set.finite_range _)
  have hle : I ≤ nilradical R := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨i,j⟩, rfl⟩
    exact mem_nilradical.mpr (h i j)
  obtain ⟨n, hn : I ^ n = ⊥⟩ := hI.isNilpotent_iff_le_nilradical.mpr hle
  have hm (m : ℕ) (i j : idx) : (M ^ m) i j ∈ I ^ m := by
    induction m generalizing j with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply]
      exact Ideal.sum_mem _ fun t _ =>
        Ideal.mul_mem_mul (ih t) (Ideal.subset_span ⟨(t,j),rfl⟩)
  refine ⟨n, ?_⟩
  ext i j
  have hz := hm n i j
  rw [hn] at hz
  exact hz

variable {F A : Type u} [Field F] [CommRing A] [HopfAlgebra F A] [Algebra.FiniteType F A]
  [Algebra F R]

/-- A pair of commuting points congruent modulo nilpotents has equal
positive powers in positive characteristic. -/
private theorem eq_pow_of_nil [Nontrivial R] (p : ℕ) [Fact p.Prime] [CharP F p]
    {x y : WithConv (A →ₐ[F] R)} (hc : Commute x y)
    (hn : ∀ a, IsNilpotent (x.ofConv a - y.ofConv a)) :
    ∃ n : ℕ, 0 < n ∧ x ^ n = y ^ n := by
  obtain ⟨m, f, hs⟩ := exists_surjective_glHopf (k := F) A
  let ρ := ((GLHopf.pointsEquiv F R (Fin m)).toMonoidHom.comp (pointsPullHom f R))
  let M : WithConv (A →ₐ[F] R) →* Matrix (Fin m) (Fin m) R := (Units.coeHom _).comp ρ
  have hi : Function.Injective M := by
    intro u v he
    have h : pointsPullHom f R u = pointsPullHom f R v :=
      (GLHopf.pointsEquiv F R (Fin m)).injective (Units.ext he)
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro a
    obtain ⟨b, rfl⟩ := hs a
    exact AlgHom.congr_fun (congrArg WithConv.ofConv h) b
  rcases isEmpty_or_nonempty (Fin m) with h | h
  · exact ⟨1, Nat.one_pos, hi (Subsingleton.elim _ _)⟩
  have : CharP R p := charP_of_injective_algebraMap (algebraMap F R).injective p
  obtain ⟨r, hr⟩ := nil_matrix (M x - M y)
    (fun i j => hn (f (glX F (Fin m) i j)))
  refine ⟨p ^ r, pow_pos (Fact.out : p.Prime).pos _, hi ?_⟩
  rw [map_pow, map_pow, ← sub_eq_zero, ← sub_pow_char_pow_of_commute p r (hc.map M)]
  exact pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le hr

end Powers

variable {F k A : Type u} [Field F] [Field k] [Algebra F k] [CommRing A] [HopfAlgebra F A]
local notation:max "Geo" R:max => (k ⊗[F] R)

private theorem tensor_descend (x : k)
    (h : (Algebra.TensorProduct.includeLeft : k →ₐ[F] k ⊗[F] k) x =
      (Algebra.TensorProduct.includeRight : k →ₐ[F] k ⊗[F] k) x) :
    ∃ a : F, x = algebraMap F k a := by
  obtain ⟨ρ, hρ⟩ := (Algebra.linearMap F k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap F k).injective)
  have h1 : ρ 1 = 1 := by
    have he := LinearMap.congr_fun hρ 1
    rwa [LinearMap.comp_apply, Algebra.linearMap_apply, map_one] at he
  refine ⟨ρ x, ?_⟩
  have hh := congrArg (fun z => TensorProduct.lid F k
    (TensorProduct.map ρ (LinearMap.id (R := F) (M := k)) z)) h
  simpa only [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeft_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
    h1, Algebra.smul_def, map_one, one_mul, mul_one] using hh.symm

private theorem nil_difference [IsAlgClosed k] [Algebra.IsAlgebraic F k]
    (p : ℕ) [Fact p.Prime] [CharP F p] (φ ψ : k →ₐ[F] k ⊗[F] k)
    (x : k) (hx : ∀ γ : k ≃ₐ[F] k, γ x = x) :
    IsNilpotent (φ x - ψ x) := by
  have : CharP (separableClosure F k) p :=
    charP_of_injective_algebraMap (algebraMap F (separableClosure F k)).injective p
  have : CharP (k ⊗[F] k) p :=
    charP_of_injective_algebraMap (algebraMap F (k ⊗[F] k)).injective p
  obtain ⟨n, ⟨y, hy⟩, he⟩ := IsPurelyInseparable.pow_mem (separableClosure F k) p x
  change y = x ^ p ^ n at he
  subst y
  obtain ⟨z, hz⟩ := FieldOfDefinition.mem_range_of_forall_algEquiv
    (mem_separableClosure_iff.mp hy) (fun γ => by rw [map_pow, hx γ])
  refine ⟨p ^ n, ?_⟩
  rw [sub_pow_char_pow, ← map_pow, ← map_pow, ← hz, φ.commutes, ψ.commutes, sub_self]

private theorem nil_laurent [IsAlgClosed k] [Algebra.IsAlgebraic F k]
    (p : ℕ) [Fact p.Prime] [CharP F p] (φ ψ : k →ₐ[F] k ⊗[F] k)
    (x : GmHopf k) (hx : ∀ n, ∀ γ : k ≃ₐ[F] k, γ (x.coeff n) = x.coeff n) :
    IsNilpotent (laurentMap F φ x - laurentMap F ψ x) := by
  have hx' : x = ∑ i ∈ x.coeff.support, AddMonoidAlgebra.single i (x.coeff i) := by
    exact x.sum_coeff_single.symm
  rw [hx', map_sum, map_sum, ← Finset.sum_sub_distrib]
  apply isNilpotent_sum
  intro i _
  rw [laurentMap, laurentMap, AddMonoidAlgebra.mapAlgHom_single,
    AddMonoidAlgebra.mapAlgHom_single, LaurentPolynomial.single_eq_C_mul_T,
    LaurentPolynomial.single_eq_C_mul_T, ← sub_mul, ← map_sub]
  exact (Commute.all _ _).isNilpotent_mul_right ((nil_difference p φ ψ (x.coeff i) (hx i)).map LaurentPolynomial.C)

variable [IsAlgClosed k] {c : Cocharacter k (Spec[k] ((k ⊗[F] A)))}

private theorem universal_pow (c : Cocharacter k (Spec[k] (Geo A))) (m : ℕ) (a : Geo A) :
    ((toConv (cocharAlg k c)) ^ m).ofConv a =
      AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.mulLeft (m : ℤ)) (cocharAlg k c a) := by
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_laurentEvalT_eq_zero
  intro t
  rw [map_sub, laurentEvalT_mapDomain, sub_eq_zero, ← convPost_ofConv_apply, map_pow,
    ← cocharEval_apply, CentreQuotient.cocharEval_pow]
  have e : convPost k (Geo A) (laurentEvalT k t) (toConv (cocharAlg k c)) =
      cocharEval c t := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro y
    rw [convPost_ofConv_apply, cocharEval_apply]
  rw [e]

variable [Algebra.IsAlgebraic F k] [Algebra.FiniteType F A]

/-- Invariance under Galois automorphisms suffices for a cocharacter
whose two pullbacks to the tensor square commute. -/
theorem descend_commuting_cochar
    (hfix : ∀ a : A, ∀ n, ∀ γ : k ≃ₐ[F] k, γ ((cocharAlg k c ((1 : k) ⊗ₜ[F] a)).coeff n) =
      (cocharAlg k c ((1 : k) ⊗ₜ[F] a)).coeff n)
    (hc : let x := extPts F k A (GmHopf k) (toConv (cocharAlg k c))
          Commute (convPost F A (laurentMap F (Algebra.TensorProduct.includeLeft :
            k →ₐ[F] k ⊗[F] k)) x) (convPost F A (laurentMap F (Algebra.TensorProduct.includeRight :
            k →ₐ[F] k ⊗[F] k)) x)) :
    ∃ c₀ : Cocharacter F (Spec[F] A), cocharExt k c₀ = c := by
  apply WeightFiltration.exists_cocharExt_eq_of_coeff
  obtain ⟨p, hp⟩ := CharP.exists F
  rcases CharP.char_is_prime_or_zero F p with hprime | rfl
  · have := Fact.mk hprime
    let φ : k →ₐ[F] k ⊗[F] k := Algebra.TensorProduct.includeLeft
    let ψ : k →ₐ[F] k ⊗[F] k := Algebra.TensorProduct.includeRight
    obtain ⟨m, hm, he⟩ := eq_pow_of_nil p hc fun a => by
      rw [convPost_ofConv_apply, convPost_ofConv_apply, extPts_apply]
      exact
        nil_laurent p φ ψ (cocharAlg k c ((1 : k) ⊗ₜ[F] a)) (hfix a)
    intro a n
    apply tensor_descend
    rw [← map_pow, ← map_pow, ← map_pow, ← map_pow] at he
    let s : ℤ →+ ℤ := AddMonoidHom.mulLeft (m : ℤ)
    have hs : Function.Injective s := fun i j hij => mul_left_cancel₀
      (show (m : ℤ) ≠ 0 by exact_mod_cast hm.ne') hij
    have he' := congrArg (fun z : WithConv (A →ₐ[F] GmHopf (k ⊗[F] k)) =>
      (z.ofConv a).coeff (s n)) he
    simp only [convPost_ofConv_apply, extPts_apply, universal_pow, laurentMap_coeff] at he'
    have hj : (AddMonoidAlgebra.mapDomainAlgHom k k s
        (cocharAlg k c ((1 : k) ⊗ₜ[F] a))).coeff (s n) = (cocharAlg k c ((1 : k) ⊗ₜ[F] a)).coeff n :=
      Finsupp.mapDomain_apply_of_injective hs _ n
    rw [hj] at he'
    exact he'
  · have : CharZero F := CharP.charP_to_charZero _
    intro a n
    obtain ⟨r, hr⟩ := FieldOfDefinition.mem_range_of_forall_algEquiv
      (Algebra.IsSeparable.isSeparable F _) (hfix a n)
    exact ⟨r, hr.symm⟩

end AlgebraicGeometry.GroupScheme
