import Mathlib.Data.Nat.Factorization.Basic
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Supplement.Reductive

/-! # Reduced finite subgroups in the two-chart example

An odd power of a square root of a nonsquare gives an equation on the
second chart. Extracting a coefficient over F shows that the whole chart
must be absent from any reduced finite F-defined subgroup.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Obstruction

variable {F k : Type u} [Field F] [Field k] [Algebra F k] (a : Fˣ)
local notation:max "A" => Coords a
local notation:max "Gr" => (k ⊗[F] Coords a)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "Z" I:max => killSubgroup (k := k) I
local notation "K" => identityComponentIdeal k (k ⊗[F] Coords a)

private theorem extract (ha : ∀ b : F, b^2 ≠ a.val) {q : k} (hq : q^2 = algebraMap F k a.val)
    {n : ℕ} (hn : Odd n) : ∃ ℓ : k →ₗ[F] F, ℓ 1 = 0 ∧ ℓ (q^n) ≠ 0 := by
  let U := Submodule.span F ({1} : Set k)
  have ho : q^n ∉ U := by
    intro h
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp h
    obtain ⟨m,rfl⟩ := hn
    rw [Algebra.smul_def,mul_one,pow_add,pow_mul,hq,pow_one] at hr
    apply ha (r / a.val^m)
    apply (algebraMap F k).injective
    rw [map_pow,map_div₀,map_pow,hr,mul_div_cancel_left₀ _ (pow_ne_zero _
      ((map_ne_zero_iff _ (algebraMap F k).injective).mpr a.ne_zero)),hq]
  obtain ⟨f,hf,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ho inferInstance
  have h1 : f 1 ∈ U.map f := ⟨1,Submodule.subset_span (Set.mem_singleton _),rfl⟩
  rw [he,Submodule.mem_bot] at h1
  exact ⟨f,h1,hf⟩

private theorem common_pow {G : Type u} [Group G] (P : Subgroup G) [Finite P] :
    ∃ m n : ℕ, Odd n ∧ ∀ z ∈ P, z^(2^m*n) = 1 := by
  obtain ⟨m,n,hn,he⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.card_pos (α := P)).ne'
  refine ⟨m,n,hn,fun z hz => ?_⟩
  rw [← he]
  exact congrArg Subtype.val (pow_card_eq_one' (G := P) (x := ⟨_,hz⟩))

variable [CharP k 2] [IsAlgClosed k]
  (M : Subgroup (WithConv ((k ⊗[F] Coords a) →ₐ[k] k))) [Finite M]

omit [IsAlgClosed k] in
private theorem exponent (q : k) (hq : q^2 = algebraMap F k a.val) :
    ∃ n : ℕ, Odd n ∧ ∀ x y : kˣ, g a (true,x,y) ∈ M → q^n * y.val^n = 1 := by
  obtain ⟨m,n,hn,he⟩ := common_pow M
  refine ⟨n,hn,fun x y hy => ?_⟩
  have hp' := he _ (M.pow_mem hy 2)
  rw [g_square,g_pow,← g_one a] at hp'
  have hi := congrArg (fun p : Data k => p.2.2.val) (g_inj a hp')
  apply iterateFrobenius_inj k 2 (m+1)
  rw [iterateFrobenius_def,iterateFrobenius_def,one_pow,← mul_pow,← pow_mul,
    pow_succ,show n * (2^m * 2) = 2 * (2^m * n) by ac_rfl,pow_mul,mul_pow,hq]
  simpa [scalar] using hi

theorem finite_defined_le (ha : ∀ b : F, b^2 ≠ a.val)
    (h : ∃ J : Ideal A, vanishingIdeal k Gr M = extendIdeal F k J) :
    M ≤ Z K := by
  obtain ⟨J,hJ⟩ := h
  obtain ⟨q,hq⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F k a.val) (by decide : 0 < 2)
  obtain ⟨n,hn,h⟩ := exponent a M q hq
  obtain ⟨ℓ,h1,hℓ⟩ := extract a ha hq hn
  let v := (V a).val
  let b := tag a * v^n
  have hb : ((q^n) ⊗ₜ[F] b - (1 : k) ⊗ₜ[F] tag a) ∈ extendIdeal F k J := by
    rw [← hJ]
    intro z hz
    obtain ⟨⟨i,x,y⟩,rfl⟩ := g_surj a z
    have he : (q^n) ⊗ₜ[F] b = q^n • ((1 : k) ⊗ₜ[F] b) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    have he' : ((1 : k) ⊗ₜ[F] b) = ((1 : k) ⊗ₜ[F] tag a) * ((1 : k) ⊗ₜ[F] v)^n := by
      exact (show (Algebra.TensorProduct.includeRight : A →ₐ[F] Gr) b = _ by
        rw [show b = tag a * v^n from rfl,map_mul,map_pow]; rfl)
    rw [he,he',map_sub,map_smul,smul_eq_mul,map_mul,map_pow,g_tag,g_V]
    cases i
    · simp
    · simp [h x y hz]
  have hr := row_mem J hb ℓ
  rw [map_sub,row_tmul,row_tmul,h1,zero_smul,sub_zero] at hr
  have hm : b ∈ J := (J.restrictScalars F).smul_mem_iff hℓ |>.mp hr
  have htag : tag a ∈ J := by
    have hv : IsUnit (v^n) := (V a).isUnit.pow n
    exact (Ideal.mul_unit_mem_iff_mem J hv).mp hm
  have hv : (1 : k) ⊗ₜ[F] tag a ∈ vanishingIdeal k Gr M := by
    rw [hJ]
    exact Ideal.mem_map_of_mem _ htag
  intro z hz
  obtain ⟨⟨i,x,y⟩,rfl⟩ := g_surj a z
  rw [g_mem]
  have hi := hv _ hz
  rw [g_tag] at hi
  cases i
  · rfl
  · simp at hi

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Obstruction
