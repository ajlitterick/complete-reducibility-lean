import AlgGroups.Structure.Borel.UnipotentPower
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Supplement.Component

/-! # Reductivity of the group used to test Lemma 7.1 -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Obstruction

variable {F k : Type u} [Field F] [Field k] [Algebra F k] (a : Fˣ)
local notation:max "Gr" => (k ⊗[F] Coords a)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "Z" I:max => killSubgroup (k := k) I
local notation "K" => identityComponentIdeal k (k ⊗[F] Coords a)

theorem g_pow (x y : kˣ) (n : ℕ) :
    g a (false,x,y) ^ n = g a (false,x ^ n,y ^ n) := by
  induction n with
  | zero => simp [g_one]
  | succ n ih => rw [pow_succ,ih,g_mul]; simp [op,pow_succ]

theorem g_square (x y : kˣ) :
    g a (true,x,y)^2 = g a (false,1,scalar a k * y^2) := by
  rw [sq,g_mul]
  simp [op,sq,mul_comm]

variable [CharP k 2] [IsAlgClosed k]

private theorem no_torsion (z : Pt Gr) (hz : z ∈ Z K) (n : ℕ) (hn : z ^ 2^n = 1) :
    z = 1 := by
  obtain ⟨⟨i,x,y⟩,rfl⟩ := g_surj a z
  obtain rfl : i = false := (g_mem a _).mp hz
  rw [g_pow,← g_one a] at hn
  have he (t : kˣ) (ht : t ^ 2^n = 1) : t = 1 := by
    apply Units.ext
    apply iterateFrobenius_inj k 2 n
    rw [iterateFrobenius_def,iterateFrobenius_def,← Units.val_pow_eq_pow_val,
      ht,Units.val_one,one_pow]
  have h := congrArg (fun p : Data k => p.2) (g_inj a hn)
  rw [he x (congrArg Prod.fst h),he y (congrArg Prod.snd h),g_one]

theorem reductive : IsReductive k (Spec[k] Gr) := by
  let J := unipotentRadicalIdeal k Gr
  obtain ⟨hd,_,hu,_⟩ := unipotentRadical_spec (k := k) (A := Gr)
  have : J.IsPrime := (Ideal.Quotient.isDomain_iff_prime J).mp hd
  have hJ : K ≤ J := identityComponentIdeal_le_of_isPrime J
  rw [isReductive_iff_unipotentRadical_trivial]
  refine le_antisymm (fun x hx => killsIdeal_one (k := k) _ x hx)
    (le_of_forall_killsIdeal (k := k) _ _ fun z hz => ?_)
  have hm : z ∈ Z K := (mem_killSubgroup_iff _ _).mpr fun x hx => hz _ (hJ hx)
  obtain ⟨t,ht⟩ := exists_kPointsPullHom_mk_eq J hz
  obtain ⟨n,hn⟩ := unipotent_p_power (p := 2) (B := Gr ⧸ J) hu t
  rw [no_torsion a z hm n (by rw [← ht,← map_pow,hn,map_one])]
  exact fun x hx => hx

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Obstruction
