import AlgGroups.Structure.Disconnected.TorusData
import Batteries.Tactic.OpenPrivate

/-!
# Fixed points of `C_{N_G(T)}(S)` on `Y(T)`, for every maximal torus `T ≥ S`

`exists_torusData` gives one maximal torus `T ≥ S` with `Y(T)^Γ = Y(S)`. The same proof applies to every such `T`.

* `fixedFactors_of_isMaxTorusIdeal`: for `S` a torus centralised by `J`, such that every cocharacter centralising `J` and `S` factors through `S`, and any
  maximal torus `T ≥ S` of `G`, `Y(T)^Γ = Y(S)`.
* `exists_isMaxTorusIdeal_le_of_isTorusIdeal_disc`: a torus of `G`, possibly disconnected, lies in a maximal torus.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv RootPairing

namespace AlgebraicGeometry
namespace GroupScheme

attribute [local instance] finiteType_quotient

open private commute_of_forall_normalizer_commute_subgroup commute_cocharEval_of_fixer exists_connected_centralizer_torus exists_isMaxTorusIdeal_le
  exists_mul_mem_normalizerPoints from AlgGroups.Structure.Disconnected.TorusData

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]

omit [_root_.IsReduced A] in
/-- A torus of `G`, possibly disconnected, lies in a maximal torus. -/
theorem exists_isMaxTorusIdeal_le_of_isTorusIdeal_disc {I_S : Ideal A} (hS : IsTorusIdeal k A I_S) : ∃ I_T : Ideal A, IsMaxTorusIdeal k A I_T ∧ I_T ≤ I_S :=
  exists_isMaxTorusIdeal_le hS

/-- **`Y(T)^Γ = Y(S)` for every maximal torus `T ≥ S`.** -/
theorem fixedFactors_of_isMaxTorusIdeal (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (J : Subgroup (WithConv (A →ₐ[k] k)))
    {I_S : Ideal A} (hS : IsTorusIdeal k A I_S) [I_S.IsHopfIdeal k] (hJS : ∀ s, KillsIdeal k A I_S s → ∀ x ∈ J, Commute x s)
    (hfac : ∀ γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)), (∀ lam : kˣ, ∀ x ∈ J, Commute x (cocharEval (k := k) γ lam)) →
      dynamicLeviIdeal k A γ ≤ I_S → CocharFactorsThrough I_S γ)
    {I_T : Ideal A} [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)] (hT : IsMaxTorusIdeal k A I_T) (hle : I_T ≤ I_S) :
    FixedFactors (WeylGroup k I_T) (subtorusRes k I_T I_S hle) := by
  intro y hy
  have _ := hS.isDomain
  obtain ⟨K, _, _, hredK, hKiff⟩ := exists_connected_centralizer_torus hred hS
  have hTprime : I_T.IsPrime := (Ideal.Quotient.isDomain_iff_prime I_T).mp hT.isDomain
  have hKT : K ≤ I_T := le_of_forall_killsIdeal (k := k) _ _ fun g hg => (hKiff g).mpr
    ⟨fun a ha => hg a (identityComponentIdeal_le_of_isPrime I_T ha),
      fun s hs => mul_comm_of_killsIdeal_isTorus I_T hT.isTorus hg fun a ha => hs a (hle ha)⟩
  obtain ⟨γ, hγ, rfl⟩ := exists_cocharLatticeOf_eq I_T hT.isTorus y
  have hN : ∀ n ∈ normalizerPoints k I_T, (∀ s, KillsIdeal k A I_S s → Commute n s) →
      ∀ lam : kˣ, Commute n (cocharEval (k := k) γ lam) := fun n hn hns lam =>
    commute_cocharEval_of_fixer hT.isTorus hle γ hγ hy hn hns lam
  -- `γ` is central in `L`
  have hL : ∀ g, KillsIdeal k A K g → ∀ lam : kˣ, Commute g (cocharEval (k := k) γ lam) :=
    fun g hg lam => commute_of_forall_normalizer_commute_subgroup K hredK hT hKT γ hγ
      (fun n hn hnK => hN n hn ((hKiff n).mp hnK).2) hg lam
  -- `J` centralises `γ`
  have hJγ : ∀ lam : kˣ, ∀ x ∈ J, Commute x (cocharEval (k := k) γ lam) := by
    intro lam x hx
    obtain ⟨q, hq, hqx⟩ := exists_mul_mem_normalizerPoints K hT hKT x fun y hy =>
      (hKiff _).mpr ⟨killsIdeal_identityComponentIdeal_conj x ((hKiff y).mp hy).1, fun s hs =>
        ((hJS s hs x hx).mul_left (((hKiff y).mp hy).2 s hs)).mul_left (hJS s hs x hx).inv_left⟩
    have h1 := hN _ hqx (fun s hs => (((hKiff q).mp hq).2 s hs).mul_left (hJS s hs x hx)) lam
    have h2 := (hL q hq lam).inv_left.mul_left h1
    rwa [inv_mul_cancel_left] at h2
  have hγS : CocharFactorsThrough I_S γ := hfac γ hJγ
    ((dynamicLeviIdeal_le_of_cocharFactorsThrough hT.toIsTorusIdeal hγ).trans hle)
  exact ⟨cocharLatticeOf I_S γ hγS, cocharLatticeOf_subtorusRes I_T I_S hle γ hγS⟩

end GroupScheme
end AlgebraicGeometry
