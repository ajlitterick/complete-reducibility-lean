/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Subgroups.NormalisedReductive
import AlgGroups.Structure.Disconnected.TorusData
import CompleteReducibility.CommutingReductive
import CompleteReducibility.LeviCR

/-!
# Complete reducibility relative to a normal subgroup

Let `G = Spec A` be a reductive group over `k = k̄` and `N` a closed normal subgroup; both may be disconnected. A subgroup `X ≤ N(k)` is
`G`-completely reducible iff it is `N`-completely reducible (Bate–Martin–Röhrle, *Complete reducibility and commuting subgroups*, J. reine angew.
Math. 621 (2008), Proposition 2.8). It is proved here with nothing assumed.

* `isGCompletelyReducible_map_pull_iff_of_normal`: the equivalence, for abstract subgroups `X`.
* `gcrIffNormalSubgroupCR`: the named proposition `GCRIffNormalSubgroupCR k A` holds.
* `isGCompletelyReducible_map_pull_of_cochar_normalises`: `N`-cr implies `G`-cr whenever `N` is reductive and normalised by all cocharacters of `G`.
* `exists_centralising_mul_cochar_of_normalises`: if a cocharacter `c` normalises a reductive group `N`, then a multiple of `c` is the product of a
  cocharacter centralising `N` and a cocharacter of `N`.
* `isReductive_vanishingIdeal_sup_cocharImage`: in that situation `N c(𝔾ₘ)` is closed and reductive.
* `isReductive_quotient_of_normal`: a reduced closed normal subgroup of a reductive group is reductive.

Proof. Let `X ≤ N` with `X ≤ P_c`. In `H = N c(𝔾ₘ)` choose a maximal torus `T` containing the image of `c`, and let `z` be the sum of the conjugates
of `c` under the Weyl group `W = N_H(T)/C_H(T)`. Then `z` is central in `H`, and `|W| c - z` has values in `[H, H] ≤ N`, so it is a cocharacter `d` of
`N` with `P_d ∩ N = P_c ∩ N` and `L_d ∩ N = L_c ∩ N`. Hence an element of `N` which conjugates `X` into `L_d` also conjugates it into `L_c`.
Conversely, if `c` is a cocharacter of `N` and `u ∈ U_c` conjugates `X` into `L_c`, then `u⁻¹ c(t) u c(t)⁻¹ ∈ N`, and its limit as `t → 0` is `u⁻¹`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-! ### Complete reducibility relative to a normal subgroup -/

omit [Algebra.FiniteType k A] in
/-- If `e(t) = z(t) d(t)` and `x` centralises `z`, then `x` has the same orbit maps for `e` and `d`. -/
lemma orbitHom_eq_of_commute {e z d : Cocharacter k (Spec[k] A)}
    (h : ∀ t, cocharEval (k := k) e t = cocharEval (k := k) z t * cocharEval (k := k) d t)
    {x : WithConv (A →ₐ[k] k)} (hx : ∀ t, Commute x (cocharEval (k := k) z t))
    (hzd : ∀ t, Commute (cocharEval (k := k) z t) (cocharEval (k := k) d t)) : orbitHom k k e x = orbitHom k k d x := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_laurentEvalT_eq_zero
  intro t
  have h1 : cocharEval (k := k) e t * x * (cocharEval (k := k) e t)⁻¹ = cocharEval (k := k) d t * x * (cocharEval (k := k) d t)⁻¹ := by
    rw [h, (hzd t).eq, mul_inv_rev]
    calc _ = cocharEval (k := k) d t * (cocharEval (k := k) z t * x) * (cocharEval (k := k) z t)⁻¹ * (cocharEval (k := k) d t)⁻¹ := by group
      _ = _ := by rw [← (hx t).eq]; group
  rw [← convPost_laurentEvalT_orbitHom, ← convPost_laurentEvalT_orbitHom] at h1
  have h2 := congrArg (fun y : WithConv (A →ₐ[k] k) => y.ofConv a) h1
  simp only [convPost_ofConv_apply] at h2
  rw [map_sub, h2, sub_self]

section Normal

variable (K : Ideal A) [K.IsHopfIdeal k]

local notation "pull" => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) K)

/-- **`N`-completely reducible subgroups are `G`-completely reducible** for `N = Spec (A ⧸ K)` a reductive closed subgroup of `G = Spec A` which is
normalised by every cocharacter of `G`, for example a normal subgroup. Here `G` and `N` may be disconnected and `X ≤ N(k)` is any abstract subgroup. -/
theorem isGCompletelyReducible_map_pull_of_cochar_normalises [_root_.IsReduced A] [_root_.IsReduced (A ⧸ K)]
    (hN : IsReductive k (Spec[k] (A ⧸ K)))
    (hc : ∀ (c : Cocharacter k (Spec[k] A)) (t : kˣ), ∀ x ∈ killSubgroup (k := k) K,
      cocharEval (k := k) c t * x * (cocharEval (k := k) c t)⁻¹ ∈ killSubgroup (k := k) K) (X : Subgroup (WithConv ((A ⧸ K) →ₐ[k] k)))
    (hX : IsGCompletelyReducible k (A ⧸ K) (X.map (Spec.mapMulEquiv (R := k) (S := A ⧸ K) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k A ((X.map pull).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  refine isGCompletelyReducible_of_forall_conj fun c hXc => ?_
  obtain ⟨n, e, z, d, hn, he, hz, hd, hed⟩ := exists_centralising_mul_cochar_of_normalises K hN c (hc c)
  have horb : ∀ x ∈ killSubgroup (k := k) K, orbitHom k k e x = orbitHom k k d x := fun x hx =>
    orbitHom_eq_of_commute hed (hz x hx) fun t => (hz _ (hd t) t).symm
  have hXN : ∀ x ∈ X.map pull, x ∈ killSubgroup (k := k) K := by
    rintro _ ⟨x, -, rfl⟩
    exact (mem_killSubgroup_iff _ _).mpr (killsIdeal_kPointsPullHom_mk K x)
  have hpar : ∀ x ∈ killSubgroup (k := k) K, x ∈ parSubgroup k k d ↔ x ∈ parSubgroup k k c := fun x hx => by
    rw [← he.mem_parSubgroup_iff hn, mem_parSubgroup_iff, mem_parSubgroup_iff]
    simp only [← orbitHom_coeff, horb x hx]
  have hlev : ∀ x ∈ killSubgroup (k := k) K, x ∈ leviSubgroup k k d ↔ x ∈ leviSubgroup k k c := fun x hx => by
    rw [← he.leviSubgroup_eq hn, mem_leviSubgroup_iff, mem_leviSubgroup_iff]
    simp only [← orbitHom_coeff, horb x hx]
  obtain ⟨u, huK, hu, huX⟩ := exists_conj_le_leviSubgroup_of_quotient K hN X hX d
    ((cocharFactorsThrough_iff_forall_cocharEval K d).mpr fun t => (mem_killSubgroup_iff _ _).mp (hd t))
    fun x hx => (hpar x (hXN x hx)).mpr (hXc hx)
  have huN : u ∈ killSubgroup (k := k) K := (mem_killSubgroup_iff _ _).mpr huK
  have huP : u ∈ parSubgroup k k c := (hpar u huN).mp
    ((killsIdeal_parabolic_iff k _).mp (killsIdeal_parabolic_of_unipotent d ((killsIdeal_unipotent_iff k _).mpr hu)))
  -- replace `u` by its `U_c`-component
  obtain ⟨l, v, hl, hv, hlv⟩ := exists_levi_mul_unipotent c ((killsIdeal_parabolic_iff k _).mpr (inv_mem huP))
  rw [killsIdeal_levi_iff] at hl
  rw [killsIdeal_unipotent_iff] at hv
  refine ⟨v⁻¹, inv_mem hv, fun x hx => ?_⟩
  have h1 : u⁻¹ * x * u ∈ leviSubgroup k k c :=
    (hlev _ (mul_mem (mul_mem (inv_mem huN) (hXN x hx)) huN)).mp (huX x hx)
  have h2 := mul_mem (mul_mem (inv_mem hl) h1) hl
  have h3 : u = (l * v)⁻¹ := by rw [← hlv, inv_inv]
  rw [h3] at h2
  rwa [show l⁻¹ * ((l * v)⁻¹⁻¹ * x * (l * v)⁻¹) * l = v⁻¹⁻¹ * x * v⁻¹ by group] at h2

omit [Algebra.FiniteType k A] in
/-- **`G`-completely reducible subgroups of a normal subgroup `N` are `N`-completely reducible.** Here `G = Spec A` is reductive and
`N = Spec (A ⧸ K)` is a closed normal subgroup scheme on `k`-points; `X ≤ N(k)` is any abstract subgroup. -/
theorem isGCompletelyReducible_of_map_pull_of_normal (hred : IsReductive k (Spec[k] A))
    (hK : ∀ g : WithConv (A →ₐ[k] k), ∀ n ∈ killSubgroup (k := k) K, g * n * g⁻¹ ∈ killSubgroup (k := k) K)
    (X : Subgroup (WithConv ((A ⧸ K) →ₐ[k] k)))
    (hX : IsGCompletelyReducible k A ((X.map pull).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k (A ⧸ K) (X.map (Spec.mapMulEquiv (R := k) (S := A ⧸ K) (T := k)).toMonoidHom) := by
  refine isGCompletelyReducible_quotient_of_forall_conj_le_leviSubgroup K X fun c hc hXc => ?_
  obtain ⟨u, hu, huX⟩ := exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible hred c hXc hX
  -- `u⁻¹ c(t) u c(t)⁻¹ ∈ N`, and the limit as `t → 0` is `u⁻¹`
  have huK : KillsIdeal k A K u⁻¹ := by
    have key : ∀ y : WithConv (A →ₐ[k] k), KillsIdeal k A (K.map (leftTransAlgHom u⁻¹)) y ↔ KillsIdeal k A K (u⁻¹ * y) := by
      intro y
      have hy : ∀ a, y.ofConv (leftTransAlgHom u⁻¹ a) = (u⁻¹ * y).ofConv a := fun a => AlgHom.congr_fun (comp_leftTransAlgHom y u⁻¹) a
      refine ⟨fun h a ha => by rw [← hy]; exact h _ (Ideal.mem_map_of_mem _ ha), fun h => ?_⟩
      have hle : K.map (leftTransAlgHom u⁻¹) ≤ RingHom.ker y.ofConv.toRingHom := Ideal.map_le_iff_le_comap.mpr fun a ha => by
        rw [Ideal.mem_comap, RingHom.mem_ker]
        exact (hy a).trans (h a ha)
      exact fun a ha => RingHom.mem_ker.mp (hle ha)
    have h1 := BMR.killsIdeal_limit_of_conj c (K.map (leftTransAlgHom u⁻¹)) (g := u) (ℓ := 1)
      (fun a => (((mem_uniSubgroup_iff k k c u).mp hu).2 a).symm) fun t => by
        rw [key]
        have hct : cocharEval (k := k) c t ∈ killSubgroup (k := k) K :=
          (mem_killSubgroup_iff _ _).mpr ((cocharFactorsThrough_iff_forall_cocharEval K c).mp hc t)
        have e : u⁻¹ * (cocharEval (k := k) c t * u * (cocharEval (k := k) c t)⁻¹) =
            (u⁻¹ * cocharEval (k := k) c t * u⁻¹⁻¹) * (cocharEval (k := k) c t)⁻¹ := by group
        rw [e, ← mem_killSubgroup_iff]
        exact mul_mem (hK _ _ hct) (inv_mem hct)
    rwa [key, mul_one] at h1
  refine ⟨u⁻¹, (CommutingCocharacters.killsIdeal_sup_iff _ _ _).mpr ⟨huK, (killsIdeal_unipotent_iff k _).mpr (inv_mem hu)⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa using huX x hx

/-- **Complete reducibility relative to a normal subgroup** (Bate–Martin–Röhrle, *Complete reducibility and commuting subgroups*, J. reine angew.
Math. 621 (2008), Proposition 2.8). Let `G = Spec A` be reductive and `N = Spec (A ⧸ K)` a reduced closed normal subgroup; `G` and `N` may be
disconnected. A subgroup `X ≤ N(k)` is `G`-completely reducible iff it is `N`-completely reducible. -/
theorem isGCompletelyReducible_map_pull_iff_of_normal (hred : IsReductive k (Spec[k] A)) [_root_.IsReduced (A ⧸ K)]
    (hK : ∀ g : WithConv (A →ₐ[k] k), ∀ n ∈ killSubgroup (k := k) K, g * n * g⁻¹ ∈ killSubgroup (k := k) K)
    (X : Subgroup (WithConv ((A ⧸ K) →ₐ[k] k))) :
    IsGCompletelyReducible k A ((X.map pull).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) ↔
      IsGCompletelyReducible k (A ⧸ K) (X.map (Spec.mapMulEquiv (R := k) (S := A ⧸ K) (T := k)).toMonoidHom) := by
  have _ := isReduced_of_isReductive hred
  exact ⟨isGCompletelyReducible_of_map_pull_of_normal K hred hK X,
    isGCompletelyReducible_map_pull_of_cochar_normalises K (isReductive_quotient_of_normal K hred hK) (fun c t => hK _) X⟩

end Normal

variable (k A) in
/-- The named proposition `GCRIffNormalSubgroupCR k A` holds. -/
theorem gcrIffNormalSubgroupCR : GCRIffNormalSubgroupCR k A := fun hred K _ _ hK K' _ =>
  isGCompletelyReducible_map_pull_iff_of_normal K hred hK (killSubgroup (k := k) K')

end GroupScheme
end AlgebraicGeometry
