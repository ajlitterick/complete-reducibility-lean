import CompleteReducibility.ReductivePair
import AlgGroups.Structure.CentralizerContraction
import AlgGroups.Structure.CocharImage
import AlgGroups.Structure.Kempf.CentralizerMaxTorus

/-!
# Complete reducibility of `XY` for `Y` in a subgroup between `C_G(X)°` and `N_G(X)`

Let `G = Spec A` be reductive over an algebraically closed field `k`, let `X ≤ G(k)` be
`G`-completely reducible, and let `M = Spec (A ⧸ I_M)` be a closed subgroup with
`C_G(X)° ≤ M ≤ N_G(X)`. For `Y ≤ M(k)`:

* if `M` is reductive and `Y` is `M`-completely reducible, then `XY` is `G`-completely reducible
  (`isGCompletelyReducible_sup_of_normalizer`);
* if `M ≤ C_G(X)` and `XY` is `G`-completely reducible, then `Y` is `M`-completely reducible
  (`isGCompletelyReducible_of_sup_of_le_centralizer`; here neither `X` `G`-cr nor `M` reductive
  is needed).

Compare Bate–Martin–Röhrle, *Complete reducibility and
commuting subgroups*, J. reine angew. Math. 621 (2008), Proposition 3.9, and Bate–Martin–Röhrle–
Tange, *Complete reducibility and separability*, Trans. Amer. Math. Soc. 362 (2010),
Proposition 6.1(b),(c).

## Encoding

`Y` is a subgroup of `M(k) = WithConv ((A ⧸ I_M) →ₐ[k] k)`, and `pull : M(k) → G(k)` is the
inclusion. "`Y` is `M`-cr" is `G`-complete reducibility in the group `Spec (A ⧸ I_M)` itself
(not the relative notion). `XY` is `X ⊔ pull Y`. "`C_G(X)° ≤ M`" is
`I_M ≤ centralizerIdentityIdeal X`; "`M ≤ N_G(X)`" and "`M ≤ C_G(X)`" are stated on `k`-points.

## Proof

Forward: given `XY ≤ P_λ`, choose `u ∈ U_λ(k)` with `u X u⁻¹ ≤ L_λ` and put `μ = u⁻¹ λ u`, so
`X ≤ L_μ` and `P_μ = P_λ`. Then `μ` centralises `X`, so factors through `C_G(X)° ≤ M`
(`cocharFactorsThrough_of_forall_isDomain`); some `v ∈ U_μ(M)` takes `Y` into `L_μ(M)`, and `v`
normalises `X`, so `uv ∈ U_λ(k)` takes `XY` into `L_λ`.

Converse: for `λ ∈ Y(M)` with `Y ≤ P_λ(M)` we have `X ≤ L_λ`, and `u ∈ U_λ(k)` takes `XY` into
`L_λ`. Then `u x u⁻¹ x⁻¹ ∈ L_λ ∩ U_λ = 1`, so `u` centralises `X` and is contracted to `1` inside
`C_G(X)`, hence `u ∈ C_G(X)° ≤ M` (`killsIdeal_centralizerIdentityIdeal_of_mem_uniSubgroup`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

section Helpers

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

private lemma killsIdeal_comap_conjAlgEquiv_iff (g x : WithConv (A →ₐ[k] k)) (I : Ideal A) :
    KillsIdeal k A (I.comap (conjAlgEquiv g).toRingHom) x ↔ KillsIdeal k A I (g⁻¹ * x * g) := by
  constructor
  · intro h b hb
    have h' := h (conjAlgEquiv g⁻¹ b) (by
      change conjAlgEquiv g (conjAlgEquiv g⁻¹ b) ∈ I
      rwa [conjAlgEquiv_conjAlgEquiv_inv])
    rwa [ofConv_conjAlgEquiv_apply, inv_inv] at h'
  · intro h a ha
    have h' : (g⁻¹ * x * g).ofConv (conjAlgEquiv g a) = 0 := h _ ha
    rw [ofConv_conjAlgEquiv_apply] at h'
    have he : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
    rwa [he] at h'

private lemma mem_parSubgroup_cocharConj_iff (g x : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    x ∈ parSubgroup k k (cocharConj g c) ↔ g⁻¹ * x * g ∈ parSubgroup k k c := by
  rw [← killsIdeal_parabolic_iff, dynamicParabolicIdeal_cocharConj',
    killsIdeal_comap_conjAlgEquiv_iff, killsIdeal_parabolic_iff]

private lemma mem_leviSubgroup_cocharConj_iff (g x : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    x ∈ leviSubgroup k k (cocharConj g c) ↔ g⁻¹ * x * g ∈ leviSubgroup k k c := by
  rw [← killsIdeal_levi_iff, dynamicLeviIdeal_cocharConj', killsIdeal_comap_conjAlgEquiv_iff,
    killsIdeal_levi_iff]

private lemma mem_uniSubgroup_cocharConj_iff (g x : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    x ∈ uniSubgroup k k (cocharConj g c) ↔ g⁻¹ * x * g ∈ uniSubgroup k k c := by
  rw [← killsIdeal_unipotent_iff, dynamicUnipotentIdeal_cocharConj,
    killsIdeal_comap_conjAlgEquiv_iff, killsIdeal_unipotent_iff]

private lemma uniSubgroup_le_parSubgroup' (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    uniSubgroup k k c ≤ parSubgroup k k c :=
  fun g hg => (mem_parSubgroup_iff k k c g).mpr ((mem_uniSubgroup_iff k k c g).mp hg).1

private lemma leviSubgroup_le_parSubgroup' (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    leviSubgroup k k c ≤ parSubgroup k k c :=
  fun g hg => (mem_parSubgroup_iff k k c g).mpr fun a n hn =>
    (mem_leviSubgroup_iff k k c g).mp hg a n hn.ne

variable (I_M : Ideal A) [I_M.IsHopfIdeal k]

local notation "pull" => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I_M)

private lemma mem_parSubgroup_cocharRestrict_iff (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I_M c) (y : WithConv ((A ⧸ I_M) →ₐ[k] k)) :
    y ∈ parSubgroup k k (cocharRestrict I_M c hc) ↔ pull y ∈ parSubgroup k k c := by
  rw [← killsIdeal_parabolic_iff, ← map_mk_dynamicParabolicIdeal (J := I_M) c hc,
    killsIdeal_map_mk_iff_pull, killsIdeal_parabolic_iff]

private lemma mem_leviSubgroup_cocharRestrict_iff (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I_M c) (y : WithConv ((A ⧸ I_M) →ₐ[k] k)) :
    y ∈ leviSubgroup k k (cocharRestrict I_M c hc) ↔ pull y ∈ leviSubgroup k k c := by
  rw [← killsIdeal_levi_iff, ← map_mk_dynamicLeviIdeal (J := I_M) c hc,
    killsIdeal_map_mk_iff_pull, killsIdeal_levi_iff]

private lemma mem_uniSubgroup_cocharRestrict_iff (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I_M c) (y : WithConv ((A ⧸ I_M) →ₐ[k] k)) :
    y ∈ uniSubgroup k k (cocharRestrict I_M c hc) ↔ pull y ∈ uniSubgroup k k c := by
  rw [← killsIdeal_unipotent_iff, ← map_mk_dynamicUnipotentIdeal (J := I_M) c hc,
    killsIdeal_map_mk_iff_pull, killsIdeal_unipotent_iff]

end Helpers

section Main

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] (I_M : Ideal A) [I_M.IsHopfIdeal k]

local notation "pull" => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I_M)

/-- **`XY` is `G`-cr for `Y` an `M`-cr subgroup of `C_G(X)° ≤ M ≤ N_G(X)`** (compare Bate–Martin–Röhrle 2008, Proposition 3.9). Let `G = Spec A` be reductive, let
`X ≤ G(k)` be `G`-completely reducible, and let `M = Spec (A ⧸ I_M)` be a reductive closed
subgroup containing `C_G(X)°` whose `k`-points normalise `X`. If `Y ≤ M(k)` is `M`-completely
reducible, then `X ⊔ Y` is `G`-completely reducible. -/
theorem isGCompletelyReducible_sup_of_normalizer
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hM : IsReductive k ((Spec ↧(A ⧸ I_M)).asOver (Spec ↧k)))
    (X : Subgroup (WithConv (A →ₐ[k] k)))
    (hX : IsGCompletelyReducible k A
      (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    (hCM : I_M ≤ centralizerIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k))))
    (hMN : ∀ m : WithConv ((A ⧸ I_M) →ₐ[k] k), ∀ x ∈ X, pull m * x * (pull m)⁻¹ ∈ X)
    (Y : Subgroup (WithConv ((A ⧸ I_M) →ₐ[k] k)))
    (hY : IsGCompletelyReducible k (A ⧸ I_M)
      (Y.map (Spec.mapMulEquiv (R := k) (S := A ⧸ I_M) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k A
      ((X ⊔ Y.map pull).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  apply isGCompletelyReducible_of_forall_conj_le_leviSubgroup
  intro c hZP
  have hXP : X ≤ parSubgroup k k c := le_sup_left.trans hZP
  have hYP : Y.map pull ≤ parSubgroup k k c := le_sup_right.trans hZP
  obtain ⟨u, hu, hux⟩ := exists_uniSubgroup_conj_eq_limitMapPoints c hred hXP hX
  have huP : u ∈ parSubgroup k k c := uniSubgroup_le_parSubgroup' c hu
  -- `d = u⁻¹ λ u` has `X ≤ L_d`
  set d := cocharConj u⁻¹ c with hddef
  have hXL : X ≤ leviSubgroup k k d := fun x hx => by
    rw [mem_leviSubgroup_cocharConj_iff, inv_inv, ← hux x hx]
    exact limitMapPoints_mem_leviSubgroup c _
  -- so `d` factors through `C_G(X)° ≤ M`
  have hd : CocharFactorsThrough I_M d := by
    have h := cocharFactorsThrough_of_forall_isDomain X d
      (commute_cocharEval_of_le_leviSubgroup hXL) _
      (centralizerIdentityIdeal_le_of_centralizerPtsIdeal_le X)
    exact fun a ha => h a (hCM ha)
  set dM := cocharRestrict I_M d hd
  -- `Y ≤ P_d(M)`, as `P_d = u⁻¹ P_λ u = P_λ`
  have hYPM : Y ≤ parSubgroup k k dM := fun y hy => by
    rw [mem_parSubgroup_cocharRestrict_iff, mem_parSubgroup_cocharConj_iff, inv_inv]
    exact mul_mem (mul_mem huP (hYP ⟨y, hy, rfl⟩)) (inv_mem huP)
  obtain ⟨v, hv, hvy⟩ := exists_uniSubgroup_conj_eq_limitMapPoints dM hM hYPM hY
  have hwU : pull v ∈ uniSubgroup k k d :=
    (mem_uniSubgroup_cocharRestrict_iff I_M d hd v).1 hv
  -- `v` takes `XY` into `L_d`
  have hwZ : ∀ z ∈ X ⊔ Y.map pull, pull v * z * (pull v)⁻¹ ∈ leviSubgroup k k d := by
    intro z hz
    have hle : conjSubgroup (pull v) (X ⊔ Y.map pull) ≤ leviSubgroup k k d := by
      rw [conjSubgroup, Subgroup.map_sup]
      refine sup_le ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact hXL (hMN v x hx)
      · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        have h := limitMapPoints_mem_leviSubgroup dM ⟨y, hYPM hy⟩
        rw [hvy y hy, mem_leviSubgroup_cocharRestrict_iff, map_mul, map_mul, map_inv] at h
        simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using h
    have h := hle ⟨z, hz, rfl⟩
    simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using h
  refine ⟨u * pull v, ?_, ?_⟩
  · have h1 : u * pull v * u⁻¹ ∈ uniSubgroup k k c := by
      have h := (mem_uniSubgroup_cocharConj_iff u⁻¹ (pull v) c).1 hwU
      rwa [inv_inv] at h
    have he : u * pull v = (u * pull v * u⁻¹) * u := by group
    rw [he]
    exact mul_mem h1 hu
  · rintro _ ⟨z, hz, rfl⟩
    have h := hwZ z hz
    rw [mem_leviSubgroup_cocharConj_iff, inv_inv] at h
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    have he : u * pull v * z * (u * pull v)⁻¹ = u * (pull v * z * (pull v)⁻¹) * u⁻¹ := by group
    rw [he]
    exact h

/-- **`Y` is `M`-cr if `XY` is `G`-cr, for `C_G(X)° ≤ M ≤ C_G(X)`** (compare Bate–Martin–Röhrle 2008, Proposition 3.9). Let `G = Spec A` be reductive, `X ≤ G(k)`, and
`M = Spec (A ⧸ I_M)` a closed subgroup containing `C_G(X)°` whose `k`-points centralise `X`. If
`Y ≤ M(k)` and `X ⊔ Y` is `G`-completely reducible, then `Y` is `M`-completely reducible. Neither
`X` `G`-cr nor `M` reductive is needed. -/
theorem isGCompletelyReducible_of_sup_of_le_centralizer
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (X : Subgroup (WithConv (A →ₐ[k] k)))
    (hCM : I_M ≤ centralizerIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k))))
    (hMC : ∀ m : WithConv ((A ⧸ I_M) →ₐ[k] k), ∀ x ∈ X, Commute (pull m) x)
    (Y : Subgroup (WithConv ((A ⧸ I_M) →ₐ[k] k)))
    (hXY : IsGCompletelyReducible k A
      ((X ⊔ Y.map pull).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k (A ⧸ I_M)
      (Y.map (Spec.mapMulEquiv (R := k) (S := A ⧸ I_M) (T := k)).toMonoidHom) := by
  apply isGCompletelyReducible_quotient_of_forall_conj_le_leviSubgroup I_M Y
  intro c hc hYP
  -- `λ(t) ∈ M(k)` centralises `X`
  have hcX : ∀ lam : kˣ,
      cocharEval (k := k) c lam ∈ Subgroup.centralizer (X : Set (WithConv (A →ₐ[k] k))) :=
    fun lam => by
      rw [← kPointsPullHom_cocharEval_cocharRestrict I_M c hc lam]
      exact Subgroup.mem_centralizer_iff.2 fun x hx => (hMC _ x hx).symm.eq
  have hXL : X ≤ leviSubgroup k k c := fun x hx => by
    rw [← killsIdeal_levi_iff, killsIdeal_dynamicLeviIdeal_iff_commute]
    exact fun lam => ((Subgroup.mem_centralizer_iff.1 (hcX lam)) x hx).symm
  have hZP : X ⊔ Y.map pull ≤ parSubgroup k k c :=
    sup_le (hXL.trans (leviSubgroup_le_parSubgroup' c)) hYP
  obtain ⟨u, hu, hz⟩ := exists_uniSubgroup_conj_eq_limitMapPoints c hred hZP hXY
  have hconj : ∀ z ∈ X ⊔ Y.map pull, u * z * u⁻¹ ∈ leviSubgroup k k c := fun z hz' => by
    rw [← hz z hz']
    exact limitMapPoints_mem_leviSubgroup c _
  -- `u` centralises `X`: `u x u⁻¹ x⁻¹ ∈ L_λ ∩ U_λ = 1`
  have huX : u ∈ Subgroup.centralizer (X : Set (WithConv (A →ₐ[k] k))) := by
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    have hl : u * x * u⁻¹ * x⁻¹ ∈ leviSubgroup k k c :=
      mul_mem (hconj x (le_sup_left (a := X) hx)) (inv_mem (hXL hx))
    have hu' : u * x * u⁻¹ * x⁻¹ ∈ uniSubgroup k k c := by
      have he : u * x * u⁻¹ * x⁻¹ = u * (x * u⁻¹ * x⁻¹) := by group
      rw [he]
      exact mul_mem hu (conj_mem_uniSubgroup_of_mem_leviSubgroup (hXL hx) (inv_mem hu))
    have h1 := eq_one_of_mem_leviSubgroup_inf_uniSubgroup hl hu'
    have h2 : u * x * u⁻¹ = x := mul_inv_eq_one.1 h1
    calc x * u = u * x * u⁻¹ * u := by rw [h2]
      _ = u * x := by group
  -- so `u ∈ C_G(X)° ≤ M`
  have hkill := killsIdeal_centralizerIdentityIdeal_of_mem_uniSubgroup
    (X : Set (WithConv (A →ₐ[k] k))) c hcX hu huX
  refine ⟨u, (killsIdeal_sup_iff _ _ _).2 ⟨fun a ha => hkill a (hCM ha),
    (killsIdeal_unipotent_iff k u).2 hu⟩, ?_⟩
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact hconj _ (le_sup_right (b := Y.map pull) ⟨y, hy, rfl⟩)

/-- **Both directions, for `C_G(X)° ≤ M ≤ C_G(X)`**: for `G` and `M`
reductive and `X` `G`-completely reducible, `Y ≤ M(k)` is `M`-completely reducible iff `X ⊔ Y` is
`G`-completely reducible. -/
theorem isGCompletelyReducible_sup_iff_of_le_centralizer
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hM : IsReductive k ((Spec ↧(A ⧸ I_M)).asOver (Spec ↧k)))
    (X : Subgroup (WithConv (A →ₐ[k] k)))
    (hX : IsGCompletelyReducible k A
      (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    (hCM : I_M ≤ centralizerIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k))))
    (hMC : ∀ m : WithConv ((A ⧸ I_M) →ₐ[k] k), ∀ x ∈ X, Commute (pull m) x)
    (Y : Subgroup (WithConv ((A ⧸ I_M) →ₐ[k] k))) :
    IsGCompletelyReducible k A
        ((X ⊔ Y.map pull).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) ↔
      IsGCompletelyReducible k (A ⧸ I_M)
        (Y.map (Spec.mapMulEquiv (R := k) (S := A ⧸ I_M) (T := k)).toMonoidHom) :=
  ⟨isGCompletelyReducible_of_sup_of_le_centralizer I_M hred X hCM hMC Y,
    isGCompletelyReducible_sup_of_normalizer I_M hred hM X hX hCM
      (fun m x hx => by rw [(hMC m x hx).eq, mul_inv_cancel_right]; exact hx) Y⟩

end Main

end GroupScheme

end AlgebraicGeometry
