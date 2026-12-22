import AlgGroups.Structure.SimpleFactors.Projection
import AlgGroups.Structure.Lie.Weights
import AlgGroups.Structure.LeviTorus
import AlgGroups.Structure.SubgroupClass

/-!
# Fixed points and parabolics under the projection to a simple factor

Let `G = Spec A` be connected reductive with maximal torus `T`, `C` a component of `Φ(G, T)`,
`H_C` the simple factor and `M_C = ⟨Z(G)°, U_β : β ∉ C⟩` its complement, so `G(k) = H_C(k) M_C(k)`
and `H_C`, `M_C` commute (`Factors.lean`). For `K ≤ G(k)` let `p_C(φ⁻¹K) = H_C ∩ K M_C`
(`projectionImage`) and `π_C(K) = (H_C ∩ K M_C)°` (`connectedProjection`).

* `Ad_eq_self_of_forall_commute`: an element commuting with every point of `Γ` acts trivially on
  `Lie(closure Γ)`; so `M_C` acts trivially on `Lie(H_C)`.
* `lieFixed_inf_simpleFactorLie_eq_projectionImage`: `Lie(H_C)^K = Lie(H_C)^{p_C(φ⁻¹K)}` for any
  `K`.
* `le_connectedProjection_sup_complementPoints`: for `K` closed and connected,
  `K ≤ π_C(K) M_C`; hence `lieFixed_inf_simpleFactorLie_eq_connectedProjection`:
  `Lie(H_C)^K = Lie(H_C)^{π_C(K)}`. (For disconnected closed `K` only `≤` holds,
  `lieFixed_inf_simpleFactorLie_le_connectedProjection`.)
* `le_parSubgroup_of_projectionImage_le`, `..._of_connectedProjection_le`: for a cocharacter `c`
  with values in `H_C`, `p_C(φ⁻¹K) ≤ P_G(c)` (resp. `π_C(K) ≤ P_G(c)` with `K` connected) implies
  `K ≤ P_G(c)`. `projectionImage_irreducible_of_irreducible` packages this as: if `K` is
  `L`-irreducible for cocharacters valued in a subgroup `L(k)`, then `p_C(φ⁻¹K)` is irreducible for
  cocharacters valued in `L(k) ∩ H_C(k)`.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonObj

namespace AlgebraicGeometry
namespace GroupScheme

section Ad

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- `Ad (g h) = Ad g ∘ Ad h` pointwise. -/
lemma Ad_mul_apply' (g h : WithConv (A →ₐ[k] k)) (D : PointDerivation k A) :
    Ad (g * h) D = Ad g (Ad h D) := by
  ext a
  rw [Ad_apply, Ad_apply, Ad_apply, conjAlgEquiv_mul_eq_trans]
  rfl

/-- If `n` commutes with every point of `Γ`, then `conj_n a - a` vanishes on `Γ`. -/
lemma conjAlgEquiv_sub_mem_vanishingIdeal_of_forall_commute {Γ : Subgroup (WithConv (A →ₐ[k] k))}
    {n : WithConv (A →ₐ[k] k)} (hn : ∀ h ∈ Γ, Commute n h) (a : A) :
    conjAlgEquiv n a - a ∈ vanishingIdeal k A Γ := by
  rw [mem_vanishingIdeal_iff]
  intro h hh
  have h1 := AlgHom.congr_fun (comp_conjAlgEquiv h n) a
  change h.ofConv (conjAlgEquiv n a) = (n * h * n⁻¹).ofConv a at h1
  rw [map_sub, h1, (hn h hh).eq, mul_inv_cancel_right, sub_self]

/-- **An element centralising `Γ` acts trivially on `Lie(closure Γ)`.** -/
theorem Ad_eq_self_of_forall_commute {Γ : Subgroup (WithConv (A →ₐ[k] k))}
    {n : WithConv (A →ₐ[k] k)} (hn : ∀ h ∈ Γ, Commute n h) {D : PointDerivation k A}
    (hD : D ∈ pointDerivationKill (k := k) (vanishingIdeal k A Γ)) : Ad n D = D := by
  ext a
  rw [Ad_apply]
  have h0 := hD _ (conjAlgEquiv_sub_mem_vanishingIdeal_of_forall_commute hn a)
  rw [map_sub, sub_eq_zero] at h0
  exact h0

/-- **Fixed points through a normal subgroup acting trivially.** If `N` is normal, acts trivially
on `V`, and `K' ≤ K ⊔ N`, then `Lie(G)^K ∩ V ≤ Lie(G)^{K'}`. -/
theorem lieFixed_inf_le_of_le_sup {K K' N : Subgroup (WithConv (A →ₐ[k] k))} [N.Normal]
    {V : Submodule k (PointDerivation k A)} (hN : ∀ n ∈ N, ∀ D ∈ V, Ad n D = D)
    (hK' : K' ≤ K ⊔ N) : lieFixed K ⊓ V ≤ lieFixed K' ⊓ V := by
  rintro D ⟨hDK, hDV⟩
  refine ⟨fun g hg => ?_, hDV⟩
  have hg' : g ∈ ((K ⊔ N : Subgroup _) : Set (WithConv (A →ₐ[k] k))) := hK' hg
  rw [Subgroup.mul_normal] at hg'
  obtain ⟨κ, hκ, m, hm, rfl⟩ := Set.mem_mul.mp hg'
  rw [Ad_mul_apply', hN m hm D hDV, hDK κ hκ]

end Ad

section Projection

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)

/-- **`M_C` acts trivially on `Lie(H_C)`.** -/
theorem Ad_eq_self_of_mem_complementPoints (C : GroupRootComponent I hred hT)
    {n : WithConv (A →ₐ[k] k)} (hn : n ∈ complementPoints I hred hT C) {D : PointDerivation k A}
    (hD : D ∈ pointDerivationKill (k := k) (simpleFactorIdeal I hred hT C)) : Ad n D = D :=
  Ad_eq_self_of_forall_commute
    (fun _ hh => (commute_of_mem_simpleFactorPoints_of_mem_complementPoints I hred hT hh hn).symm)
    hD

/-- `K ≤ p_C(φ⁻¹K) ⊔ M_C` for every `K`. -/
theorem le_projectionImage_sup_complementPoints (C : GroupRootComponent I hred hT)
    (K : Subgroup (WithConv (A →ₐ[k] k))) :
    K ≤ projectionImage I hred hT C K ⊔ complementPoints I hred hT C := by
  have hM := complementPoints_normal I hred hT C
  intro g hg
  have hg' : g ∈ ((simpleFactorPoints I hred hT C ⊔ complementPoints I hred hT C : Subgroup _) :
      Set (WithConv (A →ₐ[k] k))) := by
    rw [simpleFactorPoints_sup_complementPoints]; exact Subgroup.mem_top g
  rw [Subgroup.mul_normal] at hg'
  obtain ⟨h, hh, m, hm, rfl⟩ := Set.mem_mul.mp hg'
  refine mul_mem (Subgroup.mem_sup_left ?_) (Subgroup.mem_sup_right hm)
  rw [projectionImage_eq]
  refine ⟨hh, ?_⟩
  have e : h = (h * m) * m⁻¹ := by group
  rw [e]
  exact mul_mem (Subgroup.mem_sup_left hg) (Subgroup.mem_sup_right (inv_mem hm))

/-- `p_C(φ⁻¹K) ≤ K ⊔ M_C`. -/
theorem projectionImage_le_sup_complementPoints (C : GroupRootComponent I hred hT)
    (K : Subgroup (WithConv (A →ₐ[k] k))) :
    projectionImage I hred hT C K ≤ K ⊔ complementPoints I hred hT C := by
  rw [projectionImage_eq]; exact inf_le_right

/-- **Fixed points (closed form)**: `Lie(H_C)^K = Lie(H_C)^{p_C(φ⁻¹K)}` for every
subgroup `K ≤ G(k)`. -/
theorem lieFixed_inf_simpleFactorLie_eq_projectionImage (C : GroupRootComponent I hred hT)
    (K : Subgroup (WithConv (A →ₐ[k] k))) :
    lieFixed K ⊓ pointDerivationKill (k := k) (simpleFactorIdeal I hred hT C) =
      lieFixed (projectionImage I hred hT C K) ⊓
        pointDerivationKill (k := k) (simpleFactorIdeal I hred hT C) := by
  have hM := complementPoints_normal I hred hT C
  have hN : ∀ n ∈ complementPoints I hred hT C,
      ∀ D ∈ pointDerivationKill (k := k) (simpleFactorIdeal I hred hT C), Ad n D = D :=
    fun _ hn _ hD => Ad_eq_self_of_mem_complementPoints I hred hT C hn hD
  exact le_antisymm
    (lieFixed_inf_le_of_le_sup hN (projectionImage_le_sup_complementPoints I hred hT C K))
    (lieFixed_inf_le_of_le_sup hN (le_projectionImage_sup_complementPoints I hred hT C K))

/-- For closed `K`, `Lie(H_C)^K ≤ Lie(H_C)^{π_C(K)}`. -/
theorem lieFixed_inf_simpleFactorLie_le_connectedProjection (C : GroupRootComponent I hred hT)
    {K : Subgroup (WithConv (A →ₐ[k] k))} (hK : IsZariskiClosedPoints K) :
    lieFixed K ⊓ pointDerivationKill (k := k) (simpleFactorIdeal I hred hT C) ≤
      lieFixed (killSubgroup (k := k) (connectedProjection I hred hT C K)) ⊓
        pointDerivationKill (k := k) (simpleFactorIdeal I hred hT C) := by
  rw [lieFixed_inf_simpleFactorLie_eq_projectionImage I hred hT C K]
  rintro D ⟨hD, hDV⟩
  exact ⟨fun g hg => hD g (killSubgroup_connectedProjection_le_projectionImage I hred hT C hK hg),
    hDV⟩

/-- `π_C(K) ⊔ M_C` is Zariski closed. -/
theorem isZariskiClosedPoints_connectedProjection_sup_complementPoints
    (C : GroupRootComponent I hred hT) (K : Subgroup (WithConv (A →ₐ[k] k))) :
    IsZariskiClosedPoints (killSubgroup (k := k) (connectedProjection I hred hT C K) ⊔
      complementPoints I hred hT C) := by
  classical
  let J : Bool → Ideal A := fun b => cond b (connectedProjection I hred hT C K)
    (complementIdeal I hred hT C)
  have : ∀ b, (J b).IsHopfIdeal k := fun b => by
    cases b
    · exact (inferInstance : (complementIdeal I hred hT C).IsHopfIdeal k)
    · exact (inferInstance : (connectedProjection I hred hT C K).IsHopfIdeal k)
  have : ∀ b, IsDomain (A ⧸ J b) := fun b => by
    cases b
    · exact (inferInstance : IsDomain (A ⧸ complementIdeal I hred hT C))
    · exact (inferInstance : IsDomain (A ⧸ connectedProjection I hred hT C K))
  have h := (isDomain_and_isZariskiClosedPoints_closure J
    ((killSubgroup (k := k) (connectedProjection I hred hT C K) : Set (WithConv (A →ₐ[k] k))) ∪
      (complementPoints I hred hT C : Set (WithConv (A →ₐ[k] k)))) (fun g => by
        rw [Set.mem_union, SetLike.mem_coe, SetLike.mem_coe]
        constructor
        · rintro (hg | hg)
          · exact ⟨true, (mem_killSubgroup_iff (connectedProjection I hred hT C K) g).mp hg⟩
          · exact ⟨false, (killsIdeal_complementIdeal_iff I hred hT C g).mpr hg⟩
        · rintro ⟨b, hb⟩
          cases b
          · exact Or.inr ((killsIdeal_complementIdeal_iff I hred hT C g).mp hb)
          · exact Or.inl ((mem_killSubgroup_iff (connectedProjection I hred hT C K) g).mpr hb))).2
  rwa [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq] at h

/-- **Connected subgroups lie in `π_C(K) M_C`.** For `K` closed and connected,
`K ≤ π_C(K) ⊔ M_C`: `π_C(K) M_C ∩ K` is closed of finite index in `K`. -/
theorem le_connectedProjection_sup_complementPoints (C : GroupRootComponent I hred hT)
    {K : Subgroup (WithConv (A →ₐ[k] k))} (hK : IsConnectedClosedPoints K) :
    K ≤ killSubgroup (k := k) (connectedProjection I hred hT C K) ⊔
      complementPoints I hred hT C := by
  classical
  have hM := complementPoints_normal I hred hT C
  set Γ := projectionImage I hred hT C K
  set Γ0 := killSubgroup (k := k) (connectedProjection I hred hT C K)
  set X := Γ0 ⊔ complementPoints I hred hT C
  have hΓ : IsZariskiClosedPoints Γ := isZariskiClosedPoints_projectionImage I hred hT C hK.1
  have hX : IsZariskiClosedPoints X :=
    isZariskiClosedPoints_connectedProjection_sup_complementPoints I hred hT C K
  -- finite cover of `Γ` by cosets of `Γ0`
  have hkΓ : killSubgroup (k := k) (vanishingIdeal k A Γ) = Γ := by
    ext g; rw [mem_killSubgroup_iff]; exact killsIdeal_vanishingIdeal_iff Γ hΓ g
  have hri := relIndex_closureIdentity_ne_zero (k := k) Γ
  rw [hkΓ] at hri
  obtain ⟨S, -, hS⟩ := exists_finset_cover_of_relIndex_ne_zero hri
  -- `Δ = K ⊓ X` and representatives in `K`
  set Δ := K ⊓ X
  let r : WithConv (A →ₐ[k] k) → WithConv (A →ₐ[k] k) := fun s =>
    if h : ∃ κ ∈ K, s⁻¹ * κ ∈ X then h.choose else 1
  have hcov : ∀ g ∈ K, ∃ s ∈ S.image r, s⁻¹ * g ∈ Δ := by
    intro g hg
    have hg' : g ∈ ((Γ ⊔ complementPoints I hred hT C : Subgroup _) :
        Set (WithConv (A →ₐ[k] k))) := le_projectionImage_sup_complementPoints I hred hT C K hg
    rw [Subgroup.mul_normal] at hg'
    obtain ⟨γ, hγ, m, hm, hγm⟩ := Set.mem_mul.mp hg'
    obtain ⟨s, hs, hsγ⟩ := hS γ hγ
    have hsX : s⁻¹ * g ∈ X := by
      rw [← hγm, ← mul_assoc]
      exact mul_mem (Subgroup.mem_sup_left hsγ) (Subgroup.mem_sup_right hm)
    have hex : ∃ κ ∈ K, s⁻¹ * κ ∈ X := ⟨g, hg, hsX⟩
    have hrs : r s = hex.choose := by simp only [r, hex, ↓reduceDIte]
    refine ⟨r s, Finset.mem_image_of_mem r hs, Subgroup.mem_inf.mpr ⟨?_, ?_⟩⟩
    · have hr : r s ∈ K := by rw [hrs]; exact hex.choose_spec.1
      exact mul_mem (inv_mem hr) hg
    · have hr : s⁻¹ * r s ∈ X := by rw [hrs]; exact hex.choose_spec.2
      have e : (r s)⁻¹ * g = (s⁻¹ * r s)⁻¹ * (s⁻¹ * g) := by group
      rw [e]
      exact mul_mem (inv_mem hr) hsX
  have heq := closureIdentityIdeal_eq_of_finset_cover (k := k) (inf_le_left : Δ ≤ K) _ hcov
  have hΔ : IsZariskiClosedPoints Δ := fun x hx =>
    ⟨hK.1 x fun a ha => hx a ((mem_vanishingIdeal_iff k A _ a).mpr fun g hg =>
        (mem_vanishingIdeal_iff k A K a).mp ha g hg.1),
      hX x fun a ha => hx a ((mem_vanishingIdeal_iff k A _ a).mpr fun g hg =>
        (mem_vanishingIdeal_iff k A X a).mp ha g hg.2)⟩
  intro g hg
  have := hK.2
  have hle : closureIdentityIdeal K ≤ vanishingIdeal k A K :=
    closureIdentityIdeal_le K _ le_rfl (killsIdeal_vanishingIdeal_of_mem (one_mem K))
  have hgk : g ∈ killSubgroup (k := k) (closureIdentityIdeal Δ) := by
    rw [mem_killSubgroup_iff]
    intro a ha
    rw [← heq] at ha
    exact (killsIdeal_vanishingIdeal_of_mem hg) a (hle ha)
  exact (mem_of_mem_killSubgroup_closureIdentityIdeal hΔ hgk).2

/-- **Fixed points (connected form)**: for `K` closed and connected,
`Lie(H_C)^K = Lie(H_C)^{π_C(K)}`. -/
theorem lieFixed_inf_simpleFactorLie_eq_connectedProjection (C : GroupRootComponent I hred hT)
    {K : Subgroup (WithConv (A →ₐ[k] k))} (hK : IsConnectedClosedPoints K) :
    lieFixed K ⊓ pointDerivationKill (k := k) (simpleFactorIdeal I hred hT C) =
      lieFixed (killSubgroup (k := k) (connectedProjection I hred hT C K)) ⊓
        pointDerivationKill (k := k) (simpleFactorIdeal I hred hT C) := by
  have hM := complementPoints_normal I hred hT C
  refine le_antisymm (lieFixed_inf_simpleFactorLie_le_connectedProjection I hred hT C hK.1) ?_
  exact lieFixed_inf_le_of_le_sup (fun _ hn _ hD => Ad_eq_self_of_mem_complementPoints I hred hT C hn hD)
    (le_connectedProjection_sup_complementPoints I hred hT C hK)

/-- `M_C ≤ L_G(c)` for a cocharacter `c` with values in `H_C`. -/
theorem complementPoints_le_leviSubgroup (C : GroupRootComponent I hred hT)
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (hc : ∀ lam : kˣ, cocharEval (k := k) c lam ∈ simpleFactorPoints I hred hT C) :
    complementPoints I hred hT C ≤ leviSubgroup k k c := fun m hm =>
  (killsIdeal_levi_iff k m).mp ((killsIdeal_dynamicLeviIdeal_iff_commute c m).mpr fun lam =>
    commute_of_mem_simpleFactorPoints_of_mem_complementPoints I hred hT (hc lam) hm)

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
/-- `L_G(c)(k) ≤ P_G(c)(k)`. -/
lemma leviSubgroup_le_parSubgroup_kPoints (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    leviSubgroup k k c ≤ parSubgroup k k c :=
  fun g hg => (mem_parSubgroup_iff k k c g).mpr fun a n hn =>
    (mem_leviSubgroup_iff k k c g).mp hg a n hn.ne

/-- **Parabolic subgroups**: for a cocharacter `c` with values in `H_C`,
`p_C(φ⁻¹K) ≤ P_G(c)` implies `K ≤ P_G(c)`. -/
theorem le_parSubgroup_of_projectionImage_le (C : GroupRootComponent I hred hT)
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (hc : ∀ lam : kˣ, cocharEval (k := k) c lam ∈ simpleFactorPoints I hred hT C)
    {K : Subgroup (WithConv (A →ₐ[k] k))} (h : projectionImage I hred hT C K ≤ parSubgroup k k c) :
    K ≤ parSubgroup k k c :=
  (le_projectionImage_sup_complementPoints I hred hT C K).trans (sup_le h
    ((complementPoints_le_leviSubgroup I hred hT C hc).trans (leviSubgroup_le_parSubgroup_kPoints c)))

/-- **Parabolic subgroups (connected form)**: for `K` closed connected and `c` with values in
`H_C`, `π_C(K) ≤ P_G(c)` implies `K ≤ P_G(c)`. -/
theorem le_parSubgroup_of_connectedProjection_le (C : GroupRootComponent I hred hT)
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (hc : ∀ lam : kˣ, cocharEval (k := k) c lam ∈ simpleFactorPoints I hred hT C)
    {K : Subgroup (WithConv (A →ₐ[k] k))} (hK : IsConnectedClosedPoints K)
    (h : killSubgroup (k := k) (connectedProjection I hred hT C K) ≤ parSubgroup k k c) :
    K ≤ parSubgroup k k c :=
  (le_connectedProjection_sup_complementPoints I hred hT C hK).trans (sup_le h
    ((complementPoints_le_leviSubgroup I hred hT C hc).trans (leviSubgroup_le_parSubgroup_kPoints c)))

/-- **Irreducibility**: if `K` is irreducible for cocharacters valued in `L(k)` (every
`P_G(c) ⊇ K` with `c` valued in `L` contains `L`), then `p_C(φ⁻¹K)` is irreducible for
cocharacters valued in `L(k) ∩ H_C(k)`. -/
theorem projectionImage_irreducible_of_irreducible (C : GroupRootComponent I hred hT)
    {K L : Subgroup (WithConv (A →ₐ[k] k))}
    (hirr : ∀ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
      (∀ lam : kˣ, cocharEval (k := k) c lam ∈ L) → K ≤ parSubgroup k k c → L ≤ parSubgroup k k c)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hcL : ∀ lam : kˣ, cocharEval (k := k) c lam ∈ L)
    (hcC : ∀ lam : kˣ, cocharEval (k := k) c lam ∈ simpleFactorPoints I hred hT C)
    (h : projectionImage I hred hT C K ≤ parSubgroup k k c) : L ≤ parSubgroup k k c :=
  hirr c hcL (le_parSubgroup_of_projectionImage_le I hred hT C hcC h)

/-- **Irreducibility (connected form)**: as
`projectionImage_irreducible_of_irreducible`, for `K` closed connected and `π_C(K)`. -/
theorem connectedProjection_irreducible_of_irreducible (C : GroupRootComponent I hred hT)
    {K L : Subgroup (WithConv (A →ₐ[k] k))} (hK : IsConnectedClosedPoints K)
    (hirr : ∀ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
      (∀ lam : kˣ, cocharEval (k := k) c lam ∈ L) → K ≤ parSubgroup k k c → L ≤ parSubgroup k k c)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hcL : ∀ lam : kˣ, cocharEval (k := k) c lam ∈ L)
    (hcC : ∀ lam : kˣ, cocharEval (k := k) c lam ∈ simpleFactorPoints I hred hT C)
    (h : killSubgroup (k := k) (connectedProjection I hred hT C K) ≤ parSubgroup k k c) :
    L ≤ parSubgroup k k c :=
  hirr c hcL (le_parSubgroup_of_connectedProjection_le I hred hT C hcC hK h)

end Projection

end GroupScheme
end AlgebraicGeometry
