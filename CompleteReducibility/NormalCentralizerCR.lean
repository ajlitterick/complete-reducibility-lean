import CompleteReducibility.LinearlyReductiveSubgroupCR
import CompleteReducibility.LinearlyReductiveExtension
import CompleteReducibility.NormalSubgroupRelative

/-!
# Centralisers of linearly reductive groups in a normal subgroup

Let `G = Spec A` be a reductive group over `k = k̄`, possibly disconnected, let `N = Spec (A ⧸ K)` be a closed normal subgroup and `f : S → G` a homomorphism
from an affine algebraic group whose rational modules are completely reducible. Let `H = C_N(S)°`.

* `mem_killSubgroup_of_mem_uniSubgroup`: `U_c ≤ N` for a cocharacter `c` of a normal subgroup `N`.
* `mem_closureIdentityIdeal_of_mem_uniSubgroup`: if `c` is a cocharacter of a closed subgroup `Γ`, then `U_c ∩ Γ ≤ Γ°`.
* `exists_uniSubgroup_commute_conj_le_leviSubgroup`: if `f(S) ≤ P_c` centralises `X ≤ L_c` then some `r ∈ U_c` which centralises `X` conjugates `f(S)` into `L_c`.
* `exists_conj_le_leviSubgroup_of_cochar_normalizes`: conjugacy into `L_c` for a cocharacter `c` which normalises a reductive subgroup.
* `isReductive_normalCentralizer`: `H` is reductive.
* `isGCompletelyReducible_normalCentralizer_iff`: a subgroup of `H` is `H`-completely reducible iff it is `G`-completely reducible.

This is the main step for M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161 (2005), Corollary 3.21. The proof
uses the vanishing of `H¹(S, U_c)` and the optimal parabolic subgroups of Kempf.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

attribute [local instance] finiteType_quotient

open LinearlyReductiveExtension

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

omit [Algebra.FiniteType k A] in
/-- If `c` is a cocharacter of a closed normal subgroup `N` then `U_c ≤ N`. -/
theorem mem_killSubgroup_of_mem_uniSubgroup (K : Ideal A) [K.IsHopfIdeal k]
    (hK : ∀ g : WithConv (A →ₐ[k] k), ∀ n ∈ killSubgroup (k := k) K, g * n * g⁻¹ ∈ killSubgroup (k := k) K)
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hc : ∀ t, cocharEval (k := k) c t ∈ killSubgroup (k := k) K)
    {u : WithConv (A →ₐ[k] k)} (hu : u ∈ uniSubgroup k k c) : u ∈ killSubgroup (k := k) K := by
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
      have e : u⁻¹ * (cocharEval (k := k) c t * u * (cocharEval (k := k) c t)⁻¹) =
          (u⁻¹ * cocharEval (k := k) c t * u⁻¹⁻¹) * (cocharEval (k := k) c t)⁻¹ := by group
      rw [e, ← mem_killSubgroup_iff]
      exact mul_mem (hK _ _ (hc t)) (inv_mem (hc t))
  rw [key, mul_one, ← mem_killSubgroup_iff] at h1
  exact inv_mem_iff.1 h1

/-- If `c` is a cocharacter of a closed subgroup `Γ` then `U_c ∩ Γ ≤ Γ°`: the closure of an orbit of `c` is connected and contains `1`. -/
theorem mem_closureIdentityIdeal_of_mem_uniSubgroup {Γ : Subgroup (WithConv (A →ₐ[k] k))} {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (hc : ∀ t, cocharEval (k := k) c t ∈ Γ) {u : WithConv (A →ₐ[k] k)} (hu : u ∈ uniSubgroup k k c) (huΓ : u ∈ Γ) :
    u ∈ killSubgroup (k := k) (closureIdentityIdeal Γ) := by
  set φ : A →ₐ[k] GmHopf k := (orbitHom k k c u).ofConv
  set P : Ideal A := RingHom.ker φ.toRingHom
  have _ : IsDomain (GmHopf k) := inferInstance
  have hP : P.IsPrime := RingHom.ker_isPrime _
  have hev : ∀ (lam : kˣ) (a : A), laurentEvalT (k := k) k lam (φ a) =
      (cocharEval (k := k) c lam * u * (cocharEval (k := k) c lam)⁻¹).ofConv a := fun lam a => by
    rw [← convPost_laurentEvalT_orbitHom c lam u, convPost_ofConv_apply]
  have hIP : vanishingIdeal k A Γ ≤ P := by
    intro a ha
    change φ a = 0
    refine eq_zero_of_forall_laurentEvalT_eq_zero _ fun lam => ?_
    rw [hev]
    exact (mem_vanishingIdeal_iff k A _ a).1 ha _ (mul_mem (mul_mem (hc lam) huΓ) (inv_mem (hc lam)))
  have h1 : KillsIdeal k A P (1 : WithConv (A →ₐ[k] k)) := by
    intro a ha
    have ha' : φ a = 0 := ha
    have h0 := orbitHom_coeff k k c u a 0
    rw [ha', ((mem_uniSubgroup_iff k k c u).mp hu).2 a] at h0
    exact h0.symm
  rw [mem_killSubgroup_iff]
  intro a ha
  have ha' : φ a = 0 := closureIdentityIdeal_le Γ P hIP h1 ha
  have h := hev 1 a
  rw [ha', map_zero, cocharEval_one, inv_one, one_mul, mul_one] at h
  exact h.symm

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- Centralisers are Zariski closed. -/
lemma isZariskiClosedPoints_centralizer_set (S : Set (WithConv (A →ₐ[k] k))) : IsZariskiClosedPoints (Subgroup.centralizer S) := fun x hx =>
  (killsIdeal_centralizerSetIdeal_kPoints_iff k A S x).1 fun a ha => hx a ((mem_vanishingIdeal_iff k A _ a).2 fun g hg =>
    (killsIdeal_centralizerSetIdeal_kPoints_iff k A S g).2 hg a ha)

/-- **Relative vanishing of `H¹(S, U_c)`.** Let `f(S) ≤ P_c` centralise `X ≤ L_c`. Then `r f(S) r⁻¹ ≤ L_c` for some `r ∈ U_c` which centralises `X`. -/
theorem exists_uniSubgroup_commute_conj_le_leviSubgroup {C : Type u} [CommRing C] [HopfAlgebra k C] [Algebra.FiniteType k C] [_root_.IsReduced C]
    (hC : HasComplements (k := k) C) (f : A →ₐc[k] C) {X : Subgroup (WithConv (A →ₐ[k] k))} (hX : ∀ s, kPointsPullHom (k := k) f s ∈ Subgroup.centralizer (X : Set _))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hXc : X ≤ leviSubgroup k k c) (hP : ∀ s, kPointsPullHom (k := k) f s ∈ parSubgroup k k c) :
    ∃ r ∈ uniSubgroup k k c, r ∈ Subgroup.centralizer (X : Set _) ∧ ∀ s, r * kPointsPullHom (k := k) f s * r⁻¹ ∈ leviSubgroup k k c := by
  set J := vanishingIdeal k A (Subgroup.centralizer (X : Set (WithConv (A →ₐ[k] k)))) with hJ
  let p : A →ₐc[k] (A ⧸ J) := Bialgebra.Quotient.mkBialgHom (R := k) J
  have hp : Function.Surjective p := Ideal.Quotient.mk_surjective
  have hmem : ∀ x : WithConv (A →ₐ[k] k), x ∈ Subgroup.centralizer (X : Set _) → KillsIdeal k A J x := fun x hx a ha => (mem_vanishingIdeal_iff k A _ a).1 ha x hx
  let g : (A ⧸ J) →ₐc[k] C := quotLiftBialgHom J f fun a ha => eq_zero_of_forall_ofConv_of_isReduced fun s => hmem _ (hX s) a ha
  have hg : ∀ s, kPointsPullHom (k := k) p (kPointsPullHom (k := k) g s) = kPointsPullHom (k := k) f s := fun s => rfl
  have hcJ : CocharFactorsThrough J c := (cocharFactorsThrough_iff_forall_cocharEval J c).2 fun t => hmem _ (Subgroup.mem_centralizer_iff.2 fun x hx =>
    ((mem_leviSubgroup_iff_commute c x).1 (hXc hx) t).symm)
  set d := cocharRestrict J c hcJ with hd
  have hdc : cocharPush p d = c := by
    apply Cocharacter.ext k
    rw [← mapMulEquiv_cocharAlg k c, ← mapMulEquiv_cocharAlg k, cocharAlg_map]
    congr 2
    exact AlgHom.ext fun a => cocharAlg_cocharRestrict J c hcJ a
  obtain ⟨r, hr, hr'⟩ := exists_uniSubgroup_conj_eq_limitMapPoints_of_hasComplements hC g d fun s => by
    rw [← kPointsPullHom_mem_parSubgroup_cocharPush_iff p hp d, hdc, hg]; exact hP s
  refine ⟨kPointsPullHom (k := k) p r, ?_, isZariskiClosedPoints_centralizer_set _ _ (killsIdeal_kPointsPullHom_mk J r), fun s => ?_⟩
  · have := kPointsPullHom_mem_uniSubgroup_cocharPush p d hr
    rwa [hdc] at this
  · have h1 : r * kPointsPullHom (k := k) g s * r⁻¹ ∈ leviSubgroup k k d := by rw [hr' s]; exact limitMapPoints_mem_leviSubgroup d _
    have h2 := kPointsPullHom_mem_leviSubgroup_cocharPush p d h1
    rwa [hdc, map_mul, map_mul, map_inv, hg] at h2

omit [Algebra.FiniteType k A] in
/-- If `e(t) = z(t) d(t)` and `x` centralises `z`, then `x` has the same orbit maps for `e` and `d`. -/
private lemma orbitHom_eq_of_commute' {e z d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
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

/-- Let `N = Spec (A ⧸ K)` be reductive and normalised by the cocharacter `c` of `G`. If `X ≤ N` is `N`-completely reducible and `X ≤ P_c` then
`X` is conjugate into `L_c` by an element of `U_c`. -/
theorem exists_conj_le_leviSubgroup_of_cochar_normalizes [_root_.IsReduced A] (K : Ideal A) [K.IsHopfIdeal k] [_root_.IsReduced (A ⧸ K)]
    (hN : IsReductive k ((Spec ↧(A ⧸ K)).asOver (Spec ↧k))) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : ∀ (t : kˣ), ∀ x ∈ killSubgroup (k := k) K, cocharEval (k := k) c t * x * (cocharEval (k := k) c t)⁻¹ ∈ killSubgroup (k := k) K)
    (X : Subgroup (WithConv ((A ⧸ K) →ₐ[k] k)))
    (hX : IsGCompletelyReducible k (A ⧸ K) (X.map (Spec.mapMulEquiv (R := k) (S := A ⧸ K) (T := k)).toMonoidHom))
    (hXc : X.map (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) K)) ≤ parSubgroup k k c) :
    ∃ v ∈ uniSubgroup k k c, ∀ x ∈ X.map (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) K)), v * x * v⁻¹ ∈ leviSubgroup k k c := by
  obtain ⟨n, e, z, d, hn, he, hz, hd, hed⟩ := exists_centralizing_mul_cochar_of_normalizes K hN c hc
  have horb : ∀ x ∈ killSubgroup (k := k) K, orbitHom k k e x = orbitHom k k d x := fun x hx =>
    orbitHom_eq_of_commute' hed (hz x hx) fun t => (hz _ (hd t) t).symm
  have hXN : ∀ x ∈ X.map (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) K)), x ∈ killSubgroup (k := k) K := by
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
  have huP : u ∈ parSubgroup k k c := (hpar u huN).mp (uni_le_par _ hu)
  obtain ⟨l, v, hl, hv, hlv⟩ := exists_levi_mul_unipotent c ((killsIdeal_parabolic_iff k _).mpr (inv_mem huP))
  rw [killsIdeal_levi_iff] at hl
  rw [killsIdeal_unipotent_iff] at hv
  refine ⟨v, hv, fun x hx => ?_⟩
  have h1 : u⁻¹ * x * u ∈ leviSubgroup k k c := (hlev _ (mul_mem (mul_mem (inv_mem huN) (hXN x hx)) huN)).mp (huX x hx)
  have h2 := mul_mem (mul_mem (inv_mem hl) h1) hl
  have h3 : u = (l * v)⁻¹ := by rw [← hlv, inv_inv]
  rw [h3] at h2
  rwa [show l⁻¹ * ((l * v)⁻¹⁻¹ * x * (l * v)⁻¹) * l = v * x * v⁻¹ by group] at h2

/-! ### The main equivalence -/

section Main

variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : ∀ g : WithConv (A →ₐ[k] k), ∀ n ∈ killSubgroup (k := k) K, g * n * g⁻¹ ∈ killSubgroup (k := k) K)
  {C : Type u} [CommRing C] [HopfAlgebra k C] [Algebra.FiniteType k C] [_root_.IsReduced C] (hC : HasComplements (k := k) C) (f : A →ₐc[k] C)

/-- The subgroup `C_N(S)` of `N(k)`, for `N = Spec (A ⧸ K)` and `f : S → G`. -/
noncomputable def normalCentralizer : Subgroup (WithConv (A →ₐ[k] k)) :=
  killSubgroup (k := k) K ⊓ Subgroup.centralizer ((kPointsPullHom (k := k) f).range : Set (WithConv (A →ₐ[k] k)))

include hK in
omit [IsAlgClosed k] [Algebra.FiniteType k A] [Algebra.FiniteType k C] [_root_.IsReduced C] in
lemma conj_mem_normalCentralizer {g : WithConv (A →ₐ[k] k)} (hg : g ∈ Subgroup.centralizer ((kPointsPullHom (k := k) f).range : Set (WithConv (A →ₐ[k] k)))) :
    ∀ s ∈ normalCentralizer K f, g * s * g⁻¹ ∈ normalCentralizer K f := fun s hs => by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hs
  exact Subgroup.mem_inf.2 ⟨hK g s h1, mul_mem (mul_mem hg h2) (inv_mem hg)⟩

include hred hK hC in
omit [Algebra.FiniteType k C] [_root_.IsReduced C] in
/-- `C_N(S)°` is reductive. -/
theorem isReductive_normalCentralizer : IsReductive k ((Spec ↧(A ⧸ closureIdentityIdeal (normalCentralizer K f))).asOver (Spec ↧k)) := by
  have _ := isReduced_of_isReductive hred
  have h1 := isReductive_centralizerIdentity_disc hred (isGCompletelyReducible_range_of_hasComplements hC f)
  have hZ := centralizerIdentityIdeal_eq_closureIdentityIdeal k A ((kPointsPullHom (k := k) f).range : Set (WithConv (A →ₐ[k] k)))
  have _ : IsDomain (A ⧸ centralizerIdentityIdeal k A ((kPointsPullHom (k := k) f).range : Set (WithConv (A →ₐ[k] k)))) := by
    rw [hZ]; infer_instance
  refine isReductive_of_forall_conj_mem _ (closureIdentityIdeal (normalCentralizer K f)) ?_ h1 fun g hg x hx =>
    conj_mem_killSubgroup_closureIdentityIdeal (conj_mem_normalCentralizer K hK f ?_) hx
  · rw [hZ]; exact closureIdentityIdeal_anti inf_le_right
  · rw [mem_killSubgroup_iff, hZ, ← mem_killSubgroup_iff] at hg
    exact mem_of_mem_killSubgroup_closureIdentityIdeal (isZariskiClosedPoints_centralizer_set _) hg

include hred hK hC in
private theorem normalCentralizer_iff_aux (J : Ideal A) [J.IsHopfIdeal k] [_root_.IsReduced (A ⧸ J)] (hJ : J = closureIdentityIdeal (normalCentralizer K f))
    (hH : IsReductive k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k))) (X : Subgroup (WithConv ((A ⧸ J) →ₐ[k] k))) :
    IsGCompletelyReducible k (A ⧸ J) (X.map (Spec.mapMulEquiv (R := k) (S := A ⧸ J) (T := k)).toMonoidHom) ↔
      IsGCompletelyReducible k A ((X.map (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J))).map
        (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  have _ := isReduced_of_isReductive hred
  let Γ := normalCentralizer K f
  let Y := X.map (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J))
  have hkJ : ∀ x, x ∈ killSubgroup (k := k) (closureIdentityIdeal Γ) ↔ KillsIdeal k A J x := fun x => by rw [mem_killSubgroup_iff, hJ]
  have hcl : IsZariskiClosedPoints Γ := fun x hx => Subgroup.mem_inf.2 ⟨(mem_killSubgroup_iff _ x).2 fun a ha => hx a ((mem_vanishingIdeal_iff k A _ a).2
      fun g hg => (mem_killSubgroup_iff _ g).1 (Subgroup.mem_inf.1 hg).1 a ha), isZariskiClosedPoints_centralizer_set _ x fun a ha => hx a
        ((mem_vanishingIdeal_iff k A _ a).2 fun g hg => (mem_vanishingIdeal_iff k A _ a).1 ha g (Subgroup.mem_inf.1 hg).2)⟩
  have hJΓ : ∀ x, KillsIdeal k A J x → x ∈ Γ := fun x hx => mem_of_mem_killSubgroup_closureIdentityIdeal hcl ((hkJ x).2 hx)
  have hYJ : ∀ y ∈ Y, KillsIdeal k A J y := by
    rintro _ ⟨x, -, rfl⟩
    exact killsIdeal_kPointsPullHom_mk J x
  have hcomm : ∀ y ∈ Γ, ∀ s, Commute y (kPointsPullHom (k := k) f s) := fun y hy s =>
    (Subgroup.mem_centralizer_iff.1 (Subgroup.mem_inf.1 hy).2 _ ⟨s, rfl⟩).symm
  constructor
  · -- `H`-completely reducible subgroups are `G`-completely reducible
    intro hX
    by_contra hnot
    obtain ⟨c, hYc, hlim⟩ : ∃ (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hYc : Y ≤ parSubgroup k k c),
        ¬ ∃ g : WithConv (A →ₐ[k] k), ∀ n (hn : n ∈ Y), limitMapPoints c ⟨n, hYc hn⟩ = g * n * g⁻¹ := by
      by_contra h
      push Not at h
      exact hnot (isGCompletelyReducible_of_forall_limit_eq_conj_disc hred h)
    obtain ⟨γ, hγ, hno⟩ := exists_cochar_of_normalizes_disc hred Y (Y ⊔ (kPointsPullHom (k := k) f).range) (by
      have hle : Y ⊔ (kPointsPullHom (k := k) f).range ≤ Subgroup.normalizer (Y : Set (WithConv (A →ₐ[k] k))) := by
        refine sup_le Subgroup.le_normalizer ?_
        rintro _ ⟨s, rfl⟩
        rw [Subgroup.mem_normalizer_iff]
        intro y
        constructor
        · intro hy
          rw [← (hcomm y (hJΓ y (hYJ y hy)) s).eq, mul_inv_cancel_right]; exact hy
        · intro hy
          have h1 := (hcomm _ (hJΓ _ (hYJ _ hy)) s).eq
          rw [inv_mul_cancel_right] at h1
          have h2 := mul_left_cancel h1
          rw [← h2] at hy
          exact hy
      exact fun h hh n hn => (Subgroup.mem_normalizer_iff.1 (hle hh) n).1 hn) c hYc hlim
    obtain ⟨p, hp, hpS⟩ := exists_uniSubgroup_conj_eq_limitMapPoints_of_hasComplements hC f γ fun s => hγ (Subgroup.mem_sup_right ⟨s, rfl⟩)
    -- `δ = p⁻¹ γ p` centralises `S`
    set δ := cocharConj p⁻¹ γ with hδ
    have hδS : ∀ s, kPointsPullHom (k := k) f s ∈ leviSubgroup k k δ := fun s => by
      rw [hδ, mem_levi_conj, inv_inv, hpS s]; exact limitMapPoints_mem_leviSubgroup γ _
    have hδC : ∀ t, cocharEval (k := k) δ t ∈ Subgroup.centralizer ((kPointsPullHom (k := k) f).range : Set (WithConv (A →ₐ[k] k))) := fun t => by
      rw [Subgroup.mem_centralizer_iff]
      rintro _ ⟨s, rfl⟩
      exact ((mem_leviSubgroup_iff_commute δ _).1 (hδS s) t).symm
    have hYδ : Y ≤ parSubgroup k k δ := fun y hy => by
      rw [hδ, mem_par_conj, inv_inv]
      exact mul_mem (mul_mem (uni_le_par γ hp) (hγ (Subgroup.mem_sup_left hy))) (inv_mem (uni_le_par γ hp))
    obtain ⟨v, hv, hvY⟩ := exists_conj_le_leviSubgroup_of_cochar_normalizes J hH δ
      (fun t x hx => (mem_killSubgroup_iff _ _).2 ((hkJ _).1 (conj_mem_killSubgroup_closureIdentityIdeal (conj_mem_normalCentralizer K hK f (hδC t))
        ((hkJ x).2 ((mem_killSubgroup_iff _ _).1 hx))))) X hX hYδ
    rw [hδ, mem_uni_conj, inv_inv] at hv
    have hq : v⁻¹ * p⁻¹ ∈ uniSubgroup k k γ := by
      have h1 := mul_mem (inv_mem hp) (inv_mem hv)
      rwa [show p⁻¹ * (p * v * p⁻¹)⁻¹ = v⁻¹ * p⁻¹ by group] at h1
    refine hno _ hq fun y hy => ?_
    have h2 := hvY y hy
    rw [hδ, mem_levi_conj] at h2
    rw [mem_levi_conj]
    rwa [show (v⁻¹ * p⁻¹)⁻¹ * y * (v⁻¹ * p⁻¹) = p⁻¹⁻¹ * (v * y * v⁻¹) * p⁻¹ by group]
  · -- `G`-completely reducible subgroups are `H`-completely reducible
    intro hX
    refine isGCompletelyReducible_quotient_of_forall_conj_le_leviSubgroup J X fun c hc hXc => ?_
    have hcΓ : ∀ t, cocharEval (k := k) c t ∈ Γ := fun t => hJΓ _ ((cocharFactorsThrough_iff_forall_cocharEval J c).1 hc t)
    have hSc : ∀ s, kPointsPullHom (k := k) f s ∈ leviSubgroup k k c := fun s =>
      (mem_leviSubgroup_iff_commute c _).2 fun t => (hcomm _ (hcΓ t) s).eq
    obtain ⟨u₀, hu₀, huX₀⟩ := exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible hred c hXc hX
    obtain ⟨u, rfl⟩ : ∃ u, u₀ = u⁻¹ := ⟨u₀⁻¹, (inv_inv _).symm⟩
    have hu : u ∈ uniSubgroup k k c := inv_mem_iff.1 hu₀
    have huX' : ∀ y ∈ Y, u * y * u⁻¹ ∈ leviSubgroup k k c := fun y hy => by have := huX₀ y hy; rwa [inv_inv] at this
    -- `d = u⁻¹ c u` centralises `X`
    set d := cocharConj u⁻¹ c with hd
    have huP := uni_le_par c hu
    obtain ⟨v, hv, hvX, hvS⟩ := exists_uniSubgroup_commute_conj_le_leviSubgroup hC f (X := Y)
      (fun s => Subgroup.mem_centralizer_iff.2 fun y hy => (hcomm y (hJΓ y (hYJ y hy)) s).eq) d
      (fun y hy => by rw [hd, mem_levi_conj, inv_inv]; exact huX' y hy)
      (fun s => by rw [hd, mem_par_conj, inv_inv]; exact mul_mem (mul_mem huP (levi_le_par c (hSc s))) (inv_mem huP))
    have hvc : v ∈ uniSubgroup k k c := by
      rw [hd, mem_uni_conj, inv_inv] at hv
      have h1 := conj_mem_uni c (inv_mem huP) hv
      rwa [show u⁻¹ * (u * v * u⁻¹) * u⁻¹⁻¹ = v by group] at h1
    have hud : u⁻¹ ∈ uniSubgroup k k d := by
      rw [hd, mem_uni_conj, show u⁻¹⁻¹ * u⁻¹ * u⁻¹ = u⁻¹ by group]; exact inv_mem hu
    -- `u v` centralises `S`
    have hw : ∀ s, (u * v) * kPointsPullHom (k := k) f s = kPointsPullHom (k := k) f s * (u * v) := fun s => by
      have hsP : kPointsPullHom (k := k) f s ∈ parSubgroup k k d := by
        rw [hd, mem_par_conj, inv_inv]; exact mul_mem (mul_mem huP (levi_le_par c (hSc s))) (inv_mem huP)
      have h1 := conj_eq_limitMapPoints d hv hsP (hvS s)
      have h2 := conj_eq_limitMapPoints d hud hsP (by
        rw [hd, mem_levi_conj, show u⁻¹⁻¹ * (u⁻¹ * kPointsPullHom (k := k) f s * u⁻¹⁻¹) * u⁻¹ = kPointsPullHom (k := k) f s by group]; exact hSc s)
      have h3 := h1.trans h2.symm
      calc (u * v) * kPointsPullHom (k := k) f s = u * (v * kPointsPullHom (k := k) f s * v⁻¹) * v := by group
        _ = _ := by rw [h3]; group
    have hwU : u * v ∈ uniSubgroup k k c := mul_mem hu hvc
    have hwΓ : u * v ∈ Γ := Subgroup.mem_inf.2 ⟨mem_killSubgroup_of_mem_uniSubgroup K hK (fun t => (Subgroup.mem_inf.1 (hcΓ t)).1) hwU,
      Subgroup.mem_centralizer_iff.2 (by rintro _ ⟨s, rfl⟩; exact (hw s).symm)⟩
    refine ⟨u * v, (CommutingCocharacters.killsIdeal_sup_iff _ _ _).2 ⟨(hkJ _).1 (mem_closureIdentityIdeal_of_mem_uniSubgroup hcΓ hwU hwΓ),
      (killsIdeal_unipotent_iff k _).2 hwU⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have h1 : v * y = y * v := (Subgroup.mem_centralizer_iff.1 hvX y hy).symm
    have h2 := huX' y hy
    rw [show u * y * u⁻¹ = u * v * y * (u * v)⁻¹ by rw [mul_assoc u v y, h1]; group] at h2
    exact h2

include hred hK hC in
/-- **Bate–Martin–Röhrle, Corollary 3.21, inside a semidirect product.** Let `N` be a closed normal subgroup of the reductive group `G` and `H = C_N(S)°` for a
homomorphism `S → G`, where the rational modules of `S` are completely reducible. A subgroup `X ≤ H(k)` is `H`-completely reducible iff it is `G`-completely
reducible. The groups `G`, `N`, `S` may be disconnected. -/
theorem isGCompletelyReducible_normalCentralizer_iff (X : Subgroup (WithConv ((A ⧸ closureIdentityIdeal (normalCentralizer K f)) →ₐ[k] k))) :
    IsGCompletelyReducible k (A ⧸ closureIdentityIdeal (normalCentralizer K f))
        (X.map (Spec.mapMulEquiv (R := k) (S := A ⧸ closureIdentityIdeal (normalCentralizer K f)) (T := k)).toMonoidHom) ↔
      IsGCompletelyReducible k A ((X.map (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) (closureIdentityIdeal (normalCentralizer K f))))).map
        (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := 
  normalCentralizer_iff_aux hred K hK hC f _ rfl (isReductive_normalCentralizer hred K hK hC f) X

end Main

end GroupScheme
end AlgebraicGeometry
