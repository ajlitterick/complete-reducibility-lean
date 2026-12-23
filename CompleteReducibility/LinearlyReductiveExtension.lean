import CompleteReducibility.KempfConsequences
import CompleteReducibility.UnipotentCentraliser

/-!
# Extensions of `G`-completely reducible subgroups by linearly reductive groups

Let `G = Spec A` be a reductive group over `k = k̄`, possibly disconnected, `X` a closed subgroup of `G(k)` and `N` a normal subgroup of `X` which contains all
unipotent elements of `X`; equivalently, the quotient of `X` by the closure of `N` is linearly reductive. If `N` is `G`-completely reducible then so is `X`
(M. Bate, B. Martin, G. Röhrle, *Complete reducibility and commuting subgroups*, J. reine angew. Math. 621 (2008), Corollary 3.7(ii)).

The proof uses neither optimal cocharacters nor connectedness. Let `X ≤ P_c(k)`; as `N` is `G`-completely reducible we may assume `N ≤ L_c(k)`. For `x ∈ X` with limit
`l(x) ∈ L_c(k)` the element `x l(x)⁻¹` centralises `N`, and so `x ↦ x l(x)⁻¹` is a 1-cocycle of `X` with values in `V = C_{U_c}(N)` which is trivial on `N`. It is a
coboundary, first on the finite subgroups of a maximal torus of `X°` (averaging in the nilpotent group `V`), then on the torus (its elements of finite order prime to
the characteristic are dense, and a decreasing chain of closed sets is stationary), and then on `X`, as `N X°` has finite index prime to the characteristic.

## Main results

* `LinearlyReductiveExtension.exists_cocycle_eq`: vanishing of `H¹` for a nilpotent group with bijective `n`-th power map and an operator group acting through a
  group of order `n`.
* `LinearlyReductiveExtension.mem_of_forall_torsion`: the elements of finite order prime to the characteristic are dense in a torus.
* `LinearlyReductiveExtension.commutator_mem_of_unipotent`, `LinearlyReductiveExtension.exists_torus_mul_of_unipotent`: a subgroup of a connected group which contains
  all unipotent elements contains all commutators, and generates the group together with a maximal torus.
* `LinearlyReductiveExtension.exists_conj_le_levi_of_unipotent`: if `N ≤ L_c(k)` and `X ≤ P_c(k)` then `X` is `U_c(k)`-conjugate into `L_c(k)`. Here `G` need not be
  reductive.
* `isGCompletelyReducible_of_unipotent_le_normal`: the theorem above.
* `isGCompletelyReducible_of_relIndex_ne_zero`, `gcrOfNormalGCRFiniteQuotient`: the case of a finite quotient of order prime to the characteristic, without the
  assumption that `X` is closed; the named proposition `GCROfNormalGCRFiniteQuotient k A` holds.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

attribute [local instance] finiteType_quotient

namespace LinearlyReductiveExtension

open NilpotentH1

/-! ### Vanishing of `H¹` -/

/-- Averaging in a commutative group. -/
lemma cocycle_comm {Γ E : Type*} [Group Γ] [CommGroup E] (K : Subgroup Γ) (hK : K.index ≠ 0)
    (hbij : Function.Bijective fun x : E => x ^ K.index) (φ : Γ → E →* E) (f : Γ → E)
    (hf : ∀ a b, f (a * b) = f a * φ a (f b)) (hfK : ∀ a, ∀ b ∈ K, f (a * b) = f a) : ∃ v : E, ∀ a, f a = v⁻¹ * φ a v := by
  classical
  have : K.FiniteIndex := ⟨hK⟩
  have : Fintype (Γ ⧸ K) := Fintype.ofFinite _
  let F : Γ ⧸ K → E := Quotient.lift f fun a b h => by
    have h1 := hfK a (a⁻¹ * b) (QuotientGroup.leftRel_apply.1 h)
    rw [← h1, mul_inv_cancel_left]
  have hF : ∀ a : Γ, F (a : Γ ⧸ K) = f a := fun a => rfl
  obtain ⟨w, hw⟩ := hbij.2 (∏ q, F q)
  simp only at hw
  have h1 : ∀ a, ∏ q, F q = f a ^ K.index * φ a (∏ q, F q) := by
    intro a
    calc ∏ q, F q = ∏ q : Γ ⧸ K, F (a • q) := (Equiv.prod_comp (MulAction.toPerm a) F).symm
      _ = ∏ q : Γ ⧸ K, (fun q => f a * φ a (F q)) q := Finset.prod_congr rfl fun q _ => by
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
        exact hf a b
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, map_prod, Finset.card_univ, ← Nat.card_eq_fintype_card]; rfl
  refine ⟨w⁻¹, fun a => hbij.1 ?_⟩
  have h2 := h1 a
  rw [← hw, map_pow] at h2
  simp only [inv_inv, map_inv, mul_pow, inv_pow]
  rw [h2, mul_inv_cancel_right]

/-- **Vanishing of `H¹`** for a nilpotent group on which the `n`-th power map is bijective and an operator group in which a subgroup of index `n` acts trivially. -/
theorem exists_cocycle_eq {Γ : Type*} [Group Γ] (K : Subgroup Γ) (hK : K.index ≠ 0) (V : Type u) [Group V] [Group.IsNilpotent V] :
    Function.Bijective (fun x : V => x ^ K.index) → ∀ (φ : Γ →* MulAut V) (f : Γ → V), (∀ a b, f (a * b) = f a * φ a (f b)) →
      (∀ b ∈ K, f b = 1) → (∀ b ∈ K, φ b = 1) → ∃ v : V, ∀ a, f a = v⁻¹ * φ a v := by
  refine Group.nilpotent_center_quotient_ind
    (P := fun V _ _ => Function.Bijective (fun x : V => x ^ K.index) → ∀ (φ : Γ →* MulAut V) (f : Γ → V), (∀ a b, f (a * b) = f a * φ a (f b)) →
      (∀ b ∈ K, f b = 1) → (∀ b ∈ K, φ b = 1) → ∃ v : V, ∀ a, f a = v⁻¹ * φ a v) V ?_ ?_
  · intro V _ _ _ φ f _ _ _
    exact ⟨1, fun a => Subsingleton.elim _ _⟩
  · intro V _ _ ih hbij φ f hf hfK hφK
    set Z := Subgroup.center V with hZ
    have hφZ : ∀ a, ∀ z ∈ Z, φ a z ∈ Z := fun a z hz => by
      rw [hZ, Subgroup.mem_center_iff] at hz ⊢
      intro g
      obtain ⟨g', rfl⟩ := (φ a).surjective g
      rw [← map_mul, ← map_mul, hz g']
    let φQ : Γ →* MulAut (V ⧸ Z) :=
      { toFun := fun a => 
          { toFun := QuotientGroup.map Z Z (φ a).toMonoidHom (hφZ a)
            invFun := QuotientGroup.map Z Z (φ a⁻¹).toMonoidHom (hφZ a⁻¹)
            left_inv := fun q => by
              obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
              exact congrArg _ (show (φ a⁻¹) (φ a x) = x by rw [← MulAut.mul_apply, ← map_mul]; simp)
            right_inv := fun q => by
              obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
              exact congrArg _ (show (φ a) (φ a⁻¹ x) = x by rw [← MulAut.mul_apply, ← map_mul]; simp)
            map_mul' := map_mul _ }
        map_one' := by
          ext q
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          exact congrArg _ (show φ 1 x = x by simp)
        map_mul' := fun a b => by
          ext q
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          exact congrArg _ (show φ (a * b) x = φ a (φ b x) by simp) }
    have hφQ : ∀ a (x : V), φQ a (x : V ⧸ Z) = ((φ a x : V) : V ⧸ Z) := fun a x => rfl
    obtain ⟨q, hq⟩ := ih (pow_bijective_quotient hbij) φQ (fun a => (f a : V ⧸ Z)) (fun a b => by rw [hφQ, hf]; rfl)
      (fun b hb => by rw [hfK b hb]; rfl) (fun b hb => by
        ext q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        rw [hφQ, hφK b hb]; rfl)
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective q
    have hz : ∀ a, v * f a * (φ a v)⁻¹ ∈ Z := fun a => by
      rw [← QuotientGroup.eq_one_iff]
      have h := hq a
      rw [hφQ] at h
      calc ((v * f a * (φ a v)⁻¹ : V) : V ⧸ Z) = (v : V ⧸ Z) * (f a : V ⧸ Z) * ((φ a v : V) : V ⧸ Z)⁻¹ := rfl
        _ = 1 := by rw [h, mul_inv_cancel_left, mul_inv_cancel]
    let _ : CommGroup Z :=
      { (inferInstance : Group Z) with
        mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.2 a) }
    let φZ : Γ → Z →* Z := fun a => ((φ a).toMonoidHom.comp Z.subtype).codRestrict Z fun z => hφZ a z z.2
    have hg : ∀ a b, v * f (a * b) * (φ (a * b) v)⁻¹ = (v * f a * (φ a v)⁻¹) * φ a (v * f b * (φ b v)⁻¹) := fun a b => by
      rw [hf, map_mul φ, MulAut.mul_apply, map_mul, map_mul, map_inv]; group
    obtain ⟨w, hw⟩ := cocycle_comm K hK (pow_bijective_center hbij) φZ (fun a => ⟨_, hz a⟩) (fun a b => Subtype.ext (hg a b)) (fun a b hb => Subtype.ext (by
      change v * f (a * b) * (φ (a * b) v)⁻¹ = v * f a * (φ a v)⁻¹
      rw [hg, hfK b hb, hφK b hb]; simp))
    refine ⟨w * v, fun a => ?_⟩
    have h1 : v * f a * (φ a v)⁻¹ = (w : V)⁻¹ * φ a w := congrArg Subtype.val (hw a)
    have h2 := Subgroup.mem_center_iff.1 (hφZ a w w.2) (φ a v)
    have h3 := Subgroup.mem_center_iff.1 (inv_mem w.2) v⁻¹
    calc f a = v⁻¹ * (v * f a * (φ a v)⁻¹) * φ a v := by group
      _ = (v⁻¹ * (w : V)⁻¹) * (φ a w * φ a v) := by rw [h1]; group
      _ = _ := by rw [map_mul]; group

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-! ### Finite quotients -/

section Levi
variable (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))

omit [IsAlgClosed k] in
lemma limitMapPoints_eq_self {x : WithConv (A →ₐ[k] k)} (hx : x ∈ leviSubgroup k k c) (hxP : x ∈ parSubgroup k k c) : limitMapPoints c ⟨x, hxP⟩ = x := by
  have h1 : (limitMapPoints c ⟨x, hxP⟩)⁻¹ * x ∈ leviSubgroup k k c := mul_mem (inv_mem (limitMapPoints_mem_leviSubgroup c _)) hx
  exact (inv_mul_eq_one.1 (eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup c h1 (limitMapPoints_inv_mul_mem_uniSubgroup c hxP)))

omit [IsAlgClosed k] in
lemma levi_le_par {x : WithConv (A →ₐ[k] k)} (hx : x ∈ leviSubgroup k k c) : x ∈ parSubgroup k k c :=
  leviSubgroup_le_parSubgroup_kPoints c hx

omit [IsAlgClosed k] in
lemma conj_mem_uni {p u : WithConv (A →ₐ[k] k)} (hp : p ∈ parSubgroup k k c) (hu : u ∈ uniSubgroup k k c) : p * u * p⁻¹ ∈ uniSubgroup k k c :=
  (killsIdeal_unipotent_iff k _).1 (killsIdeal_unipotent_conj c ((killsIdeal_parabolic_iff k p).2 hp) ((killsIdeal_unipotent_iff k u).2 hu))

variable [Algebra.FiniteType k A] [_root_.IsReduced A]

lemma uni_nilpotent_pow {n : ℕ} (hn : (n : k) ≠ 0) :
    Group.IsNilpotent (uniSubgroup k k c) ∧ Function.Bijective fun x : uniSubgroup k k c => x ^ n := by
  have : _root_.IsReduced (A ⧸ dynamicUnipotentIdeal k A c) := isReduced_dynamicUnipotent c
  obtain ⟨h1, h2⟩ := isNilpotent_and_pow_bijective_kPoints_quotient (dynamicUnipotentIdeal k A c) (isUnipotent_dynamicUnipotent c) hn
  let π := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) (dynamicUnipotentIdeal k A c))
  have hπ : Function.Injective π := kPointsPullHom_mk_injective (k := k) _
  have hr : π.range = uniSubgroup k k c := by
    ext x
    rw [← killsIdeal_unipotent_iff]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ killsIdeal_kPointsPullHom_mk _ y, fun hx => exists_kPointsPullHom_mk_eq _ hx⟩
  let e : WithConv ((A ⧸ dynamicUnipotentIdeal k A c) →ₐ[k] k) ≃* uniSubgroup k k c := (MonoidHom.ofInjective hπ).trans (MulEquiv.subgroupCongr hr)
  refine ⟨Group.nilpotent_of_surjective e.toMonoidHom e.surjective, ?_⟩
  have h3 : (fun x : uniSubgroup k k c => x ^ n) = e ∘ (fun x => x ^ n) ∘ e.symm := by
    funext x
    simp
  rw [h3]
  exact e.bijective.comp (h2.comp e.symm.bijective)

/-- **Extensions by finite groups of order prime to `p`: conjugation into the Levi subgroup.** Let `N ≤ L_c(k)` be normalised by `S ≤ P_c(k)`, and let
`K ≤ N ∩ S` have finite index in `S`, not divisible by the characteristic. Then some `v ∈ U_c(k)` which centralises `N` has `v S v⁻¹ ≤ L_c(k)`. -/
theorem exists_conj_le_levi_of_index {S N K : Subgroup (WithConv (A →ₐ[k] k))} (hS : S ≤ parSubgroup k k c) (hN : N ≤ leviSubgroup k k c)
    (hSN : ∀ x ∈ S, ∀ n ∈ N, x * n * x⁻¹ ∈ N) (hKN : K ≤ N) (hK : ((K.relIndex S : ℕ) : k) ≠ 0) :
    ∃ v ∈ uniSubgroup k k c, (∀ n ∈ N, v * n = n * v) ∧ ∀ x ∈ S, v * x * v⁻¹ ∈ leviSubgroup k k c := by
  set U := uniSubgroup k k c
  set V : Subgroup (WithConv (A →ₐ[k] k)) := U ⊓ Subgroup.centralizer (N : Set (WithConv (A →ₐ[k] k)))
  obtain ⟨h1, h2⟩ := uni_nilpotent_pow c hK
  have hVU : V ≤ U := inf_le_left
  have hcen : ∀ {v}, v ∈ V → ∀ n ∈ N, n * v = v * n := fun hv n hn => Subgroup.mem_centralizer_iff.1 hv.2 n hn
  have hnil : Group.IsNilpotent V := Subgroup.isNilpotent_of_ker_le_center (Subgroup.inclusion hVU) (by rw [(MonoidHom.ker_eq_bot_iff _).2 (Subgroup.inclusion_injective hVU)]; exact bot_le)
  have hpow : Function.Bijective fun x : V => x ^ (K.subgroupOf S).index := by
    change Function.Bijective fun x : V => x ^ (K.relIndex S)
    constructor
    · intro a b hab
      have h0 : (a : WithConv (A →ₐ[k] k)) ^ K.relIndex S = (b : WithConv (A →ₐ[k] k)) ^ K.relIndex S := congrArg Subtype.val hab
      have h3 := @h2.1 ⟨a, hVU a.2⟩ ⟨b, hVU b.2⟩ (Subtype.ext h0)
      have h4 : (a : WithConv (A →ₐ[k] k)) = b := congrArg (fun z : U => (z : WithConv (A →ₐ[k] k))) h3
      exact SetCoe.ext h4
    · intro v
      obtain ⟨w, hw⟩ := h2.2 ⟨v, hVU v.2⟩
      have hw' : (w : WithConv (A →ₐ[k] k)) ^ (K.relIndex S) = v := congrArg Subtype.val hw
      refine ⟨⟨w, w.2, Subgroup.mem_centralizer_iff.2 fun n hn => ?_⟩, Subtype.ext hw'⟩
      have h3 := @h2.1 ⟨n * w * n⁻¹, conj_mem_uni c (levi_le_par c (hN hn)) w.2⟩ w (Subtype.ext (by
        change (n * w * n⁻¹) ^ _ = (w : WithConv (A →ₐ[k] k)) ^ _
        rw [conj_pow, hw', hcen v.2 n hn, mul_inv_cancel_right]))
      exact mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val h3)
  let l : S →* WithConv (A →ₐ[k] k) := (limitMapPoints c).comp (Subgroup.inclusion hS)
  have hlL : ∀ x, l x ∈ leviSubgroup k k c := fun x => limitMapPoints_mem_leviSubgroup c _
  have hl : ∀ (x : S), ∀ n ∈ N, l x * n * (l x)⁻¹ = x * n * (x : WithConv (A →ₐ[k] k))⁻¹ := fun x n hn => by
    have h3 := limitMapPoints_eq_self c (hN (hSN x x.2 n hn)) (levi_le_par c (hN (hSN x x.2 n hn)))
    rw [← h3]
    have h4 : (⟨x * n * (x : WithConv (A →ₐ[k] k))⁻¹, levi_le_par c (hN (hSN x x.2 n hn))⟩ : parSubgroup k k c) =
      Subgroup.inclusion hS x * ⟨n, levi_le_par c (hN hn)⟩ * (Subgroup.inclusion hS x)⁻¹ := rfl
    rw [h4, map_mul, map_mul, map_inv, limitMapPoints_eq_self c (hN hn)]
    rfl
  have hφ : ∀ (x : S), ∀ v ∈ V, l x * v * (l x)⁻¹ ∈ V := fun x v hv => by
    refine ⟨conj_mem_uni c (levi_le_par c (hlL x)) hv.1, Subgroup.mem_centralizer_iff.2 fun n hn => ?_⟩
    have h3 := hl x⁻¹ n hn
    have h4 := hcen hv _ (hSN _ (x⁻¹).2 n hn)
    rw [← h3, map_inv, inv_inv] at h4
    calc n * (l x * v * (l x)⁻¹) = l x * ((l x)⁻¹ * n * l x * v) * (l x)⁻¹ := by group
      _ = _ := by rw [h4]; group
  let φ : S →* MulAut V :=
    { toFun := fun x =>
        { toFun := fun v => ⟨_, hφ x v v.2⟩
          invFun := fun v => ⟨_, hφ x⁻¹ v v.2⟩
          left_inv := fun v => Subtype.ext (by simp only [map_inv]; group)
          right_inv := fun v => Subtype.ext (by simp only [map_inv]; group)
          map_mul' := fun v w => Subtype.ext (by simp) }
      map_one' := by ext v; simp
      map_mul' := fun x y => by
        refine MulEquiv.ext fun v => Subtype.ext ?_
        change l (x * y) * v * (l (x * y))⁻¹ = l x * (l y * v * (l y)⁻¹) * (l x)⁻¹
        rw [map_mul]; group }
  have hf : ∀ x : S, x * (l x)⁻¹ ∈ V := fun x => by
    refine ⟨?_, Subgroup.mem_centralizer_iff.2 fun n hn => ?_⟩
    · have h3 := conj_mem_uni c (levi_le_par c (hlL x)) (limitMapPoints_inv_mul_mem_uniSubgroup c (hS x.2))
      have h4 : l x * ((l x)⁻¹ * x) * (l x)⁻¹ = x * (l x)⁻¹ := by group
      exact h4 ▸ h3
    · have h3 := hl x⁻¹ n hn
      rw [map_inv, inv_inv] at h3
      have h4 : (l x)⁻¹ * n * l x = (x : WithConv (A →ₐ[k] k))⁻¹ * n * x := by rw [h3]; simp
      calc n * (x * (l x)⁻¹) = x * ((x : WithConv (A →ₐ[k] k))⁻¹ * n * x) * (l x)⁻¹ := by group
        _ = _ := by rw [← h4]; group
  obtain ⟨v, hv⟩ := exists_cocycle_eq (K.subgroupOf S) (fun h => hK (by rw [Subgroup.relIndex, h, Nat.cast_zero])) V hpow φ (fun x => ⟨_, hf x⟩)
    (fun x y => Subtype.ext (by
      change ((x * y : S) : WithConv (A →ₐ[k] k)) * (l (x * y))⁻¹ = x * (l x)⁻¹ * (l x * (y * (l y)⁻¹) * (l x)⁻¹)
      rw [map_mul, Subgroup.coe_mul]; group))
    (fun x hx => Subtype.ext (by
      change (x : WithConv (A →ₐ[k] k)) * (l x)⁻¹ = 1
      rw [show l x = x from limitMapPoints_eq_self c (hN (hKN hx)) _, mul_inv_cancel]))
    (fun x hx => by
      refine MulEquiv.ext fun v => Subtype.ext ?_
      change l x * v * (l x)⁻¹ = v
      rw [show l x = x from limitMapPoints_eq_self c (hN (hKN hx)) _]
      exact mul_inv_eq_iff_eq_mul.2 (hcen v.2 _ (hKN hx)))
  refine ⟨v, v.2.1, fun n hn => (hcen v.2 n hn).symm, fun x hx => ?_⟩
  have h3 : x * (l ⟨x, hx⟩)⁻¹ = (v : WithConv (A →ₐ[k] k))⁻¹ * (l ⟨x, hx⟩ * v * (l ⟨x, hx⟩)⁻¹) := congrArg Subtype.val (hv ⟨x, hx⟩)
  have h4 : v * x * (v : WithConv (A →ₐ[k] k))⁻¹ = l ⟨x, hx⟩ := by
    calc v * x * (v : WithConv (A →ₐ[k] k))⁻¹ = v * (x * (l ⟨x, hx⟩)⁻¹) * l ⟨x, hx⟩ * (v : WithConv (A →ₐ[k] k))⁻¹ := by group
      _ = _ := by rw [h3]; group
  rw [h4]
  exact hlL _

end Levi

/-! ### Elements of finite order in a torus -/

section Torsion
variable (I : Ideal A) [I.IsHopfIdeal k] (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))

variable (k) in
/-- A unit of finite order not divisible by the characteristic with `ζ ^ d ≠ 1`. -/
lemma exists_zpow_ne_one {d : ℤ} (hd : d ≠ 0) : ∃ (ζ : kˣ) (m : ℕ), (m : k) ≠ 0 ∧ ζ ^ m = 1 ∧ ζ ^ d ≠ 1 := by
  obtain ⟨m, hm, hp⟩ := Nat.exists_infinite_primes (d.natAbs + ringChar k + 1)
  have hm0 : (m : k) ≠ 0 := fun h => by
    have h1 := (ringChar.spec k m).1 h
    rcases (Nat.dvd_prime hp).1 h1 with h2 | h2
    · exact CharP.ringChar_ne_one h2
    · omega
  have : NeZero (m : k) := ⟨hm0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k m
  have hu := hζ.isUnit hp.ne_zero
  have h1 : IsPrimitiveRoot hu.unit m := IsPrimitiveRoot.coe_units_iff.1 hζ
  refine ⟨hu.unit, m, hm0, h1.pow_eq_one, fun h => ?_⟩
  have h2 := Int.natAbs_dvd_natAbs.2 ((h1.zpow_eq_one_iff_dvd d).1 h)
  have h3 := Nat.le_of_dvd (Int.natAbs_pos.2 hd) h2
  simp at h3
  omega

include hT in
/-- The elements of order not divisible by the characteristic are dense in a torus. -/
theorem mem_of_forall_torsion {a : A}
    (ha : ∀ t ∈ killSubgroup (k := k) I, ∀ m : ℕ, (m : k) ≠ 0 → t ^ m = 1 → t.ofConv a = 0) : a ∈ I := by
  classical
  have hfree := free_charLattice I hT
  have hsurj : Function.Surjective (torusChar I hT) := (torusCharEquiv I hT).surjective.comp Ideal.Quotient.mk_surjective
  let G : Submonoid (killSubgroup (k := k) I) :=
    { carrier := {t | ∃ m : ℕ, (m : k) ≠ 0 ∧ t ^ m = 1}
      one_mem' := ⟨1, by simp, by simp⟩
      mul_mem' := by
        rintro s t ⟨m, hm, h1⟩ ⟨n, hn, h2⟩
        refine ⟨m * n, by rw [Nat.cast_mul]; exact mul_ne_zero hm hn, ?_⟩
        have hc : Commute s t := Subtype.ext (mul_comm_of_mem_killSubgroup_torus I hT s.2 t.2)
        rw [hc.mul_pow, pow_mul, h1, one_pow, mul_comm, pow_mul, h2, one_pow, mul_one] }
  let χ : CharLattice k I → G →* k := fun α =>
    { toFun := fun t => (charEval I hT α t.1 : k)
      map_one' := by rw [Submonoid.coe_one, charEval_one_right]; rfl
      map_mul' := fun s t => by rw [Submonoid.coe_mul, charEval_mul_right]; rfl }
  have hχ : Function.Injective χ := fun α β h => by
    by_contra hne
    have h0 : α - β ≠ 0 := sub_ne_zero.2 hne
    obtain ⟨z, hz⟩ : ∃ z : CharLattice k I →ₗ[ℤ] ℤ, z (α - β) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      let b := Module.Free.chooseBasis ℤ (CharLattice k I)
      exact h0 (b.ext_elem fun i => by simpa using hcon (b.coord i))
    obtain ⟨ζ, m, hm, h1, h2⟩ := exists_zpow_ne_one k hz
    let t : killSubgroup (k := k) I := ⟨cocharEvalPoint I hT z.toAddMonoidHom ζ, (mem_killSubgroup_iff I _).mpr (cocharEvalPoint_killsIdeal I hT _ ζ)⟩
    have ht : ∀ γ, charEval I hT γ t = ζ ^ (z γ) := charEval_cocharEvalPoint I hT z.toAddMonoidHom ζ
    have hpow : ∀ n : ℕ, ∀ γ, charEval I hT γ (t ^ n) = charEval I hT γ t ^ n := fun n γ => by simp only [charEval, map_pow]; rfl
    have htG : t ∈ G := ⟨m, hm, killSubgroup_ext_charEval I hT fun γ => by
      rw [hpow, ht, charEval_one_right, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h1, one_zpow]⟩
    have h3 : charEval I hT α t = charEval I hT β t := Units.ext (DFunLike.congr_fun h ⟨t, htG⟩)
    rw [ht, ht] at h3
    exact h2 (by rw [map_sub, zpow_sub, h3, mul_inv_cancel])
  have hli := (linearIndependent_monoidHom G k).comp χ hχ
  choose f hf using fun α : CharLattice k I => hsurj (AddMonoidAlgebra.single α (1 : k))
  set S := (torusChar I hT a).coeff.support
  have hI : a - ∑ α ∈ S, (torusChar I hT a).coeff α • f α ∈ I := by
    rw [← torusChar_eq_zero_iff I hT, map_sub, map_sum, sub_eq_zero]
    simp only [map_smul, hf]
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single (torusChar I hT a)]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp
  have h0 : ∑ α ∈ S, (torusChar I hT a).coeff α • (fun t : G => χ α t) = 0 := by
    funext t
    obtain ⟨m, hm, h1⟩ := t.2
    have h2 := ha t.1.1 t.1.2 m hm (congrArg Subtype.val h1)
    have h3 := (mem_killSubgroup_iff I _).1 t.1.2 _ hI
    rw [map_sub, h2, zero_sub, neg_eq_zero, map_sum] at h3
    rw [Finset.sum_apply, Pi.zero_apply, ← h3]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul, ← charEval_val_eq I hT α t.1 (hf α)]
    rfl
  have h1 := linearIndependent_iff'.1 hli S _ h0
  rw [← torusChar_eq_zero_iff I hT]
  ext α
  by_cases hα : α ∈ S
  · exact h1 α hα
  · simpa [S] using hα

include hT in
/-- The `m`-torsion of a torus is finite. -/
theorem finite_torsion [Algebra.FiniteType k A] [IsDomain (A ⧸ I)] {m : ℕ} (hm : m ≠ 0) : Finite {t : killSubgroup (k := k) I // t ^ m = 1} := by
  classical
  have hfin := moduleFinite_charLattice I hT
  have hfree := free_charLattice I hT
  let b := Module.Free.chooseBasis ℤ (CharLattice k I)
  have : NeZero m := ⟨hm⟩
  let F : {t : killSubgroup (k := k) I // t ^ m = 1} → (Module.Free.ChooseBasisIndex ℤ (CharLattice k I) → rootsOfUnity m k) := fun t i =>
    ⟨charEval I hT (b i) t.1, by
      rw [mem_rootsOfUnity]
      have h : charEval I hT (b i) (t.1 ^ m) = charEval I hT (b i) t.1 ^ m := by simp only [charEval, map_pow]; rfl
      rw [← h, t.2, charEval_one_right]⟩
  refine Finite.of_injective F fun s t hst => Subtype.ext (killSubgroup_ext_charEval I hT fun α => ?_)
  have h1 : ∀ i, charEval I hT (b i) s.1 = charEval I hT (b i) t.1 := fun i => congrArg Subtype.val (congrFun hst i)
  induction b.mem_span α using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h1 i
  | zero => simp only [charEval_zero_left]
  | add x y _ _ hx hy => rw [charEval_add_left, charEval_add_left, hx, hy]
  | smul r x _ hx => rw [charEval_zsmul_left, charEval_zsmul_left, hx]

end Torsion

/-! ### Subgroups which contain all unipotent elements -/

section Structure

lemma isSemisimplePoint_pow {x : WithConv (A →ₐ[k] k)} (hx : IsSemisimplePoint x) (n : ℕ) : IsSemisimplePoint (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isSemisimplePoint_one
  | succ n ih => rw [pow_succ]; exact isSemisimplePoint_mul_of_commute ih hx ((Commute.refl x).pow_left n)

variable [Algebra.FiniteType k A]

/-- In a connected group a subgroup which contains all unipotent elements contains all commutators. -/
theorem commutator_mem_of_unipotent [IsDomain A] {M : Subgroup (WithConv (A →ₐ[k] k))} (hM : ∀ x, IsUnipotentPoint x → x ∈ M) (g h : WithConv (A →ₐ[k] k)) :
    g * h * g⁻¹ * h⁻¹ ∈ M := by
  obtain ⟨B, _, _, _, _, incl, hinj, hsurj, hker, -, hred⟩ := isReductive_quotient_unipotentRadical (k := k) (A := A)
  let π : WithConv (A →ₐ[k] k) →* WithConv (B →ₐ[k] k) := kPointsPullHom (k := k) incl
  obtain ⟨I, hT⟩ := exists_isMaxTorusIdeal (k := k) B
  have := hT.isHopfIdeal
  have := hT.isDomain
  have huM : ∀ y : WithConv (B →ₐ[k] k), IsUnipotentPoint y → y ∈ M.map π := fun y hy => by
    obtain ⟨g, rfl⟩ := hsurj y
    refine ⟨jordanUnipotent g, hM _ (isUnipotentPoint_jordanUnipotent g), ?_⟩
    exact (jordan_map_bialgHom incl g).2.symm.trans hy.symm
  have hle : derivedPoints k B ≤ M.map π := by
    rw [derivedPoints_eq_rootElements I hred hT]
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨α, hα, a, rfl⟩
    exact huM _ (isUnipotentPoint_of_mem_uniSubgroup (rootCochar I hT α) ((killsIdeal_unipotent_iff k _).1 fun b hb =>
      killsIdeal_rootPt I hred hT hα a b (Ideal.mem_sup_right hb)))
  obtain ⟨m, hm, h1⟩ := hle (show π (g * h * g⁻¹ * h⁻¹) ∈ derivedPoints k B by
    simp only [map_mul, map_inv]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  have := (unipotentRadical_spec (k := k) (A := A)).1
  have h2 : KillsIdeal k A (unipotentRadicalIdeal k A) (g * h * g⁻¹ * h⁻¹ * m⁻¹) := (hker _).1 (by
    change π _ = 1
    rw [map_mul, map_inv, h1, mul_inv_cancel])
  have h3 := hM _ (isUnipotentPoint_of_killsIdeal (unipotentRadical_spec (k := k) (A := A)).2.2.1 h2)
  simpa using mul_mem h3 hm

/-- A connected group is generated by a maximal torus and any subgroup which contains all unipotent elements. -/
theorem exists_torus_mul_of_unipotent [IsDomain A] {M : Subgroup (WithConv (A →ₐ[k] k))} (hM : ∀ x, IsUnipotentPoint x → x ∈ M) :
    ∃ I : Ideal A, IsMaxTorusIdeal k A I ∧ ∀ g : WithConv (A →ₐ[k] k), ∃ t, KillsIdeal k A I t ∧ ∃ m ∈ M, g = t * m := by
  obtain ⟨I_B, hB, -⟩ := exists_borelIdeal_and_conjugate_le (k := k) (A := A)
  obtain ⟨I, hT, hle⟩ := exists_isMaxTorusIdeal_borel_le hB
  refine ⟨I, hT, fun g => ?_⟩
  obtain ⟨h, hh⟩ := exists_conj_mem_borel I_B hB g
  obtain ⟨t, u, ht, -, hu, htu⟩ := exists_torus_mul_unipotent hB hT hle hh
  refine ⟨t, ht, u * ((t * u)⁻¹ * h * (t * u)⁻¹⁻¹ * h⁻¹), mul_mem (hM _ hu) (commutator_mem_of_unipotent hM _ _), ?_⟩
  have h1 : g = h * (t * u) * h⁻¹ := by rw [← htu]; group
  rw [h1]; group

/-- **The index of a normal subgroup which contains `G°` and all unipotent elements is not divisible by the characteristic.** -/
theorem index_ne_zero_of_unipotent {M : Subgroup (WithConv (A →ₐ[k] k))} [M.Normal] (hM : ∀ x, IsUnipotentPoint x → x ∈ M)
    (h0 : killSubgroup (k := k) (identityComponentIdeal k A) ≤ M) : ((M.index : ℕ) : k) ≠ 0 := by
  have hfin0 := index_killSubgroup_identityComponentIdeal_ne_zero (k := k) (A := A)
  have hfin : M.index ≠ 0 := fun h => hfin0 (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.index_dvd_of_le h0))
  intro h
  have hdvd := (ringChar.spec k _).1 h
  have hp0 : ringChar k ≠ 0 := fun h1 => hfin (by rw [h1] at hdvd; exact Nat.eq_zero_of_zero_dvd hdvd)
  have hp : (ringChar k).Prime := CharP.char_prime_of_ne_zero k hp0
  have _ : Fact (ringChar k).Prime := ⟨hp⟩
  have _ : Finite (WithConv (A →ₐ[k] k) ⧸ M) := (Nat.finite_of_card_ne_zero hfin)
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' (G := WithConv (A →ₐ[k] k) ⧸ M) (ringChar k) hdvd
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  set s := jordanSemisimple x
  have hs := isSemisimplePoint_jordanSemisimple x
  have hsx : (s : WithConv (A →ₐ[k] k) ⧸ M) = x := by
    conv_rhs => rw [jordan_mul x]
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (hM _ (isUnipotentPoint_jordanUnipotent x)), mul_one]
  rw [← hsx] at hq
  have hpow : ∀ (n : ℕ) (y : WithConv (A →ₐ[k] k)), IsSemisimplePoint y → y ^ (ringChar k ^ n) ∈ killSubgroup (k := k) (identityComponentIdeal k A) →
      y ∈ killSubgroup (k := k) (identityComponentIdeal k A) := by
    intro n
    induction n with
    | zero => intro y _ h; simpa using h
    | succ n ih =>
      intro y hy h
      refine (mem_killSubgroup_iff _ _).2 (killsIdeal_identityComponentIdeal_of_pow hp0 hy ((mem_killSubgroup_iff _ _).1 (ih _ (isSemisimplePoint_pow hy _) ?_)))
      rwa [← pow_mul, ← pow_succ']
  obtain ⟨n, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hfin0 _ hp.ne_one
  have h1 : s ^ m ∈ killSubgroup (k := k) (identityComponentIdeal k A) := hpow n _ (isSemisimplePoint_pow hs _) (by
    rw [← pow_mul, mul_comm, ← hnm]
    exact Subgroup.pow_index_mem _ s)
  have h2 : (s : WithConv (A →ₐ[k] k) ⧸ M) ^ m = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact h0 h1
  exact hm (hq ▸ orderOf_dvd_of_pow_eq_one h2)

end Structure

/-! ### Closed conditions, tori, and the general case -/

section Main

omit [IsAlgClosed k] in
lemma exists_eval_mul_mul (u p : WithConv (A →ₐ[k] k)) (f : A) :
    ∃ a : A, ∀ y : WithConv (A →ₐ[k] k), (u * y * p).ofConv f = y.ofConv a := by
  refine ⟨leftTransAlgHom u (rightTransAlgHom p f), fun y => ?_⟩
  have h1 : ∀ (x z : WithConv (A →ₐ[k] k)) (b : A), (x * z).ofConv b = z.ofConv (leftTransAlgHom x b) := fun x z b => by
    let 𝓡 := Coalgebra.Repr.arbitrary k b
    change _ = z.ofConv ((leftTransAlgHom x).toLinearMap b)
    rw [leftTransAlgHom_toLinearMap, AlgHom.convMul_apply]
    simp only [LinearMap.comp_apply]
    rw [← 𝓡.eq]
    simp
  have h2 : ∀ (x z : WithConv (A →ₐ[k] k)) (b : A), (x * z).ofConv b = x.ofConv (rightTransAlgHom z b) := fun x z b => by
    let 𝓡 := Coalgebra.Repr.arbitrary k b
    change _ = x.ofConv ((rightTransAlgHom z).toLinearMap b)
    rw [rightTransAlgHom_toLinearMap, AlgHom.convMul_apply]
    simp only [LinearMap.comp_apply]
    rw [← 𝓡.eq]
    simp [mul_comm]
  rw [h2, h1]

variable [Algebra.FiniteType k A]

omit [IsAlgClosed k] in
/-- A family of nonempty closed sets of points, any two of which contain a third, has a common point. -/
theorem exists_forall_mem_of_directed {Idx : Type*} [Nonempty Idx] (F : Idx → Set (WithConv (A →ₐ[k] k))) (hdir : ∀ i j, ∃ l, F l ⊆ F i ∧ F l ⊆ F j)
    (hne : ∀ i, (F i).Nonempty) (hcl : ∀ i x, (∀ a : A, (∀ y ∈ F i, y.ofConv a = 0) → x.ofConv a = 0) → x ∈ F i) : ∃ x, ∀ i, x ∈ F i := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let J : Idx → Ideal A := fun i =>
    { carrier := {a | ∀ y ∈ F i, y.ofConv a = 0}
      add_mem' := fun {a b} ha hb y hy => by rw [map_add, ha y hy, hb y hy, add_zero]
      zero_mem' := fun y _ => map_zero _
      smul_mem' := fun c a ha y hy => by rw [smul_eq_mul, map_mul, ha y hy, mul_zero] }
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := WellFounded.has_min (wellFounded_gt : WellFounded (α := Ideal A) (· > ·)) (Set.range J) (Set.range_nonempty J)
  obtain ⟨x, hx⟩ := hne i
  refine ⟨x, fun j => ?_⟩
  obtain ⟨l, h1, h2⟩ := hdir i j
  have h3 : J i ≤ J l := fun a ha y hy => ha y (h1 hy)
  have h4 : J l = J i := by
    by_contra hne
    exact hi _ ⟨l, rfl⟩ (lt_of_le_of_ne h3 (Ne.symm hne))
  exact h2 (hcl l x fun a ha => (show a ∈ J i from h4 ▸ ha) x hx)

variable (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
lemma mem_levi_conj (h x : WithConv (A →ₐ[k] k)) : x ∈ leviSubgroup k k (cocharConj h c) ↔ h⁻¹ * x * h ∈ leviSubgroup k k c := by
  rw [← killsIdeal_levi_iff, killsIdeal_dynamicLeviIdeal_cocharConj_iff, killsIdeal_levi_iff]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
lemma mem_par_conj (h x : WithConv (A →ₐ[k] k)) : x ∈ parSubgroup k k (cocharConj h c) ↔ h⁻¹ * x * h ∈ parSubgroup k k c := by
  rw [← killsIdeal_parabolic_iff, killsIdeal_dynamicParabolicIdeal_cocharConj_iff, killsIdeal_parabolic_iff]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
lemma mem_uni_conj (h x : WithConv (A →ₐ[k] k)) : x ∈ uniSubgroup k k (cocharConj h c) ↔ h⁻¹ * x * h ∈ uniSubgroup k k c := by
  rw [← killsIdeal_unipotent_iff, dynamicUnipotentIdeal_cocharConj, killsIdeal_comap_conjAlgEquiv_iff, killsIdeal_unipotent_iff]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
lemma uni_le_par {x : WithConv (A →ₐ[k] k)} (hx : x ∈ uniSubgroup k k c) : x ∈ parSubgroup k k c :=
  (killsIdeal_parabolic_iff k x).1 (killsIdeal_parabolic_of_unipotent _ ((killsIdeal_unipotent_iff k x).2 hx))

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- Conjugation into the Levi subgroup may be tested after replacing `c` by a `U_c(k)`-conjugate. -/
lemma exists_conj_of_conj {g : WithConv (A →ₐ[k] k)} (hg : g ∈ uniSubgroup k k c) {X : Subgroup (WithConv (A →ₐ[k] k))}
    (h : ∃ w ∈ uniSubgroup k k (cocharConj g⁻¹ c), ∀ x ∈ X, w * x * w⁻¹ ∈ leviSubgroup k k (cocharConj g⁻¹ c)) :
    ∃ r ∈ uniSubgroup k k c, ∀ x ∈ X, r * x * r⁻¹ ∈ leviSubgroup k k c := by
  obtain ⟨w, hw, hX⟩ := h
  rw [mem_uni_conj, inv_inv] at hw
  refine ⟨g * w, by simpa using mul_mem hw hg, fun x hx => ?_⟩
  have h1 := (mem_levi_conj c _ _).1 (hX x hx)
  rw [inv_inv] at h1
  convert h1 using 1; group

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
lemma par_conj_of_uni {g : WithConv (A →ₐ[k] k)} (hg : g ∈ uniSubgroup k k c) {x : WithConv (A →ₐ[k] k)} (hx : x ∈ parSubgroup k k c) :
    x ∈ parSubgroup k k (cocharConj g⁻¹ c) := by
  rw [mem_par_conj, inv_inv]
  exact mul_mem (mul_mem (uni_le_par c hg) hx) (inv_mem (uni_le_par c hg))

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
lemma limitMapPoints_uni {v : WithConv (A →ₐ[k] k)} (hv : v ∈ uniSubgroup k k c) : limitMapPoints c ⟨v, uni_le_par c hv⟩ = 1 := by
  have h1 := mul_mem (limitMapPoints_inv_mul_mem_uniSubgroup c (uni_le_par c hv)) (inv_mem hv)
  rw [mul_inv_cancel_right] at h1
  exact inv_eq_one.1 (eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup c (inv_mem (limitMapPoints_mem_leviSubgroup c _)) h1)

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- For `v ∈ U_c` and `x ∈ P_c` the condition `v x v⁻¹ ∈ L_c` is `v x = l v` with `l` the limit of `x`, which is linear in `v`. -/
lemma conj_mem_levi_iff {v x : WithConv (A →ₐ[k] k)} (hv : v ∈ uniSubgroup k k c) (hx : x ∈ parSubgroup k k c) :
    v * x * v⁻¹ ∈ leviSubgroup k k c ↔ v * x = limitMapPoints c ⟨x, hx⟩ * v := by
  constructor
  · intro h
    have h1 := limitMapPoints_eq_self c h (levi_le_par c h)
    have h2 : (⟨v * x * v⁻¹, levi_le_par c h⟩ : parSubgroup k k c) = ⟨v, uni_le_par c hv⟩ * ⟨x, hx⟩ * ⟨v, uni_le_par c hv⟩⁻¹ := rfl
    rw [h2, map_mul, map_mul, map_inv, limitMapPoints_uni c hv, one_mul, inv_one, mul_one] at h1
    rw [h1, inv_mul_cancel_right]
  · intro h
    rw [h, mul_inv_cancel_right]
    exact limitMapPoints_mem_leviSubgroup c _

variable [_root_.IsReduced A]

/-- **Tori.** Let `N ≤ L_c(k)` and let `σ : T(k) → P_c(k)` be the map of a torus `T = Spec (E ⧸ I)`, `Spec E → Spec A`, whose image normalises `N`. Then some
`v ∈ U_c(k)` which centralises `N` conjugates the image of `T(k)` into `L_c(k)`. -/
theorem exists_conj_le_levi_of_torus {E : Type u} [CommRing E] [HopfAlgebra k E] [Algebra.FiniteType k E] (I : Ideal E) [I.IsHopfIdeal k] [IsDomain (E ⧸ I)]
    (hT : IsTorus k ((Spec ↧(E ⧸ I)).asOver (Spec ↧k))) (f : A →ₐc[k] E) {N : Subgroup (WithConv (A →ₐ[k] k))} (hN : N ≤ leviSubgroup k k c)
    (hP : ∀ t ∈ killSubgroup (k := k) I, kPointsPullHom (k := k) f t ∈ parSubgroup k k c)
    (hTN : ∀ t ∈ killSubgroup (k := k) I, ∀ n ∈ N, kPointsPullHom (k := k) f t * n * (kPointsPullHom (k := k) f t)⁻¹ ∈ N) :
    ∃ v ∈ uniSubgroup k k c, (∀ n ∈ N, v * n = n * v) ∧ ∀ t ∈ killSubgroup (k := k) I, v * kPointsPullHom (k := k) f t * v⁻¹ ∈ leviSubgroup k k c := by
  classical
  set σ := kPointsPullHom (k := k) f
  let F : {m : ℕ // (m : k) ≠ 0} → Set (WithConv (A →ₐ[k] k)) := fun m =>
    {v | v ∈ uniSubgroup k k c ∧ (∀ n ∈ N, v * n = n * v) ∧ ∀ t ∈ killSubgroup (k := k) I, t ^ m.1 = 1 → v * σ t * v⁻¹ ∈ leviSubgroup k k c}
  have hne1 : Nonempty {m : ℕ // (m : k) ≠ 0} := ⟨⟨1, by simp⟩⟩
  obtain ⟨v, hv⟩ := exists_forall_mem_of_directed F (fun m n => ⟨⟨m.1 * n.1, by rw [Nat.cast_mul]; exact mul_ne_zero m.2 n.2⟩,
      fun v hv => ⟨hv.1, hv.2.1, fun t ht h => hv.2.2 t ht ((pow_mul t m.1 n.1).trans (by rw [h, one_pow]))⟩,
      fun v hv => ⟨hv.1, hv.2.1, fun t ht h => hv.2.2 t ht ((pow_mul' t m.1 n.1).trans (by rw [h, one_pow]))⟩⟩) (fun m => by
    let S₀ : Subgroup (killSubgroup (k := k) I) :=
      { carrier := {t | t ^ m.1 = 1}
        one_mem' := one_pow _
        mul_mem' := fun {s t} hs ht => by
          have hc : Commute s t := Subtype.ext (mul_comm_of_mem_killSubgroup_torus I hT s.2 t.2)
          change (s * t) ^ m.1 = 1
          rw [hc.mul_pow, show s ^ m.1 = 1 from hs, show t ^ m.1 = 1 from ht, one_mul]
        inv_mem' := fun {s} hs => by
          change s⁻¹ ^ m.1 = 1
          rw [inv_pow, show s ^ m.1 = 1 from hs, inv_one] }
    have hm0 : m.1 ≠ 0 := fun h => m.2 (by rw [h, Nat.cast_zero])
    have hfin : Finite S₀ := finite_torsion I hT hm0
    let S := S₀.map (σ.comp (killSubgroup (k := k) I).subtype)
    have hSfin : Finite S := ((Set.toFinite (S₀ : Set (killSubgroup (k := k) I))).image (σ.comp (killSubgroup (k := k) I).subtype)).to_subtype
    have hSm : ∀ x ∈ S, x ^ m.1 = 1 := by
      rintro _ ⟨t, ht, rfl⟩
      rw [← map_pow, show t ^ m.1 = 1 from ht, map_one]
    have hcard : ((Nat.card S : ℕ) : k) ≠ 0 := fun h => by
      have hdvd := (ringChar.spec k _).1 h
      have hp0 : ringChar k ≠ 0 := fun h1 => Nat.card_pos.ne' (by rw [h1] at hdvd; exact Nat.eq_zero_of_zero_dvd hdvd)
      have _ : Fact (ringChar k).Prime := ⟨CharP.char_prime_of_ne_zero k hp0⟩
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := S) (ringChar k) hdvd
      exact m.2 ((ringChar.spec k _).2 (hx ▸ orderOf_dvd_of_pow_eq_one (Subtype.ext (hSm x x.2))))
    obtain ⟨v, h1, h2, h3⟩ := exists_conj_le_levi_of_index c (S := S) (N := N) (K := ⊥) (by rintro _ ⟨t, -, rfl⟩; exact hP t t.2) hN
      (by rintro _ ⟨t, -, rfl⟩; exact hTN t t.2) bot_le (by rwa [Subgroup.relIndex_bot_left])
    exact ⟨v, h1, h2, fun t ht h => h3 _ ⟨⟨t, ht⟩, Subtype.ext h, rfl⟩⟩) (fun m x hx => by
    have hxU : x ∈ uniSubgroup k k c := (killsIdeal_unipotent_iff k x).1 fun a ha => hx a fun y hy => (killsIdeal_unipotent_iff k y).2 hy.1 a ha
    have hlin : ∀ p q : WithConv (A →ₐ[k] k), (∀ y ∈ F m, y * p = q * y) → x * p = q * x := fun p q hpq => by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
      obtain ⟨a₁, h1⟩ := exists_eval_mul_mul 1 p b
      obtain ⟨a₂, h2⟩ := exists_eval_mul_mul q 1 b
      simp only [one_mul, mul_one] at h1 h2
      have h3 := hx (a₁ - a₂) fun y hy => by rw [map_sub, ← h1, ← h2, hpq y hy, sub_self]
      rw [map_sub, sub_eq_zero] at h3
      exact (h1 x).trans (h3.trans (h2 x).symm)
    exact ⟨hxU, fun n hn => hlin n n fun y hy => hy.2.1 n hn, fun t ht h => (conj_mem_levi_iff c hxU (hP t ht)).2 (hlin _ _ fun y hy =>
      (conj_mem_levi_iff c hy.1 (hP t ht)).1 (hy.2.2 t ht h))⟩)
  refine ⟨v, (hv ⟨1, by simp⟩).1, (hv ⟨1, by simp⟩).2.1, fun t ht => ?_⟩
  rw [← killsIdeal_levi_iff]
  intro b hb
  obtain ⟨a, ha⟩ := exists_eval_mul_mul v v⁻¹ b
  rw [ha]
  have h1 : f a ∈ I := mem_of_forall_torsion I hT fun s hs m hm hsm => by
    have h2 := (killsIdeal_levi_iff k _).2 ((hv ⟨m, hm⟩).2.2 s hs hsm) b hb
    rw [ha] at h2
    exact h2
  exact (mem_killSubgroup_iff _ _).1 ht _ h1

/-- **Extensions by linearly reductive groups, conjugation form.** Let `X ≤ P_c(k)` be closed and `N ≤ L_c(k)` a normal subgroup of `X` which contains all unipotent
elements of `X`. Then `X` is `U_c(k)`-conjugate to a subgroup of `L_c(k)`. -/
theorem exists_conj_le_levi_of_unipotent {X N : Subgroup (WithConv (A →ₐ[k] k))} (hXcl : IsZariskiClosedPoints X)
    (hXN : ∀ x ∈ X, ∀ n ∈ N, x * n * x⁻¹ ∈ N) (hu : ∀ x ∈ X, IsUnipotentPoint x → x ∈ N) (hX : X ≤ parSubgroup k k c) (hN : N ≤ leviSubgroup k k c) :
    ∃ r ∈ uniSubgroup k k c, ∀ x ∈ X, r * x * r⁻¹ ∈ leviSubgroup k k c := by
  set J := vanishingIdeal k A X
  let D := A ⧸ J
  let E := D ⧸ identityComponentIdeal k D
  let f : A →ₐc[k] D := Bialgebra.Quotient.mkBialgHom (R := k) J
  let g : D →ₐc[k] E := Bialgebra.Quotient.mkBialgHom (R := k) (identityComponentIdeal k D)
  let ρ := kPointsPullHom (k := k) f
  let τ := kPointsPullHom (k := k) g
  have hρX : ρ.range = X := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ hXcl _ (killsIdeal_kPointsPullHom_mk J y), fun hx => exists_kPointsPullHom_mk_eq J fun a ha => ha x hx⟩
  have hρ : ∀ y, ρ y ∈ X := fun y => hρX.le ⟨y, rfl⟩
  have hprime := (identityComponentIdeal_mem_minimalPrimes k D).1.1
  have hdom : IsDomain E := Ideal.Quotient.isDomain _
  obtain ⟨I, hT, hgen⟩ := exists_torus_mul_of_unipotent (k := k) (A := E) (M := N.comap (ρ.comp τ)) fun x hx =>
    hu _ (hρ _) (isUnipotentPoint_kPointsPullHom f (isUnipotentPoint_kPointsPullHom g hx))
  have := hT.isHopfIdeal
  have := hT.isDomain
  obtain ⟨v, hvU, hvN, hvT⟩ := exists_conj_le_levi_of_torus c I hT.isTorus (g.comp f) hN (fun t _ => hX (hρ (τ t))) (fun t _ => hXN _ (hρ (τ t)))
  refine exists_conj_of_conj c hvU ?_
  let Y := (killSubgroup (k := k) (identityComponentIdeal k D)).map ρ
  have hYX : Y ≤ X := by rintro _ ⟨y, -, rfl⟩; exact hρ y
  have hXY : ∀ x ∈ X, ∀ y ∈ Y, x * y * x⁻¹ ∈ Y := by
    rintro x hx _ ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := hρX.ge hx
    exact ⟨z * y * z⁻¹, (normal_killSubgroup_identityComponentIdeal (k := k) (B := D)).conj_mem y hy z, by simp⟩
  have hXNY : ∀ x ∈ X, ∀ y ∈ N ⊔ Y, x * y * x⁻¹ ∈ N ⊔ Y := fun x hx y hy => by
    have h1 : (N ⊔ Y).map (MulAut.conj x).toMonoidHom ≤ N ⊔ Y := by
      rw [Subgroup.map_sup]
      refine sup_le_sup ?_ ?_
      · rintro _ ⟨n, hn, rfl⟩; exact hXN x hx n hn
      · rintro _ ⟨n, hn, rfl⟩; exact hXY x hx n hn
    exact h1 ⟨y, hy, rfl⟩
  have hNYL : N ⊔ Y ≤ leviSubgroup k k (cocharConj v⁻¹ c) := by
    have hNL : ∀ n ∈ N, n ∈ leviSubgroup k k (cocharConj v⁻¹ c) := fun n hn => by
      rw [mem_levi_conj, inv_inv, hvN n hn, mul_inv_cancel_right]; exact hN hn
    refine sup_le hNL ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨e, rfl⟩ := exists_kPointsPullHom_mk_eq _ ((mem_killSubgroup_iff _ _).1 hy)
    obtain ⟨t, ht, m, hm, rfl⟩ := hgen e
    rw [map_mul, map_mul]
    refine mul_mem ?_ (hNL _ hm)
    rw [mem_levi_conj, inv_inv]
    exact hvT t ((mem_killSubgroup_iff _ _).2 ht)
  have hnormal : ((N ⊔ Y).comap ρ).Normal := ⟨fun y hy z => by
    change ρ (z * y * z⁻¹) ∈ N ⊔ Y
    rw [map_mul, map_mul, map_inv]
    exact hXNY _ (hρ z) _ hy⟩
  have hidx : (((N ⊔ Y).relIndex X : ℕ) : k) ≠ 0 := by
    have h1 := index_ne_zero_of_unipotent (k := k) (A := D) (M := (N ⊔ Y).comap ρ) (fun x hx => Subgroup.mem_sup_left (hu _ (hρ x) (isUnipotentPoint_kPointsPullHom f hx)))
      (fun y hy => Subgroup.mem_sup_right ⟨y, hy, rfl⟩)
    rwa [Subgroup.index_comap, hρX] at h1
  obtain ⟨w, hw, -, h1⟩ := exists_conj_le_levi_of_index (cocharConj v⁻¹ c) (S := X) (N := N ⊔ Y) (K := N ⊔ Y) (fun x hx => par_conj_of_uni c hvU (hX hx)) hNYL hXNY le_rfl hidx
  exact ⟨w, hw, h1⟩

end Main

end LinearlyReductiveExtension

/-! ### The theorems -/

open LinearlyReductiveExtension

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- **Extensions by linearly reductive groups.** Let `G = Spec A` be reductive, possibly disconnected, `X` a closed subgroup of `G(k)` and `N` a normal subgroup of `X`
which contains all unipotent elements of `X`. If `N` is `G`-completely reducible then so is `X`. -/
theorem isGCompletelyReducible_of_unipotent_le_normal (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {X N : Subgroup (WithConv (A →ₐ[k] k))}
    (hXcl : IsZariskiClosedPoints X) (hNX : N ≤ X) (hXN : ∀ x ∈ X, ∀ n ∈ N, x * n * x⁻¹ ∈ N) (hu : ∀ x ∈ X, IsUnipotentPoint x → x ∈ N)
    (hN : IsGCompletelyReducible k A (N.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  have := isReduced_of_isReductive hred
  refine isGCompletelyReducible_of_forall_conj_le_leviSubgroup fun c hXc => ?_
  obtain ⟨u, huU, huN⟩ := exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible hred c (hNX.trans hXc) hN
  obtain ⟨r, hr, h⟩ := exists_conj_of_conj c (inv_mem huU) (X := X) (exists_conj_le_levi_of_unipotent _ hXcl hXN hu
    (fun x hx => par_conj_of_uni c (inv_mem huU) (hXc hx)) (fun n hn => by rw [mem_levi_conj]; simpa only [inv_inv] using huN n hn))
  exact ⟨r, hr, by rintro _ ⟨x, hx, rfl⟩; exact h x hx⟩

/-- **Extensions by finite groups of order prime to the characteristic.** Let `G = Spec A` be reductive, possibly disconnected, `X` a subgroup of `G(k)`, not
necessarily closed, and `N` a normal subgroup of `X` of finite index not divisible by the characteristic. If `N` is `G`-completely reducible then so is `X`. -/
theorem isGCompletelyReducible_of_relIndex_ne_zero (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {X N : Subgroup (WithConv (A →ₐ[k] k))}
    (hNX : N ≤ X) (hXN : ∀ x ∈ X, ∀ n ∈ N, x * n * x⁻¹ ∈ N) (hidx : ((N.relIndex X : ℕ) : k) ≠ 0)
    (hN : IsGCompletelyReducible k A (N.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  have := isReduced_of_isReductive hred
  refine isGCompletelyReducible_of_forall_conj_le_leviSubgroup fun c hXc => ?_
  obtain ⟨u, huU, huN⟩ := exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible hred c (hNX.trans hXc) hN
  obtain ⟨w, hw, -, h1⟩ := exists_conj_le_levi_of_index (cocharConj (u⁻¹)⁻¹ c) (S := X) (N := N) (K := N) (fun x hx => par_conj_of_uni c (inv_mem huU) (hXc hx))
    (fun n hn => by rw [mem_levi_conj]; simpa only [inv_inv] using huN n hn) hXN le_rfl hidx
  obtain ⟨r, hr, h⟩ := exists_conj_of_conj c (inv_mem huU) (X := X) ⟨w, hw, h1⟩
  exact ⟨r, hr, by rintro _ ⟨x, hx, rfl⟩; exact h x hx⟩

variable (k A) in
/-- **The named proposition `GCROfNormalGCRFiniteQuotient k A` holds.** -/
theorem gcrOfNormalGCRFiniteQuotient : GCROfNormalGCRFiniteQuotient k A := fun hred _ _ _ _ hNH hHN hidx hN =>
  isGCompletelyReducible_of_relIndex_ne_zero hred hNH hHN hidx hN

end GroupScheme
end AlgebraicGeometry
