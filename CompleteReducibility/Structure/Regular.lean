import CompleteReducibility.Structure.Roots
import CompleteReducibility.Structure.TorusCent

/-!
# Regular cocharacters and Borel subgroups containing a maximal torus

`k` is an algebraically closed field, `G = Spec A` a connected reductive group (`A` a commutative
Hopf domain of finite type) and `T = Spec (A ⧸ I)` a maximal torus of `G`.

## Main results

* `isSolvable_dynamicParabolic_of_levi_isTorus`: `P_G(c)` is solvable if `L_G(c)` is a torus.
* `isBorelIdeal_dynamicParabolicIdeal_of_weyl_le_two`: if `W(G, T)` has at most two elements and
  `L_G(c) = T`, then `P_G(c)` is a Borel subgroup.
* `leviWeyl_le_two`, `exists_ne_one_mem_leviWeyl`: for a root `α`, the Weyl group of the Levi
  subgroup `L_G(cα) ⊇ T` attached to `α` (whose roots are the roots with a nonzero multiple in
  `ℤ α`) has exactly two elements.
* `isBorelIdeal_dynamicParabolicIdeal_of_isRegularCochar`: `P_G(c)` is a Borel subgroup for every
  regular cocharacter `c` through `T`.
* `regularCochar`: every Borel subgroup `B ⊇ T` is `P_G(c)` for a cocharacter `c` with
  `L_G(c) = T`, and then `P_G(-c)` is a Borel subgroup.
* `cocharConj`, `dynamicParabolicIdeal_cocharConj`, `dynamicLeviIdeal_cocharConj`: conjugate
  cocharacters and their parabolic and Levi subgroups.
* `exists_weyl_reflection`: for a root `α` there is `s ∈ W(G, T)` of order two with `s • α = -α`
  fixing the `y ∈ Y(T)` with `⟨α, y⟩ = 0`, and `⟨α, y⟩ (x - s • x) = ⟨x, y - s • y⟩ α`.
* `exists_weyl_reflection_formula`: if moreover `⟨α, y⟩ = 1` for some `y ∈ Y(T)`, then
  `s • x = x - ⟨x, a⟩ α` with `a ∈ Y(T)`, `⟨α, a⟩ = 2`.

Not proved here: that `⟨x, y - s • y⟩ / ⟨α, y⟩` is an integer for every root `α` (integrality of
the coroot); see `hasReflections` in `CompleteReducibility.Structure.Reflections`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### Solvability of `P_G(c)` when `L_G(c)` is a torus -/

section Solvable

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- If `L_G(c)` is a torus then the group `P_G(c)(k)` is solvable: it is an extension of the
commutative group `L_G(c)(k)` by the group `U_G(c)(k)` of a unipotent group. -/
theorem isSolvable_dynamicParabolic_of_levi_isTorus [_root_.IsReduced A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hL : IsTorus k ((Spec ↧(A ⧸ dynamicLeviIdeal k A c)).asOver (Spec ↧k))) :
    Group.IsSolvable (WithConv ((A ⧸ dynamicParabolicIdeal k A c) →ₐ[k] k)) := by
  have _ : Algebra.FiniteType k (A ⧸ dynamicUnipotentIdeal k A c) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have _ : IsDomain (A ⧸ dynamicUnipotentIdeal k A c) := isDomain_dynamicUnipotent c
  have hUs : Group.IsSolvable (WithConv ((A ⧸ dynamicUnipotentIdeal k A c) →ₐ[k] k)) :=
    isSolvable_of_isUnipotent (isUnipotent_dynamicUnipotent c)
  let E := Spec.mapMulEquiv (R := k) (S := A) (T := k)
  let pU := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k)
    (dynamicUnipotentIdeal k A c))
  let pP := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k)
    (dynamicParabolicIdeal k A c))
  have hUr : Group.IsSolvable pU.range :=
    Group.isSolvable_of_surjective pU.rangeRestrict_surjective
  -- the kernel of the limit map is solvable
  have hK : Group.IsSolvable (limitRetract k A c).ker := by
    let φ : (limitRetract k A c).ker →* pU.range :=
      ((E.symm.toMonoidHom.comp (dynamicParabolic k A c).subtype).comp
        (limitRetract k A c).ker.subtype).codRestrict pU.range fun x => by
        have h1 : x.1.1 ∈ dynamicUnipotent k A c := ⟨x.1, x.2, rfl⟩
        have h2 : E (E.symm x.1.1) ∈ dynamicUnipotent k A c := by
          rw [MulEquiv.apply_symm_apply]; exact h1
        have h3 := (mem_dynamicUnipotent_mapMulEquiv_iff k A c _).mp h2
        exact exists_kPointsPullHom_mk_eq _ ((killsIdeal_unipotent_iff k _).mpr h3)
    have hφ : Function.Injective φ := fun x y hxy => by
      have h1 : E.symm x.1.1 = E.symm y.1.1 := congrArg Subtype.val hxy
      exact Subtype.ext (Subtype.ext (E.symm.injective h1))
    exact Group.isSolvable_of_isSolvable_injective hφ
  -- the Levi subgroup is commutative
  have hLs : Group.IsSolvable (dynamicLevi k A c) := by
    refine Group.isSolvable_of_comm fun x y => Subtype.ext ?_
    have hx : KillsIdeal k A (dynamicLeviIdeal k A c) (E.symm x.1) :=
      (killsIdeal_levi_iff k _).mpr ((mem_dynamicLevi_mapMulEquiv_iff k A c _).mp
        (by rw [MulEquiv.apply_symm_apply]; exact x.2))
    have hy : KillsIdeal k A (dynamicLeviIdeal k A c) (E.symm y.1) :=
      (killsIdeal_levi_iff k _).mpr ((mem_dynamicLevi_mapMulEquiv_iff k A c _).mp
        (by rw [MulEquiv.apply_symm_apply]; exact y.2))
    have h := mul_comm_of_killsIdeal_isTorus _ hL hx hy
    rw [← map_mul, ← map_mul] at h
    exact E.symm.injective h
  have hPs : Group.IsSolvable (dynamicParabolic k A c) :=
    Group.isSolvable_of_ker_le_range (limitRetract k A c).ker.subtype (limitRetract k A c)
      (fun x hx => ⟨⟨x, hx⟩, rfl⟩)
  let ψ : WithConv ((A ⧸ dynamicParabolicIdeal k A c) →ₐ[k] k) →* dynamicParabolic k A c :=
    (E.toMonoidHom.comp pP).codRestrict _ fun x =>
      (mem_dynamicParabolic_mapMulEquiv_iff k A c _).mpr
        ((killsIdeal_parabolic_iff k _).mp (killsIdeal_kPointsPullHom_mk _ x))
  have hψ : Function.Injective ψ := fun x y hxy =>
    kPointsPullHom_mk_injective _ (E.injective (congrArg Subtype.val hxy))
  exact Group.isSolvable_of_isSolvable_injective hψ

end Solvable

/-! ### Cocharacters of subgroups: opposite cocharacters and the dynamic ideals -/

section Restrict

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

omit [IsAlgClosed k] in
/-- `L_G(-c) = L_G(c)`. -/
lemma dynamicLeviIdeal_neg (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    dynamicLeviIdeal k A c.neg = dynamicLeviIdeal k A c := by
  unfold dynamicLeviIdeal
  congr 1
  ext x
  constructor
  · rintro ⟨a, n, hn, rfl⟩
    exact ⟨a, -n, neg_ne_zero.mpr hn, dynCoeff_neg c n a⟩
  · rintro ⟨a, n, hn, rfl⟩
    exact ⟨a, -n, neg_ne_zero.mpr hn, by rw [dynCoeff_neg, neg_neg]⟩

variable (J : Ideal A) [J.IsHopfIdeal k]

omit [IsAlgClosed k] in
/-- If `c` factors through `H = Spec (A ⧸ J)` then so does `-c`. -/
lemma CocharFactorsThrough.neg {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (hc : CocharFactorsThrough J c) : CocharFactorsThrough J c.neg := fun a ha => by
  rw [cocharAlg_neg, AlgHom.comp_apply, hc a ha, map_zero]

omit [IsAlgClosed k] in
/-- Restriction to a subgroup commutes with passing to the opposite cocharacter. -/
lemma cocharRestrict_neg (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough J c) :
    cocharRestrict J c.neg (CocharFactorsThrough.neg J hc) = (cocharRestrict J c hc).neg := by
  have halg : cocharAlg k (cocharRestrict J c.neg (CocharFactorsThrough.neg J hc)) =
      cocharAlg k (cocharRestrict J c hc).neg := by
    apply AlgHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [cocharAlg_cocharRestrict, cocharAlg_neg, cocharAlg_neg, AlgHom.comp_apply,
      AlgHom.comp_apply, cocharAlg_cocharRestrict]
  apply Cocharacter.ext k
  rw [← mapMulEquiv_cocharAlg k, ← mapMulEquiv_cocharAlg k (cocharRestrict J c hc).neg, halg]

omit [IsAlgClosed k] in
/-- `U_H(c) ⊆ U_G(c)` for a cocharacter `c` of the closed subgroup `H = Spec (A ⧸ J)`. -/
lemma dynamicUnipotentIdeal_le_comap_cocharRestrict
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough J c) :
    dynamicUnipotentIdeal k A c ≤
      (dynamicUnipotentIdeal k (A ⧸ J) (cocharRestrict J c hc)).comap (Ideal.Quotient.mk J) := by
  unfold dynamicUnipotentIdeal
  rw [Ideal.span_le]
  rintro _ (⟨a, n, hn, rfl⟩ | ⟨a, rfl⟩)
  · rw [SetLike.mem_coe, Ideal.mem_comap, ← dynCoeff_cocharRestrict J c hc n a]
    exact Ideal.subset_span (Or.inl ⟨_, n, hn, rfl⟩)
  · rw [SetLike.mem_coe, Ideal.mem_comap, map_sub, ← dynCoeff_cocharRestrict J c hc 0 a]
    exact Ideal.subset_span (Or.inr ⟨Ideal.Quotient.mk J a, rfl⟩)

omit [IsAlgClosed k] in
/-- `L_H(c) = H ∩ L_G(c)` as schemes, for a cocharacter `c` of the closed subgroup
`H = Spec (A ⧸ J)`. -/
lemma map_mk_dynamicLeviIdeal
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough J c) :
    Ideal.map (Ideal.Quotient.mk J) (dynamicLeviIdeal k A c) =
      dynamicLeviIdeal k (A ⧸ J) (cocharRestrict J c hc) := by
  unfold dynamicLeviIdeal
  rw [Ideal.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨a, n, hn, rfl⟩, rfl⟩
    exact ⟨Ideal.Quotient.mk J a, n, hn, (dynCoeff_cocharRestrict J c hc n a).symm⟩
  · rintro ⟨y, n, hn, rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨_, ⟨a, n, hn, rfl⟩, (dynCoeff_cocharRestrict J c hc n a).symm⟩

end Restrict

/-! ### Groups whose Weyl group has at most two elements -/

section RankOneCore

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

omit [Algebra.FiniteType k A] [IsDomain A] in
/-- Transport of the torus property along an equality of ideals. -/
lemma isTorus_quotient_of_eq {I J : Ideal A} [I.IsHopfIdeal k] [J.IsHopfIdeal k] (h : I = J)
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) :
    IsTorus k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) := by
  subst h; exact hT

/-- If the Weyl group of the maximal torus `T` has at most two elements, `B₁ ⊆ P_G(c)` and
`B₂ ⊆ P_G(-c)` are Borel subgroups containing `T`, and the closed subgroup `V` lies in `B₁` and
`B₂`, then `V` lies in every Borel subgroup containing `T`. -/
lemma le_of_borel_of_weyl_le_two
    {I : Ideal A} (hT : IsMaxTorusIdeal k A I)
    (hW : ∀ n n' : WithConv (A →ₐ[k] k), n ∈ normalizerPoints k I → n' ∈ normalizerPoints k I →
      KillsIdeal k A I n ∨ KillsIdeal k A I n' ∨ KillsIdeal k A I (n⁻¹ * n'))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    {I₁ I₂ I₃ : Ideal A} (hB₁ : IsBorelIdeal k A I₁) (hB₂ : IsBorelIdeal k A I₂)
    (hB₃ : IsBorelIdeal k A I₃) (h1I : I₁ ≤ I) (h2I : I₂ ≤ I) (h3I : I₃ ≤ I)
    (hle₁ : I₁ ≤ dynamicParabolicIdeal k A c) (hle₂ : I₂ ≤ dynamicParabolicIdeal k A c.neg)
    (V : Ideal A) [_root_.IsReduced (A ⧸ V)] (hV1 : I₁ ≤ V) (hV2 : I₂ ≤ V) : I₃ ≤ V := by
  obtain ⟨h1_hopf, h1_dom, h1_solv, _⟩ := id hB₁
  have hmem₁ : ∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A I₁ x ↔ x ∈ killSubgroup (k := k) I₁ :=
    fun x => (mem_killSubgroup_iff I₁ x).symm
  obtain ⟨n, hn, hn3⟩ := exists_normalizerPoints_conj_borel hT hB₁ hB₃ h1I h3I
  obtain ⟨n', hn', hn2⟩ := exists_normalizerPoints_conj_borel hT hB₁ hB₂ h1I h2I
  obtain ⟨_, _, _, hk3, _, _⟩ := conj_hopfIdeal_properties n I₁
  obtain ⟨_, _, _, hk2, _, _⟩ := conj_hopfIdeal_properties n' I₁
  rw [hn3] at hk3
  rw [hn2] at hk2
  refine le_of_forall_killsIdeal (k := k) _ _ fun x hx => ?_
  have hx1 : KillsIdeal k A I₁ x := fun a ha => hx a (hV1 ha)
  have hx2 : KillsIdeal k A I₂ x := fun a ha => hx a (hV2 ha)
  rw [hk3]
  rcases hW n n' hn hn' with h | h | h
  · have hnB : KillsIdeal k A I₁ n := fun a ha => h a (h1I ha)
    rw [hmem₁] at hnB hx1 ⊢
    exact mul_mem (mul_mem (inv_mem hnB) hx1) hnB
  · -- then `B₂ = B₁`, so `B₁ = G`
    have hnB : KillsIdeal k A I₁ n' := fun a ha => h a (h1I ha)
    obtain ⟨h2_hopf, h2_dom, _, _⟩ := id hB₂
    have h12 : I₁ ≤ I₂ := le_of_forall_killsIdeal (k := k) _ _ fun y hy => by
      have h3 := (hk2 y).mp hy
      rw [hmem₁] at hnB h3 ⊢
      have e : y = n' * (n'⁻¹ * y * n') * n'⁻¹ := by group
      rw [e]
      exact mul_mem (mul_mem hnB h3) (inv_mem hnB)
    have hbot : I₁ = ⊥ := eq_bot_of_le_dynamic_factors c I₁
      (hle₁.trans (dynamicParabolicIdeal_le_dynamicUnipotentIdeal k A c))
      (h12.trans (hle₂.trans (dynamicParabolicIdeal_le_dynamicUnipotentIdeal k A c.neg)))
      (hle₁.trans (dynamicParabolicIdeal_le_dynamicLeviIdeal k A c))
    intro a ha
    rw [hbot] at ha
    rw [(Ideal.mem_bot.mp ha), map_zero]
  · have ht : KillsIdeal k A I₁ (n⁻¹ * n') := fun a ha => h a (h1I ha)
    have h3 := (hk2 x).mp hx2
    rw [hmem₁] at ht h3 ⊢
    have e : n⁻¹ * x * n = (n⁻¹ * n') * (n'⁻¹ * x * n') * (n⁻¹ * n')⁻¹ := by group
    rw [e]
    exact mul_mem (mul_mem ht h3) (inv_mem ht)

/-- If `P_G(c) ⊇ U_G(-c)` then `P_G(c) = G`. -/
lemma dynamicParabolicIdeal_eq_bot_of_le_neg (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (h : dynamicParabolicIdeal k A c ≤ dynamicUnipotentIdeal k A c.neg) :
    dynamicParabolicIdeal k A c = ⊥ := by
  have _ : IsDomain (A ⧸ dynamicParabolicIdeal k A c) := isDomain_dynamicParabolic c
  exact eq_bot_of_le_dynamic_factors c _
    (dynamicParabolicIdeal_le_dynamicUnipotentIdeal k A c) h
    (dynamicParabolicIdeal_le_dynamicLeviIdeal k A c)

omit [Algebra.FiniteType k A] [IsDomain A] in
/-- If every element of `A` with counit zero maps into the ideal of `U_H(-c)` (that is, `U_H(-c)`
is trivial), then `P_H(c) ⊇ U_H(-c)`; here `H = Spec (A ⧸ J)`. -/
lemma dynamicParabolicIdeal_cocharRestrict_le_neg
    (J : Ideal A) [J.IsHopfIdeal k]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough J c)
    (htriv : ∀ a : A, Coalgebra.counit (R := k) a = 0 → Ideal.Quotient.mk J a ∈
      dynamicUnipotentIdeal k (A ⧸ J) (cocharRestrict J c.neg (CocharFactorsThrough.neg J hc))) :
    dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hc) ≤
      dynamicUnipotentIdeal k (A ⧸ J) (cocharRestrict J c hc).neg := by
  rw [← cocharRestrict_neg J c hc]
  intro z hz
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  have h0 : Coalgebra.counit (R := k) (Ideal.Quotient.mk J a) = 0 :=
    Submodule.IsCoideal.counit_eq_zero
      (I := (dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hc)).restrictScalars k) hz
  rw [Bialgebra.Quotient.counit_mk] at h0
  exact htriv a h0

omit [IsDomain A] in
/-- If `H = Spec (A ⧸ J)` is a connected closed subgroup of `G` containing the image of `c` and
`U_H(-c)` is trivial, then `H ⊆ P_G(c)`. -/
lemma dynamicParabolicIdeal_le_of_dynamicUnipotent_neg_trivial
    (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough J c)
    (htriv : ∀ a : A, Coalgebra.counit (R := k) a = 0 → Ideal.Quotient.mk J a ∈
      dynamicUnipotentIdeal k (A ⧸ J) (cocharRestrict J c.neg (CocharFactorsThrough.neg J hc))) :
    dynamicParabolicIdeal k A c ≤ J := by
  have _ : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  have hPbot : dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hc) = ⊥ := by
    apply dynamicParabolicIdeal_eq_bot_of_le_neg (k := k)
    exact dynamicParabolicIdeal_cocharRestrict_le_neg J c hc htriv
  intro a ha
  have h := dynamicParabolicIdeal_le_comap_cocharRestrict J c hc ha
  rw [Ideal.mem_comap, hPbot, Ideal.mem_bot] at h
  exact Ideal.Quotient.eq_zero_iff_mem.mp h

/-- **Regular cocharacters give Borel subgroups when the Weyl group has order at most two.**
Let `G` be connected reductive with maximal torus `T`, and suppose that of any two elements of
`N_G(T)(k)`, one lies in `T(k)` or they agree modulo `T(k)`. If `c` is a cocharacter with
`L_G(c) = T`, then `P_G(c)` is a Borel subgroup of `G`. -/
theorem isBorelIdeal_dynamicParabolicIdeal_of_weyl_le_two
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {I : Ideal A} (hT : IsMaxTorusIdeal k A I)
    (hW : ∀ n n' : WithConv (A →ₐ[k] k), n ∈ normalizerPoints k I → n' ∈ normalizerPoints k I →
      KillsIdeal k A I n ∨ KillsIdeal k A I n' ∨ KillsIdeal k A I (n⁻¹ * n'))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hL : dynamicLeviIdeal k A c = I) :
    IsBorelIdeal k A (dynamicParabolicIdeal k A c) := by
  have _ : I.IsHopfIdeal k := hT.isHopfIdeal
  have _ : IsDomain (A ⧸ I) := hT.isDomain
  have hLtor : IsTorus k ((Spec ↧(A ⧸ dynamicLeviIdeal k A c)).asOver (Spec ↧k)) :=
    isTorus_quotient_of_eq hL.symm hT.isTorus
  have hLtor' : IsTorus k ((Spec ↧(A ⧸ dynamicLeviIdeal k A c.neg)).asOver (Spec ↧k)) :=
    isTorus_quotient_of_eq (dynamicLeviIdeal_neg c).symm hLtor
  have _ : IsDomain (A ⧸ dynamicParabolicIdeal k A c) := isDomain_dynamicParabolic c
  have _ : IsDomain (A ⧸ dynamicParabolicIdeal k A c.neg) := isDomain_dynamicParabolic c.neg
  obtain ⟨I₁, hB₁, hle₁⟩ := exists_borelIdeal_le_of_solvable (k := k)
    (dynamicParabolicIdeal k A c) (isSolvable_dynamicParabolic_of_levi_isTorus c hLtor)
  obtain ⟨I₂, hB₂, hle₂⟩ := exists_borelIdeal_le_of_solvable (k := k)
    (dynamicParabolicIdeal k A c.neg) (isSolvable_dynamicParabolic_of_levi_isTorus c.neg hLtor')
  have h1I : I₁ ≤ I := hle₁.trans ((dynamicParabolicIdeal_le_dynamicLeviIdeal k A c).trans hL.le)
  have h2I : I₂ ≤ I := hle₂.trans ((dynamicParabolicIdeal_le_dynamicLeviIdeal k A c.neg).trans
    ((dynamicLeviIdeal_neg c).le.trans hL.le))
  obtain ⟨h1_hopf, h1_dom, h1_solv, _⟩ := id hB₁
  have _ : Algebra.FiniteType k (A ⧸ I₁) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I₁) Ideal.Quotient.mk_surjective
  have hc : CocharFactorsThrough I c :=
    cocharFactorsThrough_of_dynamicLeviIdeal_le c hT hL.le
  have hc₁ : CocharFactorsThrough I₁ c := fun a ha => hc a (h1I ha)
  -- `V = U_{B₁}(-c)`
  obtain ⟨K, hK⟩ : ∃ K : Ideal (A ⧸ I₁), K = dynamicUnipotentIdeal k (A ⧸ I₁)
      (cocharRestrict I₁ c.neg (CocharFactorsThrough.neg I₁ hc₁)) := ⟨_, rfl⟩
  have hK_hopf : K.IsHopfIdeal k := hK ▸ inferInstance
  have hK_dom : IsDomain ((A ⧸ I₁) ⧸ K) := by subst hK; exact isDomain_dynamicUnipotent _
  have hK_unip : IsUnipotent k ((Spec ↧((A ⧸ I₁) ⧸ K)).asOver (Spec ↧k)) := by
    subst hK; exact isUnipotent_dynamicUnipotent _
  have hK2 : I₂ ≤ Ideal.comap (Ideal.Quotient.mk I₁) K := by
    rw [hK]
    exact hle₂.trans ((dynamicParabolicIdeal_le_dynamicUnipotentIdeal k A c.neg).trans
      (dynamicUnipotentIdeal_le_comap_cocharRestrict I₁ c.neg _))
  obtain ⟨hV_hopf, eV, _⟩ := comap_mk_hopfIdeal_properties (k := k) I₁ K
  have hV_dom : IsDomain (A ⧸ Ideal.comap (Ideal.Quotient.mk I₁) K) :=
    Function.Injective.isDomain eV.toAlgEquiv.toRingEquiv.toRingHom eV.toAlgEquiv.injective
  have hV_unip : IsUnipotent k ((Spec ↧(A ⧸ Ideal.comap (Ideal.Quotient.mk I₁) K)).asOver
      (Spec ↧k)) := by
    have : IsClosedImmersion (ofBialgHom eV.symm.toBialgHom).left :=
      isClosedImmersion_ofBialgHom_of_surjective _ eV.symm.surjective
    exact isUnipotent_of_closedImmersion (ofBialgHom eV.symm.toBialgHom) hK_unip
  have hV1 : I₁ ≤ Ideal.comap (Ideal.Quotient.mk I₁) K := fun a ha => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact zero_mem _
  have htriv := luna_unipotent_eq_trivial_of_isReductive hred I hT.isTorus hT.forall_eq _
    hV_unip fun I₃ hB₃ h3I =>
      le_of_borel_of_weyl_le_two hT hW c hB₁ hB₂ hB₃ h1I h2I h3I hle₁ hle₂ _ hV1 hK2
  have hle : dynamicParabolicIdeal k A c ≤ I₁ :=
    dynamicParabolicIdeal_le_of_dynamicUnipotent_neg_trivial I₁ c hc₁ fun a ha => by
      have h : a ∈ Ideal.comap (Ideal.Quotient.mk I₁) K := by
        rw [htriv, RingHom.mem_ker]; exact ha
      rw [← hK]; exact h
  have e : I₁ = dynamicParabolicIdeal k A c := le_antisymm hle₁ hle
  exact e ▸ hB₁

end RankOneCore

/-! ### A lattice lemma: finite groups fixing a hyperplane -/

section ReflLattice

variable {W Y : Type*} [Group W] [AddCommGroup Y] [DistribMulAction W Y]

/-- If `w` fixes `w • y - y` then `w ^ m • y = y + m • (w • y - y)`. -/
lemma pow_smul_eq_add_nsmul (w : W) (y : Y) (h : w • (w • y - y) = w • y - y) (m : ℕ) :
    w ^ m • y = y + m • (w • y - y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_smul, ih, smul_add, smul_comm w m, h, succ_nsmul]
    abel

variable (ev : Y →+ ℤ)

/-- An element of finite order fixing `ker ev` pointwise and preserving `ev` acts trivially on a
torsion-free group `Y`. -/
lemma smul_eq_self_of_ev_smul_eq (htf : ∀ (n : ℕ) (y : Y), n ≠ 0 → n • y = 0 → y = 0)
    {w : W} (hw : IsOfFinOrder w)
    (hfix : ∀ y : Y, ev y = 0 → w • y = y) (hev : ∀ y : Y, ev (w • y) = ev y) (y : Y) :
    w • y = y := by
  have h1 : w • (w • y - y) = w • y - y := hfix _ (by rw [map_sub, hev, sub_self])
  have h2 := pow_smul_eq_add_nsmul w y h1 (orderOf w)
  rw [pow_orderOf_eq_one, one_smul, left_eq_add] at h2
  exact sub_eq_zero.mp (htf _ _ hw.orderOf_pos.ne' h2)

/-- An element of finite order fixing `ker ev` pointwise multiplies `ev` by `1` or by `-1`. -/
lemma ev_smul_eq_or_eq_neg {w : W} (hw : IsOfFinOrder w)
    (hfix : ∀ y : Y, ev y = 0 → w • y = y) :
    (∀ y : Y, ev (w • y) = ev y) ∨ (∀ y : Y, ev (w • y) = -ev y) := by
  by_cases h0 : ∀ y : Y, ev y = 0
  · left; intro y; rw [h0, h0]
  push Not at h0
  obtain ⟨y₀, hy₀⟩ := h0
  have star : ∀ y : Y, ev y₀ * ev (w • y) = ev (w • y₀) * ev y := by
    intro y
    have h1 := hfix (ev y₀ • y - ev y • y₀) (by
      rw [map_sub, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self])
    have h2 := congrArg ev h1
    rw [smul_sub, smul_comm, smul_comm w (ev y) y₀, map_sub, map_sub, map_zsmul, map_zsmul,
      map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h2
    linarith
  have hpow : ∀ (m : ℕ) (y : Y), ev y₀ ^ m * ev (w ^ m • y) = ev (w • y₀) ^ m * ev y := by
    intro m
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      calc ev y₀ ^ (m + 1) * ev (w ^ (m + 1) • y)
          = ev y₀ ^ m * (ev y₀ * ev (w • (w ^ m • y))) := by
            rw [pow_succ' w, mul_smul]; ring
        _ = ev y₀ ^ m * (ev (w • y₀) * ev (w ^ m • y)) := by rw [star]
        _ = ev (w • y₀) * (ev y₀ ^ m * ev (w ^ m • y)) := by ring
        _ = ev (w • y₀) ^ (m + 1) * ev y := by rw [ih]; ring
  have h3 := hpow (orderOf w) y₀
  rw [pow_orderOf_eq_one, one_smul] at h3
  have h4 : ev y₀ ^ orderOf w = ev (w • y₀) ^ orderOf w := mul_right_cancel₀ hy₀ h3
  have h5 : (ev y₀).natAbs = (ev (w • y₀)).natAbs := by
    have := congrArg Int.natAbs h4
    rw [Int.natAbs_pow, Int.natAbs_pow] at this
    exact Nat.pow_left_injective hw.orderOf_pos.ne' this
  rcases Int.natAbs_eq_natAbs_iff.mp h5 with h | h
  · left; intro y
    have := star y
    rw [← h] at this
    exact mul_left_cancel₀ hy₀ this
  · right; intro y
    have := star y
    have h' : ev (w • y₀) = -ev y₀ := by rw [h, neg_neg]
    rw [h', neg_mul, ← mul_neg] at this
    exact mul_left_cancel₀ hy₀ this

/-- Let a finite group `W` act faithfully on a torsion-free group `Y`, and let `S` be a subgroup
all of whose elements fix the kernel of `ev : Y → ℤ` pointwise. Then `S` has at most two
elements. -/
theorem eq_one_or_eq_one_or_eq_of_fix_ker [Finite W] [FaithfulSMul W Y]
    (htf : ∀ (n : ℕ) (y : Y), n ≠ 0 → n • y = 0 → y = 0) (S : Subgroup W)
    (hfix : ∀ w ∈ S, ∀ y : Y, ev y = 0 → w • y = y) {w w' : W} (hw : w ∈ S) (hw' : w' ∈ S) :
    w = 1 ∨ w' = 1 ∨ w = w' := by
  have triv : ∀ v ∈ S, (∀ y : Y, ev (v • y) = ev y) → v = 1 := fun v hv h =>
    FaithfulSMul.eq_of_smul_eq_smul (α := Y) fun y => by
      rw [one_smul]
      exact smul_eq_self_of_ev_smul_eq ev htf (isOfFinOrder_of_finite v) (hfix v hv) h y
  rcases ev_smul_eq_or_eq_neg ev (isOfFinOrder_of_finite w) (hfix w hw) with h | h
  · exact Or.inl (triv w hw h)
  rcases ev_smul_eq_or_eq_neg ev (isOfFinOrder_of_finite w') (hfix w' hw') with h' | h'
  · exact Or.inr (Or.inl (triv w' hw' h'))
  refine Or.inr (Or.inr ?_)
  have h1 : w⁻¹ * w' = 1 := triv _ (S.mul_mem (S.inv_mem hw) hw') fun y => by
    have h2 := h (w⁻¹ • w' • y)
    rw [smul_inv_smul, h'] at h2
    rw [mul_smul]
    linarith
  exact (inv_mul_eq_one.mp h1)

end ReflLattice

/-! ### The Weyl group of the Levi subgroup attached to a character -/

section WeylRankOne

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

/-- Let `c` be a cocharacter through the torus `T` such that every root vanishing on `c` has a
nonzero multiple in `ℤ α`. Then the elements of `W(L_G(c), T)` fix every `y ∈ Y(T)` with
`⟨α, y⟩ = 0`. -/
theorem smul_eq_self_of_mem_leviWeyl (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (α : CharLattice k I) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I c)
    (hroot : ∀ β ∈ rootSet I hT, cocharLatticeOf I c hc β = 0 →
      ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α)
    {w : WeylGroup k I} (hw : w ∈ leviWeyl k I (dynamicLeviIdeal k A c))
    (y : CocharLattice k I) (hy : y α = 0) : w • y = y := by
  obtain ⟨c', hc', rfl⟩ := exists_cocharLatticeOf_eq I hT y
  have hle : dynamicLeviIdeal k A c' ≤ dynamicLeviIdeal k A c :=
    (dynamicLeviIdeal_le_dynamicLeviIdeal_iff I hT c' c hc' hc).mpr fun β hβ h => by
      obtain ⟨m, n, hm, hmn⟩ := hroot β hβ h
      have h1 := congrArg (cocharLatticeOf I c' hc') hmn
      rw [map_zsmul, map_zsmul, hy, smul_zero, smul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left hm
  have h2 := leviWeyl_mono (I := I) hle hw
  rw [leviWeyl_dynamicLeviIdeal_eq_stabilizer I hT c' hc'] at h2
  exact MulAction.mem_stabilizer_iff.mp h2

/-- With `c` as in `smul_eq_self_of_mem_leviWeyl`, the group `W(L_G(c), T)` has at most two
elements. -/
theorem leviWeyl_le_two (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (α : CharLattice k I) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I c)
    (hroot : ∀ β ∈ rootSet I hT, cocharLatticeOf I c hc β = 0 →
      ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α)
    {w w' : WeylGroup k I} (hw : w ∈ leviWeyl k I (dynamicLeviIdeal k A c))
    (hw' : w' ∈ leviWeyl k I (dynamicLeviIdeal k A c)) : w = 1 ∨ w' = 1 ∨ w = w' := by
  have _ : Finite (WeylGroup k I) := finite_weylGroup I hT
  have _ : FaithfulSMul (WeylGroup k I) (CocharLattice k I) :=
    faithfulSMul_weylGroup_cocharLattice I hT
  let ev : CocharLattice k I →+ ℤ :=
    { toFun := fun y => y α, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine eq_one_or_eq_one_or_eq_of_fix_ker ev (fun n y hn h => ?_)
    (leviWeyl k I (dynamicLeviIdeal k A c))
    (fun v hv y hy => smul_eq_self_of_mem_leviWeyl I hT α c hc hroot hv y hy) hw hw'
  ext x
  have h1 : n • y x = 0 := DFunLike.congr_fun h x
  rw [nsmul_eq_mul] at h1
  exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hn)

/-- Let `H = Spec (A ⧸ J)` be a closed subgroup of the connected reductive group `G` containing
the maximal torus `T`, and suppose that the image of `N_G(T)(k) ∩ H(k)` in `W(G, T)` has at most
two elements. Then of any two elements of `N_H(T)(k)`, one lies in `T(k)` or they agree modulo
`T(k)`. -/
theorem normalizerPoints_map_mk_le_two
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)] (hJI : J ≤ I)
    (h2 : ∀ w w' : WeylGroup k I, w ∈ leviWeyl k I J → w' ∈ leviWeyl k I J →
      w = 1 ∨ w' = 1 ∨ w = w')
    (n n' : WithConv ((A ⧸ J) →ₐ[k] k))
    (hn : n ∈ normalizerPoints k (I.map (Ideal.Quotient.mk J)))
    (hn' : n' ∈ normalizerPoints k (I.map (Ideal.Quotient.mk J))) :
    KillsIdeal k (A ⧸ J) (I.map (Ideal.Quotient.mk J)) n ∨
      KillsIdeal k (A ⧸ J) (I.map (Ideal.Quotient.mk J)) n' ∨
      KillsIdeal k (A ⧸ J) (I.map (Ideal.Quotient.mk J)) (n⁻¹ * n') := by
  have _ : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  have hmax' := IsMaxTorusIdeal.map_mk J hT hJI
  have _ : IsDomain ((A ⧸ J) ⧸ I.map (Ideal.Quotient.mk J)) := hmax'.isDomain
  have key : ∀ m, m ∈ normalizerPoints k (I.map (Ideal.Quotient.mk J)) →
      kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J) m ∈
        normalizerPoints k I := by
    intro m hm
    rw [mem_normalizerPoints_iff] at hm ⊢
    intro h hh
    obtain ⟨h', rfl⟩ := exists_kPointsPullHom_mk_eq J (fun a ha => hh a (hJI ha))
    have hh' := (killsIdeal_map_mk_iff J I h').mpr hh
    obtain ⟨h1, h2⟩ := hm h' hh'
    rw [killsIdeal_map_mk_iff, map_mul, map_mul, map_inv] at h1 h2
    exact ⟨h1, h2⟩
  have hlw : ∀ m (hm : m ∈ normalizerPoints k (I.map (Ideal.Quotient.mk J))),
      (QuotientGroup.mk (⟨_, key m hm⟩ : normalizerPoints k I) : WeylGroup k I) ∈
        leviWeyl k I J :=
    fun m hm => ⟨⟨_, key m hm⟩, Subgroup.mem_subgroupOf.mpr
      ((mem_killSubgroup_iff J _).mpr (killsIdeal_kPointsPullHom_mk J m)), rfl⟩
  have hcent : ∀ g : WithConv (A →ₐ[k] k), g ∈ centralizerPoints k I → KillsIdeal k A I g :=
    fun g hg => by
      rw [centralizerPoints_eq_killSubgroup_of_isReductive I hred hT, mem_killSubgroup_iff] at hg
      exact hg
  rcases h2 _ _ (hlw n hn) (hlw n' hn') with h | h | h
  · left
    have h1 := (QuotientGroup.eq_one_iff _).mp h
    exact (killsIdeal_map_mk_iff J I n).mpr (hcent _ (Subgroup.mem_subgroupOf.mp h1))
  · right; left
    have h1 := (QuotientGroup.eq_one_iff _).mp h
    exact (killsIdeal_map_mk_iff J I n').mpr (hcent _ (Subgroup.mem_subgroupOf.mp h1))
  · right; right
    have h1 := QuotientGroup.eq.mp h
    have h3 := hcent _ (Subgroup.mem_subgroupOf.mp h1)
    rw [killsIdeal_map_mk_iff, map_mul, map_inv]
    exact h3

end WeylRankOne

/-! ### Regular cocharacters give Borel subgroups -/

section Regular

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

omit [IsDomain A] [IsDomain (A ⧸ I)] in
/-- The Lie algebra of a closed subgroup `H = Spec (A ⧸ J)` containing the torus `T` is stable
under the weight projections of `T`. -/
theorem torusWeightProj_mem_pointDerivationKill
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (J : Ideal A) [J.IsHopfIdeal k] (hJI : J ≤ I) {D : PointDerivation k A}
    (hD : D ∈ pointDerivationKill (k := k) J) (α : CharLattice k I) :
    torusWeightProj I hT α D ∈ pointDerivationKill (k := k) J := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I hT
  obtain ⟨y, hy⟩ := exists_cocharLattice_forall_ne_zero I hT
    ((S.erase α).image fun β => β - α) (fun γ hγ => by
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hγ
      exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hβ))
  obtain ⟨c, hc, rfl⟩ := exists_cocharLatticeOf_eq I hT y
  have hEq : torusWeightProj I hT α D = pdWeightProj c (cocharLatticeOf I c hc α) D := by
    rw [← torusWeightProj_sum I hT hS (pdWeightProj c (cocharLatticeOf I c hc α) D)]
    rw [Finset.sum_eq_single α]
    · rw [torusWeightProj_pdWeightProj I hT c hc, if_pos rfl]
    · intro β hβ hne
      rw [torusWeightProj_pdWeightProj I hT c hc, if_neg]
      intro h
      have h1 := hy (β - α) (Finset.mem_image.mpr ⟨β, Finset.mem_erase.mpr ⟨hne, hβ⟩, rfl⟩)
      rw [map_sub, h, sub_self] at h1
      exact h1 rfl
    · intro hα
      rw [torusWeightProj_pdWeightProj I hT c hc, if_pos rfl]
      exact hS D α hα
  rw [hEq]
  intro a ha
  have hcJ : CocharFactorsThrough J c := fun a ha => hc a (hJI ha)
  rw [pdWeightProj_apply]
  refine hD _ (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
  rw [← dynCoeff_cocharRestrict J c hcJ, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  unfold dynCoeff
  rw [map_zero]
  rfl

/-- In a connected reductive group `G` with maximal torus `T`, let `c` be a regular cocharacter
through `T` and `B ⊇ P_G(c)` a Borel subgroup. Then `T` has no weight `α` with
`⟨α, c⟩ < 0` on `Lie B`. -/
theorem torusWeightProj_eq_zero_of_borel_of_isRegularCochar
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (hreg : IsRegularCochar I hT.isTorus (cocharLatticeOf I c hc))
    {I₁ : Ideal A} (hB₁ : IsBorelIdeal k A I₁) (hle₁ : I₁ ≤ dynamicParabolicIdeal k A c)
    {D : PointDerivation k A} (hD : D ∈ pointDerivationKill (k := k) I₁)
    (α : CharLattice k I) (hα : ¬ 0 ≤ cocharLatticeOf I c hc α) :
    torusWeightProj I hT.isTorus α D = 0 := by
  have hL := dynamicLeviIdeal_eq_of_isRegularCochar I hred hT c hc hreg
  obtain ⟨h1_hopf, h1_dom, h1_solv, _⟩ := id hB₁
  have h1I : I₁ ≤ I := hle₁.trans ((dynamicParabolicIdeal_le_dynamicLeviIdeal k A c).trans hL.le)
  have _ : Algebra.FiniteType k (A ⧸ I₁) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I₁) Ideal.Quotient.mk_surjective
  obtain ⟨D', hD'def⟩ : ∃ D', D' = torusWeightProj I hT.isTorus α D := ⟨_, rfl⟩
  have hD'1 : D' ∈ pointDerivationKill (k := k) I₁ :=
    hD'def ▸ torusWeightProj_mem_pointDerivationKill I hT.isTorus I₁ h1I hD α
  have hD'w : D' ∈ pdWeightSpace I hT.isTorus α :=
    hD'def ▸ torusWeightProj_mem_pdWeightSpace I hT.isTorus α D
  rw [← hD'def]
  by_contra hne
  have hαroot : α ∈ rootSet I hT.isTorus :=
    ⟨fun h0 => hα (by rw [h0, map_zero]), fun h => hne ((Submodule.eq_bot_iff _).mp h D' hD'w)⟩
  obtain ⟨cα, hcα, h0, hroot, hLie⟩ := exists_cochar_forall_rootSet_eq_zero_iff I hT.isTorus α
  obtain ⟨J, hJ⟩ : ∃ J : Ideal A, J = dynamicLeviIdeal k A cα := ⟨_, rfl⟩
  have hJ_hopf : J.IsHopfIdeal k := hJ ▸ inferInstance
  obtain ⟨hJ_dom, hJ_red⟩ : IsDomain (A ⧸ J) ∧
      IsReductive k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) := by
    subst hJ; exact isReductive_dynamicLevi hred cα
  have hJI : J ≤ I := hJ ▸ dynamicLeviIdeal_le_of_cocharFactorsThrough hT.toIsTorusIdeal hcα
  have hD'J : D' ∈ pointDerivationKill (k := k) J := by
    rw [hJ, hLie]
    exact (le_iSup₂_of_le (f := fun β (_ : ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α) =>
      pdWeightSpace I hT.isTorus β) α ⟨1, 1, one_ne_zero, rfl⟩ le_rfl) hD'w
  have _ : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  have hmaxH := IsMaxTorusIdeal.map_mk J hT hJI
  have hcJ : CocharFactorsThrough J c := fun a ha => hc a (hJI ha)
  have hLH : dynamicLeviIdeal k (A ⧸ J) (cocharRestrict J c hcJ) =
      I.map (Ideal.Quotient.mk J) := by
    rw [← map_mk_dynamicLeviIdeal, hL]
  have hWH := normalizerPoints_map_mk_le_two I hred hT J hJI (fun w w' hw hw' => by
    subst hJ
    exact leviWeyl_le_two I hT.isTorus α cα hcα (fun β hβ h => (hroot β hβ).mp h) hw hw')
  have hBH : IsBorelIdeal k (A ⧸ J) (dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hcJ)) := by
    apply isBorelIdeal_dynamicParabolicIdeal_of_weyl_le_two hJ_red hmaxH hWH
    exact hLH
  -- the subgroup `B₁ ∩ L_G(cα)`
  have hcα₁ : CocharFactorsThrough I₁ cα := fun a ha => hcα a (h1I ha)
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : Ideal (A ⧸ I₁),
      K₀ = dynamicLeviIdeal k (A ⧸ I₁) (cocharRestrict I₁ cα hcα₁) := ⟨_, rfl⟩
  have hK₀_hopf : K₀.IsHopfIdeal k := hK₀ ▸ inferInstance
  have hK₀_dom : IsDomain ((A ⧸ I₁) ⧸ K₀) := by subst hK₀; exact isDomain_dynamicLevi _
  have hK₀_map : K₀ = Ideal.map (Ideal.Quotient.mk I₁) J := by
    rw [hK₀, hJ, map_mk_dynamicLeviIdeal]
  obtain ⟨hK_hopf, eK, _⟩ := comap_mk_hopfIdeal_properties (k := k) I₁ K₀
  have hK_dom : IsDomain (A ⧸ Ideal.comap (Ideal.Quotient.mk I₁) K₀) :=
    Function.Injective.isDomain eK.toAlgEquiv.toRingEquiv.toRingHom eK.toAlgEquiv.injective
  have hI₁K : I₁ ≤ Ideal.comap (Ideal.Quotient.mk I₁) K₀ := fun a ha => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact zero_mem _
  have hJK : J ≤ Ideal.comap (Ideal.Quotient.mk I₁) K₀ := fun a ha => by
    rw [Ideal.mem_comap, hK₀_map]; exact Ideal.mem_map_of_mem _ ha
  have hsplit : ∀ a ∈ Ideal.comap (Ideal.Quotient.mk I₁) K₀, ∃ b ∈ J, a - b ∈ I₁ := by
    intro a ha
    rw [Ideal.mem_comap, hK₀_map] at ha
    obtain ⟨b, hb, hbeq⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp ha
    exact ⟨b, hb, Ideal.Quotient.eq.mp hbeq.symm⟩
  have hD'K : D' ∈ pointDerivationKill (k := k) (Ideal.comap (Ideal.Quotient.mk I₁) K₀) := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := hsplit a ha
    have h1 : D'.toLinearMap (a - b) = 0 := hD'1 _ hab
    have h2 : D'.toLinearMap b = 0 := hD'J _ hb
    change D'.toLinearMap a = 0
    rw [← sub_add_cancel a b, map_add, h1, h2, add_zero]
  have hK_solv : Group.IsSolvable
      (WithConv ((A ⧸ Ideal.comap (Ideal.Quotient.mk I₁) K₀) →ₐ[k] k)) :=
    isSolvable_of_forall_killsIdeal _ I₁ h1_solv (fun g hg a ha => hg a (hI₁K ha))
  -- its image in `L_G(cα)` is a connected solvable subgroup containing `P(c)`
  obtain ⟨hKH_hopf, eKH, _⟩ := map_mk_hopfIdeal_properties (k := k) J
    (Ideal.comap (Ideal.Quotient.mk I₁) K₀) hJK
  have hKH_dom : IsDomain ((A ⧸ J) ⧸ Ideal.map (Ideal.Quotient.mk J)
      (Ideal.comap (Ideal.Quotient.mk I₁) K₀)) :=
    Function.Injective.isDomain eKH.toAlgEquiv.toRingEquiv.toRingHom eKH.toAlgEquiv.injective
  have hKH_solv := isSolvable_of_bialgEquiv eKH hK_solv
  have hKH_le : Ideal.map (Ideal.Quotient.mk J) (Ideal.comap (Ideal.Quotient.mk I₁) K₀) ≤
      dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hcJ) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    obtain ⟨b, hb, hab⟩ := hsplit a ha
    have h1 : Ideal.Quotient.mk J a = Ideal.Quotient.mk J (a - b) := by
      rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hb, sub_zero]
    rw [Ideal.mem_comap, h1]
    exact dynamicParabolicIdeal_le_comap_cocharRestrict J c hcJ (hle₁ hab)
  obtain ⟨_, _, _, hmaxB⟩ := hBH
  have heq := hmaxB _ hKH_solv hKH_le
  have hPK : dynamicParabolicIdeal k A c ≤ Ideal.comap (Ideal.Quotient.mk I₁) K₀ := by
    intro a ha
    have h1 : Ideal.Quotient.mk J a ∈ Ideal.map (Ideal.Quotient.mk J)
        (Ideal.comap (Ideal.Quotient.mk I₁) K₀) := by
      rw [heq]; exact dynamicParabolicIdeal_le_comap_cocharRestrict J c hcJ ha
    obtain ⟨a', ha', haeq⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h1
    have h2 : a - a' ∈ J := Ideal.Quotient.eq.mp haeq.symm
    have h3 := add_mem (hJK h2) ha'
    rwa [sub_add_cancel] at h3
  have hD'P : D' ∈ pointDerivationKill (k := k) (dynamicParabolicIdeal k A c) :=
    fun a ha => hD'K a (hPK ha)
  rw [pointDerivationKill_dynamicParabolicIdeal_eq_iSup I hT.isTorus c hc,
    mem_iSup_pdWeightSpace_iff] at hD'P
  have h0' := hD'P α hα
  rw [(mem_pdWeightSpace_iff I hT.isTorus α D').mp hD'w] at h0'
  exact hne h0'

/-- **Regular cocharacters give Borel subgroups.** In a connected reductive group `G` with
maximal torus `T`, `P_G(c)` is a Borel subgroup for every cocharacter `c` through `T` whose class
in `Y(T)` is regular. -/
theorem isBorelIdeal_dynamicParabolicIdeal_of_isRegularCochar
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (hreg : IsRegularCochar I hT.isTorus (cocharLatticeOf I c hc)) :
    IsBorelIdeal k A (dynamicParabolicIdeal k A c) := by
  have hL := dynamicLeviIdeal_eq_of_isRegularCochar I hred hT c hc hreg
  have hLtor : IsTorus k ((Spec ↧(A ⧸ dynamicLeviIdeal k A c)).asOver (Spec ↧k)) :=
    isTorus_quotient_of_eq hL.symm hT.isTorus
  have _ : IsDomain (A ⧸ dynamicParabolicIdeal k A c) := isDomain_dynamicParabolic c
  obtain ⟨I₁, hB₁, hle₁⟩ := exists_borelIdeal_le_of_solvable (k := k)
    (dynamicParabolicIdeal k A c) (isSolvable_dynamicParabolic_of_levi_isTorus c hLtor)
  obtain ⟨h1_hopf, h1_dom, h1_solv, _⟩ := id hB₁
  have h1I : I₁ ≤ I := hle₁.trans ((dynamicParabolicIdeal_le_dynamicLeviIdeal k A c).trans hL.le)
  have hc₁ : CocharFactorsThrough I₁ c := fun a ha => hc a (h1I ha)
  have hle : dynamicParabolicIdeal k A c ≤ I₁ := by
    refine dynamicParabolicIdeal_le_of_pointDerivationKill_le I₁ c hc₁ fun D hD => ?_
    rw [pointDerivationKill_dynamicParabolicIdeal_eq_iSup I hT.isTorus c hc,
      mem_iSup_pdWeightSpace_iff]
    intro α hα
    exact torusWeightProj_eq_zero_of_borel_of_isRegularCochar I hred hT c hc hreg hB₁ hle₁ hD α hα
  have e : I₁ = dynamicParabolicIdeal k A c := le_antisymm hle₁ hle
  exact e ▸ hB₁

end Regular

/-! ### Conjugate cocharacters, and Borel subgroups containing a maximal torus -/

section Conjugate

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- The conjugate `t ↦ g c(t) g⁻¹` of a cocharacter `c` of `G` by `g ∈ G(k)`. -/
noncomputable def cocharConj (g : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) :=
  Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫
    (Spec.mapMulEquiv (R := k) (S := A) (T := k) g :
      Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k))) c

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
lemma cocharConj_neg (g : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    (cocharConj g c).neg = cocharConj g c.neg := by
  apply Cocharacter.ext
  change Gm.powHom k (-1) ≫ c.hom ≫ conjBy _ = (Gm.powHom k (-1) ≫ c.hom) ≫ conjBy _
  rw [Category.assoc]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
/-- `P_G(g c g⁻¹)(k) = g P_G(c)(k) g⁻¹`. -/
lemma killsIdeal_dynamicParabolicIdeal_cocharConj_iff (g : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (x : WithConv (A →ₐ[k] k)) :
    KillsIdeal k A (dynamicParabolicIdeal k A (cocharConj g c)) x ↔
      KillsIdeal k A (dynamicParabolicIdeal k A c) (g⁻¹ * x * g) := by
  have h := mem_dynamicParabolic_conj_iff k A
    (Spec.mapMulEquiv (R := k) (S := A) (T := k) g) c
    (Spec.mapMulEquiv (R := k) (S := A) (T := k) x)
  rw [← map_inv (Spec.mapMulEquiv (R := k) (S := A) (T := k)),
    ← map_mul (Spec.mapMulEquiv (R := k) (S := A) (T := k)),
    ← map_mul (Spec.mapMulEquiv (R := k) (S := A) (T := k)),
    mem_dynamicParabolic_mapMulEquiv_iff, mem_dynamicParabolic_mapMulEquiv_iff,
    ← killsIdeal_parabolic_iff, ← killsIdeal_parabolic_iff] at h
  exact h

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
/-- `L_G(g c g⁻¹)(k) = g L_G(c)(k) g⁻¹`. -/
lemma killsIdeal_dynamicLeviIdeal_cocharConj_iff (g : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (x : WithConv (A →ₐ[k] k)) :
    KillsIdeal k A (dynamicLeviIdeal k A (cocharConj g c)) x ↔
      KillsIdeal k A (dynamicLeviIdeal k A c) (g⁻¹ * x * g) := by
  have h := mem_dynamicLevi_conj_iff k A
    (Spec.mapMulEquiv (R := k) (S := A) (T := k) g) c
    (Spec.mapMulEquiv (R := k) (S := A) (T := k) x)
  rw [← map_inv (Spec.mapMulEquiv (R := k) (S := A) (T := k)),
    ← map_mul (Spec.mapMulEquiv (R := k) (S := A) (T := k)),
    ← map_mul (Spec.mapMulEquiv (R := k) (S := A) (T := k)),
    mem_dynamicLevi_mapMulEquiv_iff, mem_dynamicLevi_mapMulEquiv_iff,
    ← killsIdeal_levi_iff, ← killsIdeal_levi_iff] at h
  exact h

/-- `P_G(g c g⁻¹) = g P_G(c) g⁻¹`. -/
theorem dynamicParabolicIdeal_cocharConj (g : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    dynamicParabolicIdeal k A (cocharConj g c) =
      Ideal.comap (conjAlgEquiv g).toRingHom (dynamicParabolicIdeal k A c) := by
  have _ : IsDomain (A ⧸ dynamicParabolicIdeal k A c) := isDomain_dynamicParabolic c
  have _ : IsDomain (A ⧸ dynamicParabolicIdeal k A (cocharConj g c)) := isDomain_dynamicParabolic _
  obtain ⟨_, hdom, _, hk, _, _⟩ := conj_hopfIdeal_properties g (dynamicParabolicIdeal k A c)
  exact le_antisymm
    (le_of_forall_killsIdeal (k := k) _ _ fun x hx =>
      (killsIdeal_dynamicParabolicIdeal_cocharConj_iff g c x).mpr ((hk x).mp hx))
    (le_of_forall_killsIdeal (k := k) _ _ fun x hx =>
      (hk x).mpr ((killsIdeal_dynamicParabolicIdeal_cocharConj_iff g c x).mp hx))

/-- `L_G(g c g⁻¹) = g L_G(c) g⁻¹`. -/
theorem dynamicLeviIdeal_cocharConj (g : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    dynamicLeviIdeal k A (cocharConj g c) =
      Ideal.comap (conjAlgEquiv g).toRingHom (dynamicLeviIdeal k A c) := by
  have _ : IsDomain (A ⧸ dynamicLeviIdeal k A c) := isDomain_dynamicLevi c
  have _ : IsDomain (A ⧸ dynamicLeviIdeal k A (cocharConj g c)) := isDomain_dynamicLevi _
  obtain ⟨_, hdom, _, hk, _, _⟩ := conj_hopfIdeal_properties g (dynamicLeviIdeal k A c)
  exact le_antisymm
    (le_of_forall_killsIdeal (k := k) _ _ fun x hx =>
      (killsIdeal_dynamicLeviIdeal_cocharConj_iff g c x).mpr ((hk x).mp hx))
    (le_of_forall_killsIdeal (k := k) _ _ fun x hx =>
      (hk x).mpr ((killsIdeal_dynamicLeviIdeal_cocharConj_iff g c x).mp hx))

/-- A point of `N_G(H)(k)` conjugates the ideal of the connected subgroup `H` to itself. -/
lemma comap_conjAlgEquiv_eq_of_mem_normalizerPoints (I : Ideal A) [I.IsHopfIdeal k]
    [IsDomain (A ⧸ I)] {n : WithConv (A →ₐ[k] k)} (hn : n ∈ normalizerPoints k I) :
    Ideal.comap (conjAlgEquiv n).toRingHom I = I := by
  obtain ⟨_, hdom, _, hk, _, _⟩ := conj_hopfIdeal_properties n I
  rw [mem_normalizerPoints_iff] at hn
  refine le_antisymm (le_of_forall_killsIdeal (k := k) _ _ fun x hx => (hk x).mpr (hn x hx).2)
    (le_of_forall_killsIdeal (k := k) _ _ fun x hx => ?_)
  have h := (hn _ ((hk x).mp hx)).1
  have e : n * (n⁻¹ * x * n) * n⁻¹ = x := by group
  rwa [e] at h

/-- **Borel subgroups containing a maximal torus come from regular cocharacters.** Let `G` be
connected reductive. For every maximal torus `T` and Borel subgroup `B ⊇ T` there is a
cocharacter `c` with `B = P_G(c)` and `T = L_G(c)`, and then `P_G(-c)` is a Borel subgroup. -/
theorem regularCochar (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) :
    ∀ I_T I_B : Ideal A, IsMaxTorusIdeal k A I_T → IsBorelIdeal k A I_B → I_B ≤ I_T →
      ∃ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
        I_B = dynamicParabolicIdeal k A c ∧ I_T = dynamicLeviIdeal k A c ∧
          IsBorelIdeal k A (dynamicParabolicIdeal k A c.neg) := by
  intro I_T I_B hT hB hBT
  have _ : I_T.IsHopfIdeal k := hT.isHopfIdeal
  have _ : IsDomain (A ⧸ I_T) := hT.isDomain
  obtain ⟨y, hy⟩ := exists_isRegularCochar I_T hT.isTorus
  obtain ⟨c₀, hc₀, rfl⟩ := exists_cocharLatticeOf_eq I_T hT.isTorus y
  have hL := dynamicLeviIdeal_eq_of_isRegularCochar I_T hred hT c₀ hc₀ hy
  have hB₀ := isBorelIdeal_dynamicParabolicIdeal_of_isRegularCochar I_T hred hT c₀ hc₀ hy
  have hyneg : IsRegularCochar I_T hT.isTorus
      (cocharLatticeOf I_T c₀.neg (CocharFactorsThrough.neg I_T hc₀)) := by
    intro α hα h0
    have h1 := (dynamicLeviIdeal_eq_dynamicLeviIdeal_iff I_T hT.isTorus c₀.neg c₀
      (CocharFactorsThrough.neg I_T hc₀) hc₀).mp (dynamicLeviIdeal_neg c₀) α hα
    exact hy α hα (h1.mp h0)
  have hB₀' := isBorelIdeal_dynamicParabolicIdeal_of_isRegularCochar I_T hred hT c₀.neg
    (CocharFactorsThrough.neg I_T hc₀) hyneg
  have hle₀ : dynamicParabolicIdeal k A c₀ ≤ I_T :=
    (dynamicParabolicIdeal_le_dynamicLeviIdeal k A c₀).trans hL.le
  obtain ⟨n, hn, hconj⟩ := exists_normalizerPoints_conj_borel hT hB₀ hB hle₀ hBT
  refine ⟨cocharConj n c₀, ?_, ?_, ?_⟩
  · rw [dynamicParabolicIdeal_cocharConj, hconj]
  · rw [dynamicLeviIdeal_cocharConj, hL, comap_conjAlgEquiv_eq_of_mem_normalizerPoints I_T hn]
  · rw [cocharConj_neg, dynamicParabolicIdeal_cocharConj]
    exact isBorelIdeal_conj hB₀' n

end Conjugate

/-! ### Reflections -/

section Reflection

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
/-- `L_G(c) ⊇ P_G(c) ∩ P_G(-c)` as schemes. -/
lemma dynamicLeviIdeal_le_sup (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    dynamicLeviIdeal k A c ≤ dynamicParabolicIdeal k A c ⊔ dynamicParabolicIdeal k A c.neg := by
  unfold dynamicLeviIdeal dynamicParabolicIdeal
  rw [Ideal.span_le]
  rintro _ ⟨a, n, hn, rfl⟩
  rcases lt_or_gt_of_ne hn with h | h
  · exact Ideal.mem_sup_left (Ideal.subset_span ⟨a, n, h, rfl⟩)
  · refine Ideal.mem_sup_right (Ideal.subset_span ⟨a, -n, by omega, ?_⟩)
    rw [dynCoeff_neg, neg_neg]

variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

/-- Let `H = Spec (A ⧸ J)` be a closed subgroup of the connected reductive group `G` containing
the maximal torus `T`. Every `n ∈ N_H(T)(k)` has a class `w` in the image of
`N_G(T)(k) ∩ H(k)` in `W(G, T)`, and if `w = 1` then `n ∈ T(k)`. -/
theorem exists_mem_leviWeyl_of_mem_normalizerPoints_map
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)] (hJI : J ≤ I)
    (n : WithConv ((A ⧸ J) →ₐ[k] k))
    (hn : n ∈ normalizerPoints k (I.map (Ideal.Quotient.mk J))) :
    ∃ w ∈ leviWeyl k I J, w = 1 → KillsIdeal k (A ⧸ J) (I.map (Ideal.Quotient.mk J)) n := by
  have _ : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  have hmax' := IsMaxTorusIdeal.map_mk J hT hJI
  have _ : IsDomain ((A ⧸ J) ⧸ I.map (Ideal.Quotient.mk J)) := hmax'.isDomain
  have key : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J) n ∈
        normalizerPoints k I := by
    rw [mem_normalizerPoints_iff] at hn ⊢
    intro h hh
    obtain ⟨h', rfl⟩ := exists_kPointsPullHom_mk_eq J (fun a ha => hh a (hJI ha))
    have hh' := (killsIdeal_map_mk_iff J I h').mpr hh
    obtain ⟨h1, h2⟩ := hn h' hh'
    rw [killsIdeal_map_mk_iff, map_mul, map_mul, map_inv] at h1 h2
    exact ⟨h1, h2⟩
  refine ⟨QuotientGroup.mk (⟨_, key⟩ : normalizerPoints k I), ⟨⟨_, key⟩,
    Subgroup.mem_subgroupOf.mpr ((mem_killSubgroup_iff J _).mpr
      (killsIdeal_kPointsPullHom_mk J n)), rfl⟩, fun h => ?_⟩
  have h1 := (QuotientGroup.eq_one_iff _).mp h
  have h2 := Subgroup.mem_subgroupOf.mp h1
  rw [centralizerPoints_eq_killSubgroup_of_isReductive I hred hT, mem_killSubgroup_iff] at h2
  exact (killsIdeal_map_mk_iff J I n).mpr h2

set_option maxHeartbeats 800000 in
/-- For a root `α` of the connected reductive group `G` with respect to the maximal torus `T`,
and `cα` a cocharacter through `T` as in `exists_cochar_forall_rootSet_eq_zero_iff`, the group
`W(L_G(cα), T)` is not trivial. -/
theorem exists_ne_one_mem_leviWeyl
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    (α : CharLattice k I) (hα : α ∈ rootSet I hT.isTorus)
    (cα : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hcα : CocharFactorsThrough I cα)
    (hroot : ∀ β ∈ rootSet I hT.isTorus, cocharLatticeOf I cα hcα β = 0 →
      ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α)
    (hLie : pointDerivationKill (k := k) (dynamicLeviIdeal k A cα) =
      ⨆ β, ⨆ (_ : ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α), pdWeightSpace I hT.isTorus β) :
    ∃ s ∈ leviWeyl k I (dynamicLeviIdeal k A cα), s ≠ 1 := by
  obtain ⟨y, hy⟩ := exists_isRegularCochar I hT.isTorus
  obtain ⟨c, hc, rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
  have hL := dynamicLeviIdeal_eq_of_isRegularCochar I hred hT c hc hy
  obtain ⟨J, hJ⟩ : ∃ J : Ideal A, J = dynamicLeviIdeal k A cα := ⟨_, rfl⟩
  have hJ_hopf : J.IsHopfIdeal k := hJ ▸ inferInstance
  obtain ⟨hJ_dom, hJ_red⟩ : IsDomain (A ⧸ J) ∧
      IsReductive k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) := by
    subst hJ; exact isReductive_dynamicLevi hred cα
  have hJI : J ≤ I := hJ ▸ dynamicLeviIdeal_le_of_cocharFactorsThrough hT.toIsTorusIdeal hcα
  have _ : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  have hmaxH := IsMaxTorusIdeal.map_mk J hT hJI
  have hcJ : CocharFactorsThrough J c := fun a ha => hc a (hJI ha)
  have hLH : dynamicLeviIdeal k (A ⧸ J) (cocharRestrict J c hcJ) =
      I.map (Ideal.Quotient.mk J) := by
    rw [← map_mk_dynamicLeviIdeal, hL]
  have hLHn : dynamicLeviIdeal k (A ⧸ J) (cocharRestrict J c hcJ).neg =
      I.map (Ideal.Quotient.mk J) := by
    rw [dynamicLeviIdeal_neg]; exact hLH
  have hWH := normalizerPoints_map_mk_le_two I hred hT J hJI (fun w w' hw hw' => by
    subst hJ
    exact leviWeyl_le_two I hT.isTorus α cα hcα hroot hw hw')
  have hQp : IsBorelIdeal k (A ⧸ J)
      (dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hcJ)) := by
    apply isBorelIdeal_dynamicParabolicIdeal_of_weyl_le_two hJ_red hmaxH hWH
    exact hLH
  have hQm : IsBorelIdeal k (A ⧸ J)
      (dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hcJ).neg) := by
    apply isBorelIdeal_dynamicParabolicIdeal_of_weyl_le_two hJ_red hmaxH hWH
    exact hLHn
  have hQpI : dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hcJ) ≤
      I.map (Ideal.Quotient.mk J) :=
    (dynamicParabolicIdeal_le_dynamicLeviIdeal k _ _).trans hLH.le
  have hQmI : dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hcJ).neg ≤
      I.map (Ideal.Quotient.mk J) :=
    (dynamicParabolicIdeal_le_dynamicLeviIdeal k _ _).trans hLHn.le
  obtain ⟨n, hn, hconj⟩ := exists_normalizerPoints_conj_borel hmaxH hQp hQm hQpI hQmI
  obtain ⟨w, hw, hw1⟩ := exists_mem_leviWeyl_of_mem_normalizerPoints_map I hred hT J hJI n hn
  refine ⟨w, hJ ▸ hw, fun h1 => ?_⟩
  have hnT := hw1 h1
  -- then `P(c) = P(-c)` in `L_G(cα)`
  obtain ⟨_, hQp_dom, _, _⟩ := id hQp
  obtain ⟨_, hQm_dom, _, _⟩ := id hQm
  obtain ⟨_, _, _, hk, _, _⟩ := conj_hopfIdeal_properties n
    (dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hcJ))
  rw [hconj] at hk
  have hnP : n ∈ killSubgroup (k := k)
      (dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hcJ)) :=
    (mem_killSubgroup_iff _ n).mpr fun a ha => hnT a (hQpI ha)
  have hpm : dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hcJ) ≤
      dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hcJ).neg :=
    le_of_forall_killsIdeal (k := k) _ _ fun x hx => by
      have h3 := (hk x).mp hx
      rw [← mem_killSubgroup_iff] at h3 ⊢
      have e : x = n * (n⁻¹ * x * n) * n⁻¹ := by group
      rw [e]
      exact mul_mem (mul_mem hnP h3) (inv_mem hnP)
  have hmp : dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hcJ).neg ≤
      dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hcJ) :=
    le_of_forall_killsIdeal (k := k) _ _ fun x hx => by
      rw [hk]
      rw [← mem_killSubgroup_iff] at hx ⊢
      exact mul_mem (mul_mem (inv_mem hnP) hx) hnP
  have hbot : dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hcJ) = ⊥ := by
    apply dynamicParabolicIdeal_eq_bot_of_le_neg (k := k)
    exact hpm.trans (dynamicParabolicIdeal_le_dynamicUnipotentIdeal k _ _)
  have hbot' : dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hcJ).neg = ⊥ :=
    le_bot_iff.mp (hbot ▸ hmp)
  have h1' : dynamicParabolicIdeal k A c ≤ J := fun a ha => by
    have h := dynamicParabolicIdeal_le_comap_cocharRestrict J c hcJ ha
    rw [Ideal.mem_comap, hbot, Ideal.mem_bot] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h
  have h2' : dynamicParabolicIdeal k A c.neg ≤ J := fun a ha => by
    have h := dynamicParabolicIdeal_le_comap_cocharRestrict J c.neg
      (CocharFactorsThrough.neg J hcJ) ha
    rw [Ideal.mem_comap, cocharRestrict_neg J c hcJ, hbot', Ideal.mem_bot] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h
  have hIJ : I ≤ J := hL ▸ (dynamicLeviIdeal_le_sup c).trans (sup_le h1' h2')
  -- so the `α`-weight space lies in `Lie T`
  obtain ⟨D, hDα, hD0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  have hDJ : D ∈ pointDerivationKill (k := k) J := by
    rw [hJ, hLie]
    exact (le_iSup₂_of_le (f := fun β (_ : ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α) =>
      pdWeightSpace I hT.isTorus β) α ⟨1, 1, one_ne_zero, rfl⟩ le_rfl) hDα
  have hDI : D ∈ pointDerivationKill (k := k) I := fun a ha => hDJ a (hIJ ha)
  rw [← pdWeightSpace_zero_of_isReductive I hred hT] at hDI
  have h0 := torusWeightProj_eq_zero_of_mem_pdWeightSpace I hT.isTorus hα.1 hDI
  rw [(mem_pdWeightSpace_iff I hT.isTorus α D).mp hDα] at h0
  exact hD0 h0

/-- **Reflections.** For a root `α` of the connected reductive group `G` with respect to the
maximal torus `T` there is an element `s ≠ 1` of `W(G, T)` with `s² = 1` and `s • α = -α`, fixing
every `y ∈ Y(T)` with `⟨α, y⟩ = 0`, with `⟨α, s • y⟩ = -⟨α, y⟩`, and such that
`⟨α, y⟩ (x - s • x) = ⟨x, y - s • y⟩ α` for all `x ∈ X(T)`, `y ∈ Y(T)`. -/
theorem exists_weyl_reflection
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    (α : CharLattice k I) (hα : α ∈ rootSet I hT.isTorus) :
    ∃ s : WeylGroup k I, s ≠ 1 ∧ s * s = 1 ∧ s • α = -α ∧
      (∀ y : CocharLattice k I, y α = 0 → s • y = y) ∧
      (∀ y : CocharLattice k I, (s • y) α = -y α) ∧
      ∀ (x : CharLattice k I) (y : CocharLattice k I),
        y α • (x - s • x) = ((y - s • y) x) • α := by
  obtain ⟨cα, hcα, _, hroot, hLie⟩ := exists_cochar_forall_rootSet_eq_zero_iff I hT.isTorus α
  have hroot' : ∀ β ∈ rootSet I hT.isTorus, cocharLatticeOf I cα hcα β = 0 →
      ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α := fun β hβ h => (hroot β hβ).mp h
  obtain ⟨s, hs, hs1⟩ := exists_ne_one_mem_leviWeyl I hred hT α hα cα hcα hroot' hLie
  have _ : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
  have _ : FaithfulSMul (WeylGroup k I) (CocharLattice k I) :=
    faithfulSMul_weylGroup_cocharLattice I hT.isTorus
  let ev : CocharLattice k I →+ ℤ :=
    { toFun := fun y => y α, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have htf : ∀ (n : ℕ) (y : CocharLattice k I), n ≠ 0 → n • y = 0 → y = 0 := by
    intro n y hn h
    ext x
    have h1 : n • y x = 0 := DFunLike.congr_fun h x
    rw [nsmul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hn)
  have hfix : ∀ y : CocharLattice k I, ev y = 0 → s • y = y := fun y hy =>
    smul_eq_self_of_mem_leviWeyl I hT.isTorus α cα hcα hroot' hs y hy
  have triv : ∀ v : WeylGroup k I, (∀ y : CocharLattice k I, ev y = 0 → v • y = y) →
      (∀ y : CocharLattice k I, ev (v • y) = ev y) → v = 1 := fun v hv h =>
    FaithfulSMul.eq_of_smul_eq_smul (α := CocharLattice k I) fun y => by
      rw [one_smul]
      exact smul_eq_self_of_ev_smul_eq ev htf (isOfFinOrder_of_finite v) hv h y
  have hneg : ∀ y : CocharLattice k I, ev (s • y) = -ev y := by
    rcases ev_smul_eq_or_eq_neg ev (isOfFinOrder_of_finite s) hfix with h | h
    · exact absurd (triv s hfix h) hs1
    · exact h
  have hsq : s * s = 1 := triv _ (fun y hy => by rw [mul_smul, hfix y hy, hfix y hy])
    (fun y => by rw [mul_smul, hneg, hneg, neg_neg])
  have hinv : s⁻¹ = s := inv_eq_of_mul_eq_one_left hsq
  have hsα : s • α = -α := by
    by_contra hne
    obtain ⟨y, hy⟩ := exists_cocharLattice_apply_ne_zero I hT.isTorus
      (sub_ne_zero.mpr hne)
    have h1 : (s • y) α = -y α := hneg y
    rw [weylGroup_smul_cocharLattice_apply, hinv] at h1
    rw [sub_neg_eq_add, map_add, h1] at hy
    exact hy (neg_add_cancel _)
  refine ⟨s, hs1, hsq, hsα, hfix, hneg, fun x y => ?_⟩
  by_contra hne
  obtain ⟨y', hy'⟩ := exists_cocharLattice_apply_ne_zero I hT.isTorus (sub_ne_zero.mpr hne)
  have hz0 : ev (y α • y' - y' α • y) = 0 := by
    change y α • y' α - y' α • y α = 0
    rw [smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  have hz := DFunLike.congr_fun (hfix _ hz0) x
  rw [weylGroup_smul_cocharLattice_apply, hinv] at hz
  have hz' : y α * y' (s • x) - y' α * y (s • x) = y α * y' x - y' α * y x := hz
  have hsy : (s • y) x = y (s • x) := by
    rw [weylGroup_smul_cocharLattice_apply, hinv]
  apply hy'
  rw [map_sub, map_zsmul, map_zsmul, map_sub, AddMonoidHom.sub_apply, hsy, smul_eq_mul,
    smul_eq_mul]
  linarith

/-- **The reflection formula for a root that is not divisible as a character.** If `α` is a root
and `⟨α, y⟩ = 1` for some `y ∈ Y(T)`, there are `s ∈ W(G, T)` and `a ∈ Y(T)` with `⟨α, a⟩ = 2`
and `s • x = x - ⟨x, a⟩ α` for all `x ∈ X(T)`. -/
theorem exists_weyl_reflection_formula
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    (α : CharLattice k I) (hα : α ∈ rootSet I hT.isTorus)
    (hprim : ∃ y : CocharLattice k I, y α = 1) :
    ∃ s : WeylGroup k I, ∃ a : CharLattice k I →+ ℤ, a α = 2 ∧ ∀ x, s • x = x - a x • α := by
  obtain ⟨s, _, _, _, _, hneg, hform⟩ := exists_weyl_reflection I hred hT α hα
  obtain ⟨y, hy⟩ := hprim
  refine ⟨s, y - s • y, ?_, fun x => ?_⟩
  · rw [AddMonoidHom.sub_apply, hneg, hy]; rfl
  · have h := hform x y
    rw [hy, one_zsmul] at h
    rw [← h]; abel

end Reflection

end GroupScheme
end AlgebraicGeometry
