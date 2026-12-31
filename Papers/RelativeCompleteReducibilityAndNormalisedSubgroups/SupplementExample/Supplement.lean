import CompleteReducibility.CommutingSubgroups
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.SupplementExample.Extension

/-! # The minimal fourfold supplement in Remark 3.2 -/

open AlgebraicGeometry WithConv Subgroup
open scoped Pointwise
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2] (a : k)
local notation:max "N" => WithConv (Coords a →ₐ[k] k)
local notation:max "X" => zpowers (lift a)

theorem M_eq_sup : M a = K a ⊔ X := by
  refine le_antisymm ?_ (sup_le (K_le_M a) (zpowers_le.mpr (lift_mem a).2))
  rintro _ ⟨i,m,z,hz,rfl⟩
  have hx : g a (i,1,z) ∈ X := by
    rw [← lift_all]
    exact ⟨⟨i,z,rfl⟩,(g_M a _ _ _).mpr hz⟩
  have he : g a (i,m,z) = embed a m * g a (i,1,z) := by
    change _ = g a (false,m,0) * _
    rw [g_mul]
    simp [op,twist_one]
  rw [he]
  exact mul_mem (mem_sup_left (show embed a m ∈ K a from ⟨m,rfl⟩)) (mem_sup_right hx)

omit [CharP k 2] in
private theorem degree {t : N} (ht : t ∈ H a) (ho : orderOf t = 4) :
    (K a).relIndex (K a ⊔ zpowers t) = 4 := by
  have hd : Disjoint (K a) (zpowers t) := (semidirect a).1.mono_right (zpowers_le.mpr ht)
  rw [relIndex_sup_left,← inf_relIndex_right,hd.eq_bot,relIndex_bot_left,Nat.card_zpowers,ho]

theorem M_degree (ha : a ≠ 0) : (K a).relIndex (M a) = 4 := by
  rw [M_eq_sup]
  exact degree a (lift_mem a).1 (lift_order a ha)

theorem M_cover : (M a : Set N) * (U a : Set N) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨⟨i,m,z⟩,rfl⟩ := g_surj a x
  refine ⟨_,(g_M a i m 0).mpr (.inl rfl),_,(g_U a false 1 z).mpr ⟨rfl,rfl⟩,?_⟩
  change g a (i,m,0) * g a (false,1,z) = _
  rw [g_mul]
  simp [op,twist_one]

theorem supplement : (M a : Set N) * (C a : Set N) = Set.univ := by
  refine Set.univ_subset_iff.mp ?_
  rw [← M_cover a]
  exact Set.mul_subset_mul_left (U_le_C a)

theorem M_inter_C_card (ha : a ≠ 0) : Nat.card (M a ⊓ C a : Subgroup N) = 6 := by
  let f : Bool × center (SL k) → ↥(M a ⊓ C a : Subgroup N) :=
    fun p => ⟨g a (false,p.2.val,if p.1 then a else 0),
      (g_M a _ _ _).mpr (by split <;> simp),
      (g_C a _ _ _).mpr ⟨rfl,p.2.property⟩⟩
  have hi : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have he := g_inj a (congrArg Subtype.val h)
    have hz : (if i then a else 0) = (if j then a else 0) :=
      congrArg (fun p : Data k => p.2.2) he
    have hxy : x.val = y.val := congrArg (fun p : Data k => p.2.1) he
    exact Prod.ext (by cases i <;> cases j <;> simp_all [Ne.symm ha]) (Subtype.ext hxy)
  have hs : Function.Surjective f := by
    rintro ⟨_,⟨i,m,z,hz,rfl⟩,hc⟩
    obtain ⟨rfl,hm⟩ := (g_C a _ _ _).mp hc
    rcases hz with h|h <;> subst z
    · exact ⟨(false,⟨_,hm⟩),rfl⟩
    · exact ⟨(true,⟨_,hm⟩),rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩),Nat.card_prod,centre_card]
  simp

/-- Every supplement containing K contains an outer lift with
square the nontrivial element of M ∩ U. -/
theorem supplement_lift {J : Subgroup N} (hj : K a ≤ J)
    (hc : (J : Set N) * (C a : Set N) = Set.univ) :
    ∃ z : k, g a (true,1,z) ∈ J := by
  obtain ⟨t,ht,x,hx,he⟩ := show lift a ∈ (J : Set N) * (C a : Set N) from
    hc.symm ▸ Set.mem_univ _
  obtain ⟨⟨i,n,v⟩,rfl⟩ := g_surj a x
  obtain ⟨rfl,_⟩ := (g_C a i n v).mp hx
  obtain ⟨⟨j,m,z⟩,rfl⟩ := g_surj a t
  change g a (j,m,z) * g a (false,n,v) = g a (true,1,0) at he
  rw [g_mul] at he
  have hi : j = true := by
    have h := congrArg Prod.fst (g_inj a he)
    simpa only [op,Bool.xor_false] using h
  subst j
  have hh := J.mul_mem (hj (show g a (false,m⁻¹,0) ∈ K a from ⟨_,rfl⟩)) ht
  rw [g_mul] at hh
  exact ⟨z,by simpa [op,twist] using hh⟩

private theorem other_order (ha : a ≠ 0) (z : k) :
    orderOf (g a (true,1,z)) = 4 :=
  orderOf_eq_prime_pow (p := 2) (n := 1)
      (by change g a (true,1,z)^2 ≠ 1; rw [other_square]; exact lift_sq_ne a ha)
      (by rw [show 2 ^ (1+1) = 2 * 2 by rfl,pow_mul,other_square,lift_four])

theorem supplement_degree (ha : a ≠ 0) {J : Subgroup N} (hj : K a ≤ J)
    (hc : (J : Set N) * (C a : Set N) = Set.univ) :
    4 ∣ (K a).relIndex J ∧ (lift a)^2 ∈ J := by
  obtain ⟨z,hz⟩ := supplement_lift a hj hc
  let t := g a (true,1,z)
  have ht : orderOf t = 4 := other_order a ha z
  have hd := relIndex_mul_relIndex (K a) (K a ⊔ zpowers t) J le_sup_left
    (sup_le hj (zpowers_le.mpr hz))
  rw [degree a ⟨true,z,rfl⟩ ht] at hd
  exact ⟨dvd_of_mul_right_eq _ hd,(other_square a z) ▸ J.pow_mem hz 2⟩

theorem M_minimal {J : Subgroup N} (hj : K a ≤ J)
    (hc : (J : Set N) * (C a : Set N) = Set.univ) (he : J ≤ M a) : J = M a := by
  obtain ⟨z,hz⟩ := supplement_lift a hj hc
  have hsq := J.pow_mem hz 2
  rw [other_square] at hsq
  refine le_antisymm he ?_
  rw [M_eq_sup]
  refine sup_le hj (zpowers_le.mpr ?_)
  rcases (g_M a _ _ _).mp (he hz) with h|h <;> rw [h] at hz
  · exact hz
  · have h' := J.mul_mem hz hsq
    rw [lift_sq,g_mul] at h'
    simpa [op,twist_one,CharTwo.add_self_eq_zero,lift] using h'

open CategoryTheory
open scoped MonoidalCategory MonObj
local notation:max "I" S:max => vanishingIdeal k (Coords a) S

/-- In the example, “smallest” means minimal by inclusion, with least
finite index over K. Another four-component reductive supplement misses
the chosen lift, so M is not contained in every such supplement. -/
theorem other_supplement (ha : a ≠ 0) :
    ∃ J : Subgroup N, K a ≤ J ∧ (J : Set N) * (C a : Set N) = Set.univ ∧
      (K a).relIndex J = 4 ∧ IsZariskiClosedPoints J ∧
      closureIdentityIdeal J = I (K a) ∧
      IsReductive k (Spec[k] (Coords a ⧸ I J)) ∧
      Finite ↥(J ⊓ C a : Subgroup N) ∧ lift a ∉ J := by
  classical
  obtain ⟨z,hz⟩ := ((Set.finite_singleton a).insert 0).exists_notMem
  let t := g a (true,1,z)
  let J := K a ⊔ zpowers t
  have hk : K a ≤ J := le_sup_left
  have ht : t ∈ J := mem_sup_right (mem_zpowers t)
  have hd : (K a).relIndex J = 4 := degree a ⟨true,z,rfl⟩ (other_order a ha z)
  have hn : (K a).relIndex J ≠ 0 := by rw [hd]; decide
  obtain ⟨s,_,hs⟩ := exists_finset_cover_of_relIndex_ne_zero hn
  have hid : closureIdentityIdeal J = I (K a) :=
    (closureIdentityIdeal_eq_of_finset_cover hk s hs).trans (K_identity a)
  refine ⟨J,hk,?_,hd,?_,hid,?_,?_,?_⟩
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨⟨i,m,w⟩,rfl⟩ := g_surj a x
    have hm : embed a m ∈ J := hk ⟨m,rfl⟩
    cases i
    · refine ⟨_,hm,_,U_le_C a ((g_U a false 1 w).mpr ⟨rfl,rfl⟩),?_⟩
      change g a (false,m,0) * g a (false,1,w) = _
      rw [g_mul]
      simp [op,twist_one]
    · refine ⟨_,J.mul_mem hm ht,_,U_le_C a ((g_U a false 1 (w-z)).mpr ⟨rfl,rfl⟩),?_⟩
      change g a (false,m,0) * g a (true,1,z) * g a (false,1,w-z) = _
      rw [g_mul,g_mul]
      simp [op,twist_one]
  · have he := killSubgroup_vanishingIdeal_eq (K_closed a)
    exact fun x hx => killSubgroup_vanishingIdeal_le_of_relIndex_ne_zero
      (I (K a)) (by rwa [he]) (by rwa [he]) ((mem_killSubgroup_iff _ x).mpr hx)
  · apply isReductive_quotient_of_isReductive_identityComponent
    change IsReductive k (Spec[k] (Coords a ⧸ closureIdentityIdeal J))
    suffices ∀ (D : Ideal (Coords a)) [D.IsHopfIdeal k], D = I (K a) →
        IsReductive k (Spec[k] (Coords a ⧸ D)) from this _ hid
    rintro D _ rfl
    exact K_reductive a
  · have : Finite ↥(M a ⊓ C a : Subgroup N) :=
      Nat.finite_of_card_ne_zero (by rw [M_inter_C_card a ha]; decide)
    have : Finite ↥(K a ⊓ (J ⊓ C a) : Subgroup N) :=
      Finite.of_injective _ (Subgroup.inclusion_injective
        (show K a ⊓ (J ⊓ C a) ≤ M a ⊓ C a from inf_le_inf (K_le_M a) inf_le_right))
    apply Nat.finite_of_card_ne_zero
    rw [← relIndex_mul_card (K a) (J ⊓ C a)]
    exact mul_ne_zero (mt (relIndex_eq_zero_of_le_right inf_le_left) hn)
      (Nat.card_ne_zero.mpr ⟨inferInstance,inferInstance⟩)
  · intro hx
    have he : M a ≤ J := by rw [M_eq_sup]; exact sup_le hk (zpowers_le.mpr hx)
    have eq := relIndex_mul_relIndex (K a) (M a) J (K_le_M a) he
    rw [M_degree a ha,hd] at eq
    have hj : J ≤ M a := relIndex_eq_one.mp (by omega)
    exact hz ((g_M a true 1 z).mp (hj ht))

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three
