import AlgGroups.Structure.Dynamic.ReductiveIntersection
import AlgGroups.Structure.Dynamic.SubgroupCocharacters
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Normaliser.Images

/-! # Proposition 3.8 and Corollary 3.9

Gruchot, Litterick and Röhrle, *Relative complete reducibility and
normalized subgroups*, Forum Math. Sigma 8 (2020), e30, Proposition 3.8
and Corollary 3.9.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Pointwise
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)

-- Pass to the reduced image of the restriction to M, so the surjective
-- reflection argument of Theorem 1 applies even when f(M) is proper in G'.
private theorem reflect_in_image [_root_.IsReduced A] (f : B →ₐc[k] A)
    (hf : Finite (pull f).ker) (c : Cocharacter k (Spec[k] A)) (x : Pt A)
    (hx : pull f x ∈ parSubgroup k k (cocharPush f c)) : x ∈ parSubgroup k k c := by
  let S := vanishingIdeal k B (pull f).range
  obtain ⟨q,hs,he⟩ := image_projection f
  have hk : (pull q).ker = (pull f).ker := by
    ext z
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← DFunLike.congr_fun he z,MonoidHom.comp_apply,
      map_eq_one_iff _ (kPointsPullHom_mk_injective (k := k) S)]
  have eq : cocharPush (mkH S) (cocharPush q c) = cocharPush f c := by
    apply cochar_ext_eval
    intro t
    rw [push_eval,push_eval,push_eval,← MonoidHom.comp_apply,he]
  refine reflect_parabolic q hs (hk.symm ▸ hf) c ?_
  rw [← kPointsPullHom_mem_parSubgroup_cocharPush_iff (mkH S) Ideal.Quotient.mk_surjective,
    eq,← MonoidHom.comp_apply,he]
  exact hx

-- Apply the same product and preimage calculation to P and L.
private theorem product_formulas {N M T : Type u} [Group N] [Group M] [Group T]
    (j : M →* N) (f : N →* T) (C W : Subgroup N) (U : Subgroup T)
    (he : ∀ x : N, ∃ y, (j y)⁻¹ * x ∈ C) (hc : C ≤ W)
    (hp : W ≤ U.comap f) (hr : ∀ y, f (j y) ∈ U → j y ∈ W) :
    (W.map f : Set T) = ((W ⊓ j.range : Subgroup N).map f : Set T) * (C.map f : Set T) ∧
    W.map f = U ⊓ f.range ∧ (U ⊓ f.range).comap f = W := by
  have hpre : U.comap f = W := by
    refine le_antisymm ?_ hp
    intro x hx
    obtain ⟨y,hy⟩ := he x
    have h : j y ∈ U.comap f := by
      simpa using (U.comap f).mul_mem hx ((U.comap f).inv_mem (hp (hc hy)))
    simpa using W.mul_mem (hr y h) (hc hy)
  refine ⟨?_,by rw [← hpre,map_comap_eq,inf_comm],?_⟩
  · ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨y,hy⟩ := he x
      have h : j y ∈ W := by simpa using W.mul_mem hx (W.inv_mem (hc hy))
      exact ⟨_,⟨j y,⟨h,y,rfl⟩,rfl⟩,_,⟨_,hy,rfl⟩,by simp only [← map_mul,mul_inv_cancel_left]⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨_,W.mul_mem hx.1 (hc hy),map_mul f x y⟩
  · exact le_antisymm (fun _ hx => hpre.le hx.1) fun x hx => ⟨hp hx,x,rfl⟩

variable (K : Ideal A) [K.IsHopfIdeal k]
local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A K
local notation "D₀" => identityComponentIdeal k (A ⧸ K)
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) D₀
local notation "X₀" => Subgroup.map (inc K) (V D₀)
local notation "N₀" => normaliserPoints k I₀
local notation "C₀" => centraliserPoints k I₀
local notation "Rₙ" => vanishingIdeal k A N₀
local notation "Cₙ" => Subgroup.comap (inc Rₙ) C₀

set_option maxHeartbeats 800000 in
/-- Journal Proposition 3.8. The inclusion j presents M ≤ N as in Lemma 3.1.
P and L are the inverse images in N of the ambient subgroups in G.
In particular the cocharacter c belongs to Y(M), as required by Remark 3.6. -/
theorem proposition_3_8 (_hG : IsReductive k (Spec[k] A)) (hK : IsReductive k (Spec[k] (A ⧸ K)))
    (J : Ideal A) [J.IsHopfIdeal k] (hm : IsReductive k (Spec[k] (A ⧸ J)))
    (hd : (V (identityComponentIdeal k (A ⧸ J))).map (inc J) = ⁅X₀,X₀⁆)
    (hf : Finite (V J ⊓ C₀ : Subgroup (Pt A)))
    (he : (N₀ : Set (Pt A)) = (V J : Set (Pt A)) * (C₀ : Set (Pt A)))
    (j : (A ⧸ Rₙ) →ₐc[k] (A ⧸ J)) (hj : j.comp (mkH Rₙ) = mkH J)
    (_hG' : IsReductive k (Spec[k] B))
    (f : B →ₐc[k] (A ⧸ Rₙ)) (hk : (pull f).ker ≤ Cₙ)
    (c : Cocharacter k (Spec[k] (A ⧸ J))) :
    let l := cocharPush (mkH J) c
    let d := cocharPush (j.comp f) c
    let P := (parSubgroup k k l).comap (inc Rₙ)
    let L := (leviSubgroup k k l).comap (inc Rₙ)
    let M := (pull j).range
    let F := pull f
    (P.map F : Set (Pt B)) = ((P ⊓ M : Subgroup _).map F : Set (Pt B)) * ((Cₙ).map F : Set (Pt B)) ∧
    P.map F = parSubgroup k k d ⊓ F.range ∧ (parSubgroup k k d ⊓ F.range).comap F = P ∧
    (L.map F : Set (Pt B)) = ((L ⊓ M : Subgroup _).map F : Set (Pt B)) * ((Cₙ).map F : Set (Pt B)) ∧
    L.map F = leviSubgroup k k d ⊓ F.range ∧ (leviSubgroup k k d ⊓ F.range).comap F = L := by
  intro l d P L M F
  let R := Rₙ
  have := isReduced_of_isReductive hK
  have := isReduced_of_isReductive hm
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K D₀
  have : IsDomain (A ⧸ I₀) := isDomain_of_bialgEquiv e
  have ij (x : Pt (A ⧸ J)) : inc R (pull j x) = inc J x := by
    change ((inc R).comp (pull j)) x = _
    rw [← kPointsPullHom_comp,hj]
  have prod (x : Pt (A ⧸ R)) : ∃ y, (pull j y)⁻¹ * x ∈ Cₙ := by
    have hx : inc R x ∈ (N₀ : Set (Pt A)) :=
      (reduced_normaliser I₀).2.le ((inc_range R).le ⟨_,rfl⟩)
    obtain ⟨m,hm',z,hz,eq⟩ := he.le hx
    obtain ⟨y,rfl⟩ := (inc_range (k := k) J).ge hm'
    refine ⟨y,?_⟩
    rw [mem_comap,map_mul,map_inv,ij,← eq,inv_mul_cancel_left]
    exact hz
  have fin : Finite (pull (j.comp f)).ker := by
    let g : (pull (j.comp f)).ker → ↥(V J ⊓ C₀ : Subgroup (Pt A)) := fun z =>
      ⟨inc J z,(inc_range J).le ⟨_,rfl⟩,by
        rw [← ij]
        exact mem_comap.mp (hk (show pull j z ∈ (pull f).ker from z.property))⟩
    exact Finite.of_injective g fun x y h => Subtype.ext
      (kPointsPullHom_mk_injective J (congrArg Subtype.val h))
  have hc : Cₙ ≤ L := by
    intro x hx
    refine (mem_leviSubgroup_iff_commute l _).mpr fun t => ?_
    apply Eq.symm
    apply (central_iff I₀ _).mp (mem_comap.mp hx)
    rw [comap_points K D₀]
    apply commutator_le_self
    rw [← hd,push_eval]
    exact ⟨_,(mem_killSubgroup_iff _ _).mpr
      (cocharEval_kills _ c (cocharFactorsThrough_identityComponentIdeal' c) t),rfl⟩
  let a := cocharPush j c
  have hl : l = cocharPush (mkH R) a := by
    apply cochar_ext_eval
    intro t
    rw [push_eval,push_eval,push_eval,ij]
  have hd' : d = cocharPush f a := by
    apply cochar_ext_eval
    intro t
    rw [push_eval,push_eval,push_eval,kPointsPullHom_comp,MonoidHom.comp_apply]
  have hp : P ≤ (parSubgroup k k d).comap F := by
    intro x hx
    rw [mem_comap,hd']
    apply kPointsPullHom_mem_parSubgroup_cocharPush
    rwa [mem_comap,hl,kPointsPullHom_mem_parSubgroup_cocharPush_iff _ Ideal.Quotient.mk_surjective] at hx
  have hL : L ≤ (leviSubgroup k k d).comap F := by
    intro x hx
    rw [mem_comap,hd']
    apply kPointsPullHom_mem_leviSubgroup_cocharPush
    rwa [mem_comap,hl,kPointsPullHom_mem_leviSubgroup_cocharPush_iff _ Ideal.Quotient.mk_surjective] at hx
  have p := product_formulas (pull j) F Cₙ P (parSubgroup k k d) prod
    (hc.trans (Subgroup.comap_mono (leviSubgroup_le_parSubgroup l k))) hp (by
      intro y hy
      rw [mem_comap,ij]
      exact kPointsPullHom_mem_parSubgroup_cocharPush _ c (reflect_in_image _ fin c y hy))
  refine ⟨p.1,p.2.1,p.2.2,product_formulas (pull j) F Cₙ L (leviSubgroup k k d) prod hc hL ?_⟩
  intro y hy
  rw [mem_comap,ij]
  exact kPointsPullHom_mem_leviSubgroup_cocharPush _ c (reflect_levi _ fin c hy)

set_option maxHeartbeats 600000 in
/-- Journal Proposition 3.8, specialisation to the quotient π : N → N/C. -/
theorem proposition_3_8_quotient (hG : IsReductive k (Spec[k] A))
    (hK : IsReductive k (Spec[k] (A ⧸ K)))
    (J : Ideal A) [J.IsHopfIdeal k] (hm : IsReductive k (Spec[k] (A ⧸ J)))
    (hd : (V (identityComponentIdeal k (A ⧸ J))).map (inc J) = ⁅X₀,X₀⁆)
    (hf : Finite (V J ⊓ C₀ : Subgroup (Pt A)))
    (he : (N₀ : Set (Pt A)) = (V J : Set (Pt A)) * (C₀ : Set (Pt A)))
    (j : (A ⧸ Rₙ) →ₐc[k] (A ⧸ J)) (hj : j.comp (mkH Rₙ) = mkH J)
    [_root_.IsReduced B] (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = Cₙ) (c : Cocharacter k (Spec[k] (A ⧸ J))) :
    let l := cocharPush (mkH J) c
    let d := cocharPush (j.comp π) c
    let P := (parSubgroup k k l).comap (inc Rₙ)
    let L := (leviSubgroup k k l).comap (inc Rₙ)
    let M := (pull j).range
    let F := pull π
    P.map F = (P ⊓ M : Subgroup _).map F ∧ P.map F = parSubgroup k k d ∧
    (parSubgroup k k d).comap F = P ∧
    L.map F = (L ⊓ M : Subgroup _).map F ∧ L.map F = leviSubgroup k k d ∧
    (leviSubgroup k k d).comap F = L := by
  obtain ⟨_,_,_,_,_,_,_,_,⟨_,_,hres⟩,_⟩ := lemma_3_1 hG K hK
  have hq := (hres B π hs hk).1
  have hc : (Cₙ).map (pull π) = ⊥ := (Subgroup.map_eq_bot_iff _).mpr hk.ge
  have ht := proposition_3_8 K hG hK J hm hd hf he j hj hq π hk.le c
  simpa only [hc,Subgroup.coe_bot,Set.singleton_one, mul_one,SetLike.coe_set_eq,
    MonoidHom.range_eq_top.mpr hs,inf_top_eq] using ht

-- If the quotient parabolic is the whole group then so is its Levi.
-- By Proposition 3.8 the ambient Levi then contains N, hence K°.
-- The values of c therefore lie in the finite group M ∩ C.
private theorem whole_of_normaliser_le_levi
    (hK : IsReductive k (Spec[k] (A ⧸ K)))
    (J : Ideal A) [J.IsHopfIdeal k] (hf : Finite (V J ⊓ C₀ : Subgroup (Pt A)))
    (c : Cocharacter k (Spec[k] (A ⧸ J)))
    (hl : ∀ x : Pt (A ⧸ Rₙ), inc Rₙ x ∈ leviSubgroup k k (cocharPush (mkH J) c)) :
    dynamicParabolic k A (cocharPush (mkH J) c) = ⊤ := by
  let l := cocharPush (mkH J) c
  let Z := V J ⊓ C₀
  have := isReduced_of_isReductive hK
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K D₀
  have : IsDomain (A ⧸ I₀) := isDomain_of_bialgEquiv e
  have hz (t : kˣ) : cocharEval l t ∈ Z := by
    refine ⟨by rw [push_eval]; exact (inc_range J).le ⟨_,rfl⟩,(central_iff I₀ _).mpr ?_⟩
    intro x hx
    have hx' : x ∈ V Rₙ := (mem_killSubgroup_iff _ _).mpr fun a ha =>
      (mem_killSubgroup_iff _ _).mp hx a ((reduced_normaliser I₀).1 ha)
    obtain ⟨y,rfl⟩ := (inc_range (k := k) Rₙ).ge hx'
    exact (mem_leviSubgroup_iff_commute l _).mp (hl y) t
  have htriv (t : kˣ) : cocharEval l t = 1 := by
    obtain ⟨s,rfl⟩ := CentreQuotient.units_pow_surj (Nat.card Z) Nat.card_pos t
    rw [CentreQuotient.cocharEval_pow]
    exact congrArg Subtype.val (pow_card_eq_one' (G := Z) (x := ⟨_,hz s⟩))
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  refine (mem_dynamicParabolic_mapMulEquiv_iff k A l y).mpr (leviSubgroup_le_parSubgroup l k ?_)
  exact (mem_leviSubgroup_iff_commute l y).mpr fun t => by rw [htriv,one_mul,mul_one]

-- Trivial radical gives [K°,K°] = K°. Use Lemma 3.1(1) to identify
-- the two families inside Y(G), including for disconnected K and M.
private theorem same_cocharacters (hK : IsReductive k (Spec[k] (A ⧸ K)))
    (hss : radicalPoints k ((A ⧸ K) ⧸ D₀) = ⊥)
    (J : Ideal A) [J.IsHopfIdeal k]
    (hd : (V (identityComponentIdeal k (A ⧸ J))).map (inc J) = ⁅X₀,X₀⁆)
    (l : Cocharacter k (Spec[k] A)) :
    (∃ v, (Kₛ).cocharacter k v = l) ↔ ∃ c, cocharPush (mkH J) c = l := by
  have := isReduced_of_isReductive hK
  have hder := radicalPoints_sup_derivedPoints (k := k) (A := (A ⧸ K) ⧸ D₀)
    (isReductive_quotient_identityComponentIdeal hK)
  rw [hss,bot_sup_eq] at hder
  have hx : ⁅X₀,X₀⁆ = X₀ := by
    rw [← map_commutator,← derived_map D₀,hder,Subgroup.map_top,inc_range]
  rw [hx] at hd
  rw [ClosedSubgroupScheme.exists_cocharacter_ofHopfIdeal_iff]
  constructor
  · intro hl
    let a := cocharRestrict K l hl
    have hj : CocharFactorsThrough J l := by
      apply (cocharFactorsThrough_iff_forall_cocharEval J l).mpr
      intro t
      have ht : cocharEval l t ∈ X₀ :=
        ⟨_,(mem_killSubgroup_iff _ _).mpr
          (cocharEval_kills _ a (cocharFactorsThrough_identityComponentIdeal' a) t),
          kPointsPullHom_cocharEval_cocharRestrict K l hl t⟩
      exact (mem_killSubgroup_iff _ _).mp
        ((inc_range J).le (map_le_range _ _ (hd.ge ht)))
    exact ⟨_,restrict_push J l hj⟩
  · rintro ⟨c,rfl⟩
    apply (cocharFactorsThrough_iff_forall_cocharEval K _).mpr
    intro t
    rw [push_eval]
    have ht : inc J (cocharEval c t) ∈ X₀ := hd.le
      ⟨_,(mem_killSubgroup_iff _ _).mpr
        (cocharEval_kills _ c (cocharFactorsThrough_identityComponentIdeal' c) t),rfl⟩
    exact (mem_killSubgroup_iff _ _).mp ((inc_range K).le (map_le_range _ _ ht))

set_option maxHeartbeats 1000000 in
/-- Journal Corollary 3.9. Semisimplicity of K° is expressed by triviality
of its radical. The quotient is given as in Theorem 1. -/
theorem corollary_3_9 (hG : IsReductive k (Spec[k] A)) (hK : IsReductive k (Spec[k] (A ⧸ K)))
    (hss : radicalPoints k ((A ⧸ K) ⧸ D₀) = ⊥)
    [_root_.IsReduced B] (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = Cₙ) (H : ClosedSubgroupScheme (Spec[k] (A ⧸ Rₙ))) :
    IsRelativelyGIrreducible k A Kₛ ((H.pointsSubgroup (baseSpec k)).map
      (affinePoints (A := A) (D := A ⧸ Rₙ) (mkH Rₙ))) ↔
    IsGIrreducible k B ((H.pointsSubgroup (baseSpec k)).map
      (affinePoints (A := B) (D := A ⧸ Rₙ) π)) := by
  obtain ⟨J,_,_,hm,_,hd,hf,he,⟨j,hj,hres⟩,_⟩ := lemma_3_1 hG K hK
  obtain ⟨hq,honto,hfin⟩ := hres B π hs hk
  have test := proposition_3_8_quotient K hG hK J hm hd hf he j hj π hs hk
  have actors := same_cocharacters K hK hss J hd
  rw [← transport_image,← transport_image]
  constructor
  · intro h d hp
    -- Only a positive multiple is guaranteed to lift, with unchanged parabolic.
    obtain ⟨n,hn,c,hpow⟩ := lift_power hm (j.comp π) honto hfin d
    let l := cocharPush (mkH J) c
    obtain ⟨_,him,hpre,_⟩ := test c
    obtain ⟨v,hv⟩ := (actors l).mpr ⟨c,rfl⟩
    have ht : dynamicParabolic k A l = ⊤ := by
      rw [← hv]
      apply h v
      rw [hv]
      rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      apply (mem_dynamicParabolic_mapMulEquiv_iff k A l _).mpr
      apply mem_comap.mp (hpre.le _)
      exact (hpow.mem_parSubgroup_iff hn _).mpr
        ((mem_dynamicParabolic_mapMulEquiv_iff k B d _).mp (hp ⟨_,⟨x,hx,rfl⟩,rfl⟩))
    -- Since P(l) = G, its intersection with N maps onto the whole quotient.
    apply top_unique
    intro y _
    obtain ⟨z,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := B) (T := k)).surjective y
    obtain ⟨x,rfl⟩ := hs z
    refine (mem_dynamicParabolic_mapMulEquiv_iff k B d _).mpr
      ((hpow.mem_parSubgroup_iff hn _).mp (him.le ⟨x,?_,rfl⟩))
    exact (mem_dynamicParabolic_mapMulEquiv_iff k A l _).mp (ht.ge (mem_top _))
  · intro h v hp
    obtain ⟨c,hc⟩ := (actors ((Kₛ).cocharacter k v)).mp ⟨v,rfl⟩
    rw [← hc] at hp ⊢
    let l := cocharPush (mkH J) c
    let b := cocharPush (j.comp π) c
    obtain ⟨_,him,_,_,_,hpreL⟩ := test c
    have ht : dynamicParabolic k B b = ⊤ := by
      apply h b
      rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      refine (mem_dynamicParabolic_mapMulEquiv_iff k B b _).mpr (him.le ⟨x,?_,rfl⟩)
      exact (mem_dynamicParabolic_mapMulEquiv_iff k A l _).mp (hp ⟨_,⟨x,hx,rfl⟩,rfl⟩)
    -- Pull back the whole Levi. Pulling back the parabolic alone gives only N ≤ P(l).
    have hl := dynamicLevi_eq_top_of_dynamicParabolic_eq_top hq b ht
    apply whole_of_normaliser_le_levi K hK J hf c
    intro x
    exact mem_comap.mp (hpreL.le ((mem_dynamicLevi_mapMulEquiv_iff k B b _).mp
      (hl.ge (mem_top _))))

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
