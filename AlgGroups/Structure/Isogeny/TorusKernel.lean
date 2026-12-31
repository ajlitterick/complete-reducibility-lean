import AlgGroups.Structure.Disconnected.CocharacterLifts
import AlgGroups.Structure.Disconnected.ComponentIndex
import AlgGroups.Structure.Dynamic.NormalContraction
import AlgGroups.Structure.Dynamic.Pushforward
import AlgGroups.Structure.Isogeny.Cocharacters
import AlgGroups.Structure.Radical.Commuting
import AlgGroups.Structure.Tori.ToriRigidity

/-! # Contraction for kernels with torus identity component

Only the identity component of the kernel needs to centralise G°.
The difference between two cocharacters with the same image is a
Laurent curve in that component, even before proving commutation.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A B : Type u} [Field k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [CommRing B] [HopfAlgebra k B]
local notation:max "Pt" Y:max => WithConv (Y →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "pull" g:max => kPointsPullHom (k := k) g

private theorem central_torus_component [_root_.IsReduced A] (C : Subgroup (Pt A)) (hC : C.Normal)
    (hT : IsTorus k (Spec[k] (A ⧸ closureIdentityIdeal C)))
    {x u : Pt A} (hx : x ∈ V (closureIdentityIdeal C))
    (hu : u ∈ V (identityComponentIdeal k A)) : Commute x u := by
  let I := closureIdentityIdeal C
  obtain ⟨_,⟨eD⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) (B := A ⧸ I) hT
  have hn : normaliserIdeal k A I ≤ identityComponentIdeal k A := by
    intro a ha
    have he : a = 0 := by
      apply eq_zero_of_forall_ofConv (k := k)
      intro g
      have hh (g y : Pt A) (hy : KillsIdeal k A I y) :
          KillsIdeal k A I (g * y * g⁻¹) :=
        (mem_killSubgroup_iff I _).mp (conj_mem_killSubgroup_closureIdentityIdeal
          (fun s hs => hC.conj_mem s hs g) ((mem_killSubgroup_iff I _).mpr hy))
      exact (killsIdeal_normaliserIdeal_kPoints_iff k A I g).mpr
        (fun y hy => ⟨hh g y hy,by simpa using hh g⁻¹ y hy⟩) a ha
    rw [he]
    exact Ideal.zero_mem _
  have hl : centraliserIdeal k A I ≤ identityComponentIdeal k A :=
    le_trans (identityComponent_normaliser_le_centraliser I eD)
      (comap_identityComponentIdeal_le _ _ hn (killsIdeal_one _))
  have hc : KillsIdeal k A (centraliserIdeal k A I) u :=
    fun a ha => (mem_killSubgroup_iff _ _).mp hu a (hl ha)
  exact (mul_inv_eq_iff_eq_mul.mp ((killsIdeal_centraliserIdeal_kPoints_iff k A I u).mp hc
    x ((mem_killSubgroup_iff _ _).mp hx))).symm

private theorem curve_component (C : Subgroup (Pt A)) (f : WithConv (A →ₐ[k] GmHopf k))
    (hf : ∀ t, convPost k A (laurentEvalT k t) f ∈ C)
    (h1 : convPost k A (laurentEvalT k 1) f = 1) (t : kˣ) :
    convPost k A (laurentEvalT k t) f ∈ V (closureIdentityIdeal C) := by
  have : (RingHom.ker f.ofConv.toRingHom).IsPrime := RingHom.ker_isPrime _
  have hker : closureIdentityIdeal C ≤ RingHom.ker f.ofConv.toRingHom := by
    refine closureIdentityIdeal_le C _ ?_ ?_
    · intro a ha
      apply eq_zero_of_forall_laurentEvalT_eq_zero
      intro s
      change laurentEvalT k s (f.ofConv a) = 0
      rw [← convPost_ofConv_apply]
      exact ha _ (hf s)
    · intro a ha
      rw [← h1,convPost_ofConv_apply]
      exact (congrArg (laurentEvalT k 1) (show f.ofConv a = 0 from ha)).trans (map_zero _)
  apply (mem_killSubgroup_iff _ _).mpr
  intro a ha
  rw [convPost_ofConv_apply,show f.ofConv a = 0 from hker ha,map_zero]

private theorem cochar_difference (π : B →ₐc[k] A) {c s : Cocharacter k (Spec[k] A)}
    {n : ℕ} (h : IsCocharPow (cocharPush π s) (cocharPush π c) n) (t : kˣ) :
    (cocharEval s t)⁻¹ * cocharEval c (t ^ n) ∈ V (closureIdentityIdeal (pull π).ker) := by
  let f := (toConv (cocharAlg k s))⁻¹ * (toConv (cocharAlg k c)) ^ n
  have hev (a : Cocharacter k (Spec[k] A)) (r : kˣ) :
      convPost k A (laurentEvalT k r) (toConv (cocharAlg k a)) = cocharEval a r := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro b
    rw [convPost_ofConv_apply,cocharEval_apply]
  have he (r : kˣ) : convPost k A (laurentEvalT k r) f =
      (cocharEval s r)⁻¹ * cocharEval c (r ^ n) := by
    unfold f
    rw [map_mul,map_inv,map_pow,hev,hev,CentreQuotient.cocharEval_pow]
  rw [← he]
  apply curve_component
  · intro r
    rw [he,MonoidHom.mem_ker,map_mul,map_inv,← push_eval,← push_eval,h,inv_mul_cancel]
  · rw [he,one_pow,cocharEval_one,cocharEval_one,inv_one,mul_one]

/-- For an element of U(c), replacing c by a lift through M of a
positive multiple of its projection leaves the contracting condition intact. -/
theorem transfer_uni_torus_kernel [_root_.IsReduced A] (π : B →ₐc[k] A)
    (hT : IsTorus k (Spec[k] (A ⧸ closureIdentityIdeal (pull π).ker)))
    {c s : Cocharacter k (Spec[k] A)} {n : ℕ} (hn : 0 < n)
    (h : IsCocharPow (cocharPush π s) (cocharPush π c) n)
    {u : Pt A} (hu : u ∈ uniSubgroup k k c) : u ∈ uniSubgroup k k s := by
  let I := identityComponentIdeal k A
  have hu' : u ∈ V I := mem_killSubgroup_of_mem_uniSubgroup I
    (fun g y hy => (inferInstance : (V I).Normal).conj_mem y hy g)
    (fun t => (mem_killSubgroup_iff _ _).mpr
      (cocharEval_kills I c (cocharFactorsThrough_identityComponentIdeal' c) t)) hu
  let φ : ℤ →+ ℤ := AddMonoidHom.mulLeft (n : ℤ)
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  have hφ : Function.Injective φ := fun _ _ hab => mul_left_cancel₀ hn'.ne' hab
  have key (a : A) : (orbitHom k k s u).ofConv a =
      AddMonoidAlgebra.mapDomainAlgHom k k φ ((orbitHom k k c u).ofConv a) := by
    refine sub_eq_zero.mp (eq_zero_of_forall_laurentEvalT_eq_zero _ fun t => ?_)
    have hc := central_torus_component _ (MonoidHom.normal_ker (pull π)) hT
      (cochar_difference π h t) hu'
    have hz : cocharEval s t * u * (cocharEval s t)⁻¹ =
        cocharEval c (t ^ n) * u * (cocharEval c (t ^ n))⁻¹ := by
      have he := congrArg (fun x => cocharEval s t * x * (cocharEval c (t ^ n))⁻¹) hc.eq
      simp only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] at he
      simpa only [mul_assoc] using he.symm
    rw [map_sub,laurentEvalT_mapDomain,sub_eq_zero,← convPost_ofConv_apply,
      ← convPost_ofConv_apply,convPost_laurentEvalT_orbitHom,convPost_laurentEvalT_orbitHom,hz]
  have hco (a : A) (i : ℤ) : u.ofConv (dynCoeff k s (n * i) a) = u.ofConv (dynCoeff k c i a) := by
    rw [← orbitHom_coeff,← orbitHom_coeff,key]
    exact Finsupp.mapDomain_apply_of_injective hφ _ i
  rw [mem_uniSubgroup_iff] at hu ⊢
  refine ⟨?_,fun a => by simpa only [mul_zero] using (hco a 0).trans (hu.2 a)⟩
  intro a j hj
  by_cases hi : j ∈ Set.range φ
  · obtain ⟨i,rfl⟩ := hi
    change u.ofConv (dynCoeff k s (n * i) a) = 0
    rw [hco]
    exact hu.1 _ _ (neg_of_mul_neg_right hj hn'.le)
  · rw [← orbitHom_coeff,key]
    exact Finsupp.mapDomain_of_notMem_range _ j hi

end AlgebraicGeometry.GroupScheme
