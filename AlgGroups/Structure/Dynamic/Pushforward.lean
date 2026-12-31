/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.RootDatum.BialgEquivTransport
import AlgGroups.Structure.Dynamic.LimitPoints
import AlgGroups.Structure.Dynamic.OpenCell
import AlgGroups.Structure.SimpleFactors.Projection

/-! # Cocharacters and dynamic subgroups under homomorphisms -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

section

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

omit [IsAlgClosed k] in
/-- The orbit map commutes with pulling back points along a bialgebra map `f : B → A`, for
cocharacters `c` of `Spec A` and `c'` of `Spec B` with `c' = π_f ∘ c`. -/
lemma orbitHom_pointsPullHom_of_bialgHom (f : B →ₐc[k] A)
    (c : Cocharacter k (Spec[k] A))
    (c' : Cocharacter k (Spec[k] B))
    (hcc : ∀ b, cocharAlg k c' b = cocharAlg k c (f b))
    (T : Type u) [CommRing T] [Algebra k T] (g : WithConv (A →ₐ[k] T)) :
    orbitHom k T c' (pointsPullHom f T g) = pointsPullHom f (GmHopf T) (orbitHom k T c g) := by
  have h1 : pointsPullHom f (GmHopf T) (cocharT k T c) = cocharT k T c' := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
    change (laurentMap k (Algebra.ofId k T)) (cocharAlg k c (f b)) =
      (laurentMap k (Algebra.ofId k T)) (cocharAlg k c' b)
    rw [hcc]
  dsimp only [orbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_mul, map_mul, map_inv, h1, convPost_pointsPullHom]

omit [IsAlgClosed k] in
lemma pointsPullHom_mem_parSubgroup_of_bialgHom (f : B →ₐc[k] A)
    (c : Cocharacter k (Spec[k] A))
    (c' : Cocharacter k (Spec[k] B))
    (hcc : ∀ b, cocharAlg k c' b = cocharAlg k c (f b))
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ parSubgroup k k c) :
    pointsPullHom f k g ∈ parSubgroup k k c' := by
  obtain ⟨ψ, hψ⟩ := hg
  refine ⟨pointsPullHom f _ ψ, ?_⟩
  rw [orbitHom_pointsPullHom_of_bialgHom f c c' hcc, ← hψ, convPost_pointsPullHom]

omit [IsAlgClosed k] in
lemma pointsPullHom_mem_leviSubgroup_of_bialgHom (f : B →ₐc[k] A)
    (c : Cocharacter k (Spec[k] A))
    (c' : Cocharacter k (Spec[k] B))
    (hcc : ∀ b, cocharAlg k c' b = cocharAlg k c (f b))
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ leviSubgroup k k c) :
    pointsPullHom f k g ∈ leviSubgroup k k c' := by
  change orbitHom k k c' (pointsPullHom f k g) = convPost k B (laurentConst k k) (pointsPullHom f k g)
  rw [orbitHom_pointsPullHom_of_bialgHom f c c' hcc,
    show orbitHom k k c g = convPost k A (laurentConst k k) g from hg, convPost_pointsPullHom]

/-- The cocharacter `π ∘ λ` of `Spec B`, for `f : B → A` the comorphism of `π`. -/
noncomputable abbrev cocharPush (f : B →ₐc[k] A) (c : Cocharacter k (Spec[k] A)) :
    Cocharacter k (Spec[k] B) := Cocharacter.map k (ofBialgHom f) c

omit [IsAlgClosed k] in
lemma cocharAlg_cocharPush (f : B →ₐc[k] A) (c : Cocharacter k (Spec[k] A)) (b : B) :
    cocharAlg k (cocharPush f c) b = cocharAlg k c (f b) := AlgHom.congr_fun (cocharAlg_map f c) b

omit [IsAlgClosed k] in
lemma cocharPush_neg (f : B →ₐc[k] A) (c : Cocharacter k (Spec[k] A)) :
    cocharPush f c.neg = (cocharPush f c).neg :=
  Cocharacter.ext _ (Category.assoc _ _ _)

omit [IsAlgClosed k] in
lemma kPointsPullHom_mem_parSubgroup_cocharPush (f : B →ₐc[k] A) (c : Cocharacter k (Spec[k] A))
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ parSubgroup k k c) : kPointsPullHom (k := k) f g ∈ parSubgroup k k (cocharPush f c) :=
  pointsPullHom_mem_parSubgroup_of_bialgHom f c _ (cocharAlg_cocharPush f c) hg

omit [IsAlgClosed k] in
lemma kPointsPullHom_mem_leviSubgroup_cocharPush (f : B →ₐc[k] A) (c : Cocharacter k (Spec[k] A))
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ leviSubgroup k k c) : kPointsPullHom (k := k) f g ∈ leviSubgroup k k (cocharPush f c) :=
  pointsPullHom_mem_leviSubgroup_of_bialgHom f c _ (cocharAlg_cocharPush f c) hg

omit [IsAlgClosed k] in
lemma kPointsPullHom_mem_uniSubgroup_cocharPush (f : B →ₐc[k] A) (c : Cocharacter k (Spec[k] A))
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ uniSubgroup k k c) : kPointsPullHom (k := k) f g ∈ uniSubgroup k k (cocharPush f c) := by
  obtain ⟨ψ, hψ, hψg⟩ := hg
  refine ⟨pointsPullHom f _ ψ, ?_, ?_⟩
  · rw [SetLike.mem_coe, MonoidHom.mem_ker] at hψ ⊢
    rw [convPost_pointsPullHom, hψ, map_one]
  · exact (convPost_pointsPullHom f _ ψ).trans ((congrArg _ hψg).trans
      (orbitHom_pointsPullHom_of_bialgHom f c _ (cocharAlg_cocharPush f c) k g).symm)

omit [IsAlgClosed k] in
/-- For a closed subgroup `Spec A ≤ Spec B` (`f` surjective) one has `P_λ(A) = P_{λ'}(B) ∩ A` on points. -/
lemma kPointsPullHom_mem_parSubgroup_cocharPush_iff (f : B →ₐc[k] A) (hf : Function.Surjective f) (c : Cocharacter k (Spec[k] A))
    (g : WithConv (A →ₐ[k] k)) : kPointsPullHom (k := k) f g ∈ parSubgroup k k (cocharPush f c) ↔ g ∈ parSubgroup k k c := by
  refine ⟨fun h => ?_, kPointsPullHom_mem_parSubgroup_cocharPush f c⟩
  rw [mem_parSubgroup_iff_negSucc] at h ⊢
  intro a n
  obtain ⟨b, rfl⟩ := hf a
  rw [← h b n]
  exact congrArg (fun x : WithConv (B →ₐ[k] GmHopf k) => (x.ofConv b).coeff (Int.negSucc n))
    (orbitHom_pointsPullHom_of_bialgHom f c _ (cocharAlg_cocharPush f c) k g).symm

omit [IsAlgClosed k] in
/-- The same for the Levi subgroups. -/
lemma kPointsPullHom_mem_leviSubgroup_cocharPush_iff (f : B →ₐc[k] A) (hf : Function.Surjective f) (c : Cocharacter k (Spec[k] A))
    (g : WithConv (A →ₐ[k] k)) : kPointsPullHom (k := k) f g ∈ leviSubgroup k k (cocharPush f c) ↔ g ∈ leviSubgroup k k c := by
  refine ⟨fun h => ?_, kPointsPullHom_mem_leviSubgroup_cocharPush f c⟩
  have h1 : orbitHom k k (cocharPush f c) (pointsPullHom f k g) = convPost k B (laurentConst k k) (pointsPullHom f k g) := h
  rw [orbitHom_pointsPullHom_of_bialgHom f c _ (cocharAlg_cocharPush f c), convPost_pointsPullHom] at h1
  change orbitHom k k c g = convPost k A (laurentConst k k) g
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  obtain ⟨b, rfl⟩ := hf a
  exact congrArg (fun x : WithConv (B →ₐ[k] GmHopf k) => x.ofConv b) h1

/-- **A surjective homomorphism of connected groups maps `U_λ` onto `U_{π ∘ λ}`.** -/
theorem exists_uniSubgroup_kPointsPullHom_eq [Algebra.FiniteType k A] [IsDomain A] [Algebra.FiniteType k B] [IsDomain B]
    (f : B →ₐc[k] A) (hf : Function.Injective f) (c : Cocharacter k (Spec[k] A)) {v : WithConv (B →ₐ[k] k)}
    (hv : v ∈ uniSubgroup k k (cocharPush f c)) : ∃ u ∈ uniSubgroup k k c, kPointsPullHom (k := k) f u = v := by
  set c' := cocharPush f c with hc'
  have ftA : Algebra.FiniteType k (A ⧸ dynamicUnipotentIdeal k A c) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have ftB : Algebra.FiniteType k (B ⧸ dynamicUnipotentIdeal k B c') :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have hdA : IsDomain (A ⧸ dynamicUnipotentIdeal k A c) := isDomain_dynamicUnipotent c
  have hle : ∀ b ∈ dynamicUnipotentIdeal k B c', f b ∈ dynamicUnipotentIdeal k A c := by
    intro b hb
    by_contra hne
    have hne' : Ideal.Quotient.mk (dynamicUnipotentIdeal k A c) (f b) ≠ 0 := fun h => hne (Ideal.Quotient.eq_zero_iff_mem.mp h)
    obtain ⟨χ, hχ⟩ := exists_algHom_ne_zero_of_isReduced (k := k) hne'
    let x := WithConv.toConv χ
    have hx := (killsIdeal_unipotent_iff k _).mp (killsIdeal_kPointsPullHom_mk (dynamicUnipotentIdeal k A c) x)
    exact hχ ((killsIdeal_unipotent_iff k _).mpr (kPointsPullHom_mem_uniSubgroup_cocharPush f c hx) b hb)
  have hinj : ∀ b, f b ∈ dynamicUnipotentIdeal k A c → b ∈ dynamicUnipotentIdeal k B c' := by
    intro b hb
    by_contra hne
    rw [← Cocharacter.neg_neg_eq c'] at hne
    obtain ⟨b₁, hb₁, h⟩ := exists_ne_zero_of_notMem_dynamicUnipotentIdeal_neg c'.neg hne
    refine hb₁ (hf ((eq_zero_of_forall_cell c.neg fun u p hu hp => ?_).trans (map_zero f).symm))
    rw [Cocharacter.neg_neg_eq] at hu
    have hp' := (killsIdeal_parabolic_iff k p).mp hp
    have h1 := h (kPointsPullHom (k := k) f u) (kPointsPullHom (k := k) f p) ?_ ?_ (hu _ hb)
    · rw [← map_mul] at h1; exact h1
    · rw [Cocharacter.neg_neg_eq]
      exact (killsIdeal_unipotent_iff k _).mpr (kPointsPullHom_mem_uniSubgroup_cocharPush f c ((killsIdeal_unipotent_iff k u).mp hu))
    · refine (killsIdeal_parabolic_iff k _).mpr ?_
      rw [hc', ← cocharPush_neg]
      exact kPointsPullHom_mem_parSubgroup_cocharPush f c.neg hp'
  let g : (B ⧸ dynamicUnipotentIdeal k B c') →ₐc[k] A ⧸ dynamicUnipotentIdeal k A c :=
    quotLiftBialgHom _ ((Bialgebra.Quotient.mkBialgHom (R := k) (dynamicUnipotentIdeal k A c)).comp f)
      fun b hb => Ideal.Quotient.eq_zero_iff_mem.mpr (hle b hb)
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hinj b (Ideal.Quotient.eq_zero_iff_mem.mp hx))
  obtain ⟨w, hw⟩ := exists_kPointsPullHom_mk_eq _ ((killsIdeal_unipotent_iff k v).mpr hv)
  obtain ⟨z, rfl⟩ := kPointsPullHom_surjective_of_injective g hg w
  exact ⟨kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) (dynamicUnipotentIdeal k A c)) z,
    (killsIdeal_unipotent_iff k _).mp (killsIdeal_kPointsPullHom_mk _ z), hw⟩

section Surjection

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] {p : B →ₐc[k] A} (hp : Function.Surjective p)
include hp

omit [IsAlgClosed k] in
lemma injective_kPointsPullHom_of_surjective : Function.Injective (kPointsPullHom (k := k) p) := fun g h hgh => by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  obtain ⟨b, rfl⟩ := hp a
  exact congrArg (fun z : WithConv (B →ₐ[k] k) => z.ofConv b) hgh

omit [IsAlgClosed k] in
/-- A point which kills the kernel of `p : B → A` comes from `A`. -/
lemma exists_kPointsPullHom_eq_of_surj_of_forall {r : WithConv (B →ₐ[k] k)} (hr : ∀ b, p b = 0 → r.ofConv b = 0) : ∃ s, kPointsPullHom (k := k) p s = r := by
  have h1 : ∀ x y, p x = p y → r.ofConv x = r.ofConv y := fun x y h => by
    rw [← sub_eq_zero, ← map_sub]; exact hr _ (by rw [map_sub, h, sub_self])
  have h2 : ∀ a, p (Function.surjInv hp a) = a := Function.surjInv_eq hp
  refine ⟨WithConv.toConv
    { toFun := fun a => r.ofConv (Function.surjInv hp a)
      map_one' := (h1 _ 1 (by rw [h2, map_one])).trans (map_one _)
      map_mul' := fun x y => (h1 _ (Function.surjInv hp x * Function.surjInv hp y) (by rw [h2, map_mul, h2, h2])).trans (map_mul _ _ _)
      map_zero' := (h1 _ 0 (by rw [h2, map_zero])).trans (map_zero _)
      map_add' := fun x y => (h1 _ (Function.surjInv hp x + Function.surjInv hp y) (by rw [h2, map_add, h2, h2])).trans (map_add _ _ _)
      commutes' := fun c => (h1 _ (algebraMap k B c) (by rw [h2, AlgHomClass.commutes])).trans (AlgHom.commutes _ _) }, ?_⟩
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
  exact h1 _ _ (h2 (p b))

omit [IsAlgClosed k] in
/-- `U_λ(A) = U_{λ'}(B) ∩ A` on points. -/
lemma kPointsPullHom_mem_uniSubgroup_cocharPush_iff (c : Cocharacter k (Spec[k] A)) (s : WithConv (A →ₐ[k] k)) :
    kPointsPullHom (k := k) p s ∈ uniSubgroup k k (cocharPush p c) ↔ s ∈ uniSubgroup k k c := by
  refine ⟨fun h1 => ?_, kPointsPullHom_mem_uniSubgroup_cocharPush p c⟩
  have h2 : s ∈ parSubgroup k k c := (kPointsPullHom_mem_parSubgroup_cocharPush_iff p hp c s).1 (mem_parSubgroup_of_mem_uniSubgroup h1)
  have h3 := limitMapPoints_inv_mul_mem_uniSubgroup c h2
  have h4 := kPointsPullHom_mem_uniSubgroup_cocharPush p c h3
  have h5 := kPointsPullHom_mem_leviSubgroup_cocharPush p c (limitMapPoints_mem_leviSubgroup c ⟨s, h2⟩)
  rw [map_mul, map_inv] at h4
  have h6 := mul_mem h4 (inv_mem h1)
  rw [mul_inv_cancel_right] at h6
  have h7 := inv_eq_one.1 (eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup _ (inv_mem h5) h6)
  have h8 := injective_kPointsPullHom_of_surjective hp (h7.trans (map_one (kPointsPullHom (k := k) p)).symm)
  rwa [h8, inv_one, one_mul] at h3

end Surjection

end

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B]

/-- Evaluation commutes with any pushforward, including noninjective
maps of the coordinate algebras. -/
theorem kPointsPullHom_cocharEval (f : B →ₐc[k] A)
    (c : Cocharacter k (Spec[k] A)) (t : kˣ) :
    kPointsPullHom (k := k) f (cocharEval (k := k) c t) =
      cocharEval (k := k) (cocharPush f c) t := by
  apply WithConv.ofConv_injective
  ext b
  change (cocharEval (k := k) c t).ofConv (f b) = _
  rw [cocharEval_apply, cocharEval_apply, cocharAlg_cocharPush]

end AlgebraicGeometry.GroupScheme
