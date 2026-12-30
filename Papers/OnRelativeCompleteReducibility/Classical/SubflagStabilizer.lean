import Papers.OnRelativeCompleteReducibility.Classical.Corollary
import Papers.OnRelativeCompleteReducibility.GL.Flags.SubspaceTest

/-! # A parabolic on one summand and the full linear group on the other -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] [IsAlgClosed k] {d : ℕ}
  {F D : Set (Submodule k (Fin d → k))} {U W : Submodule k (Fin d → k)}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}
  {H P Q : Subgroup (Pt k (Fin d))}

variable {c a : Cocharacter k (Spec[k] (GLHopf k (Fin d)))}
  {ρ σ : kˣ → Pt k (Fin d)} {x y : Pt k (Fin d)} {Z : Submodule k (Fin d → k)}

variable {J : ClassicalForm k (Fin d → k)} {m l : ℤ}
open Submodule

variable {A X : Submodule k (Fin d → k)}

omit [IsAlgClosed k] in
lemma move_eq_of_mem (h : ∀ v ∈ U, act x v ∈ U) : move x U = U := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [move, orderIsoMapComap_apply, map_le_iff_le_comap]; exact fun _ => h _
  · rw [move, orderIsoMapComap_apply, LinearEquiv.finrank_map_eq]

omit [IsAlgClosed k] in
lemma exists_restriction_point (hc : IsCompl U W) (f : Module.End k (Fin d → k))
    (hi : Function.Injective f) (hf : ∀ v ∈ U, f v ∈ U) :
    ∃ y : Pt k (Fin d), (∀ v ∈ U, act y v = f v) ∧ ∀ v ∈ W, act y v = v := by
  let g := f.comp (U.projection W hc) + W.projection U hc.symm
  have gu (v) (hv : v ∈ U) : g v = f v := by
    simp [g, projection_apply_of_mem_left hc hv, projection_apply_of_mem_right hc.symm hv]
  have gw (v) (hv : v ∈ W) : g v = v := by
    simp [g, projection_apply_of_mem_left hc.symm hv, projection_apply_of_mem_right hc hv]
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro v he
    obtain ⟨u, hu, w, hw, rfl⟩ := split_vector hc v
    rw [map_add, gu _ hu, gw _ hw] at he
    have he' := eq_neg_of_add_eq_zero_left he
    have h0 := Submodule.disjoint_def.mp hc.disjoint (f u) (hf u hu) (he'.symm ▸ W.neg_mem hw)
    have hu0 := hi (h0.trans (map_zero f).symm)
    simpa only [hu0, map_zero] using he
  obtain ⟨y, hy⟩ := act.surjective (LinearEquiv.ofInjectiveEndo g hg)
  rw [← show (LinearEquiv.ofInjectiveEndo g hg : (Fin d → k) → (Fin d → k)) = g from rfl,
    ← hy] at gu gw
  exact ⟨y, gu, gw⟩

/-- Stabilise a two-step flag U ≤ A and a fixed complement W of A. -/
noncomputable def splitStab (U A W : Submodule k (Fin d → k)) : Subgroup (Pt k (Fin d)) :=
  flagStab {U, A} ⊓ flagStab {W}

omit [IsAlgClosed k] in
lemma mem_splitStab (h1 : ∀ v ∈ U, act x v ∈ U) (h2 : ∀ v ∈ A, act x v ∈ A)
    (h3 : ∀ v ∈ W, act x v ∈ W) : x ∈ splitStab U A W := by
  refine ⟨?_, fun _ he => (show _ = W from he).symm ▸ move_eq_of_mem h3⟩
  intro Y hy
  rcases hy with rfl|he
  · exact move_eq_of_mem h1
  · exact (show Y = A from he).symm ▸ move_eq_of_mem h2

omit [IsAlgClosed k] in
lemma stable_inf_subflag (hu : U ≤ A) (hc : IsCompl A W)
    (hs : Stable (splitStab U A W) {X}) :
    Stable (flagStab {U, A}) {X ⊓ A} ∧ Stable (flagStab {W}) {X ⊓ W} := by
  constructor
  · rintro Y rfl x hx v ⟨hv, ha⟩
    have ht := stable_iff.mpr (show flagStab {U,A} ≤ flagStab {U,A} from le_rfl)
    have hA := ht A (.inr rfl) x hx
    obtain ⟨y, he, hw⟩ := exists_restriction_point hc (act x).toLinearMap (act x).injective hA
    have hy : y ∈ splitStab U A W := mem_splitStab
      (fun w h => by rw [he _ (hu h)]; exact ht _ (.inl rfl) x hx _ h)
      (fun w h => by rw [he _ h]; exact hA _ h) (fun w h => by rwa [hw _ h])
    exact ⟨by rw [← show act y v = act x v from he v ha]; exact hs X rfl y hy v hv, hA _ ha⟩
  · rintro Y rfl x hx v ⟨hv, hw⟩
    have hW := stable_iff.mpr (show flagStab {W} ≤ flagStab {W} from le_rfl) W rfl x hx
    obtain ⟨y, he, ha⟩ := exists_restriction_point hc.symm (act x).toLinearMap (act x).injective hW
    have hy : y ∈ splitStab U A W := mem_splitStab
      (fun w h => by rwa [ha _ (hu h)]) (fun w h => by rwa [ha _ h])
      (fun w h => by rw [he _ h]; exact hW _ h)
    exact ⟨by rw [← show act y v = act x v from he v hw]; exact hs X rfl y hy v hv, hW _ hw⟩

lemma splitStab_dichotomy (hu : U ≤ A) (hc : IsCompl A W)
    (hs : Stable (splitStab U A W) {X}) (hb : U ≠ ⊥) (ht : A ≠ ⊤) :
    U ≤ X ∨ X ≤ W := by
  by_cases hm : X ⊓ A = ⊥
  · right
    have : Infinite kˣ := infinite_units_of_infinite_field
    obtain ⟨a, ha⟩ := exists_ne (1 : kˣ)
    let f := (a : k) • (LinearMap.id : Module.End k (Fin d → k))
    have hi : Function.Injective f := fun v w he => smul_right_injective _ a.ne_zero he
    obtain ⟨y, he, hw⟩ := exists_restriction_point hc f hi (fun _ h => A.smul_mem _ h)
    have hy : y ∈ splitStab U A W := mem_splitStab
      (fun v h => by rw [he _ (hu h)]; exact U.smul_mem _ h)
      (fun v h => by rw [he _ h]; exact A.smul_mem _ h) (fun v h => by rwa [hw _ h])
    intro v hv
    obtain ⟨u, h1, z, h2, rfl⟩ := split_vector hc v
    have hi' := X.sub_mem (hs X rfl y hy _ hv) hv
    rw [map_add, he _ h1, hw _ h2, add_sub_add_right_eq_sub] at hi'
    have h0 := Submodule.disjoint_def.mp (disjoint_iff.mpr hm) _
      hi' (A.sub_mem (A.smul_mem (a : k) h1) h1)
    change (a : k) • u - u = 0 at h0
    have hn : (a : k) - 1 ≠ 0 := sub_ne_zero.mpr fun hh => ha (Units.ext hh)
    rw [← one_smul k u, smul_smul, mul_one, ← sub_smul, smul_eq_zero] at h0
    rwa [h0.resolve_left hn, zero_add]
  left
  have hf : IsStepFlag {U, A} := by
    refine ⟨?_, ?_⟩
    · simp [IsChain, Set.Pairwise, hu]
    · simp [hb, ht, show U ≠ ⊤ from fun he => ht (top_unique (he.ge.trans hu)),
        show A ≠ ⊥ from fun he => hb (bot_unique (hu.trans he.le))]
  have hmem : X ⊓ A ∈ steps (flagStab {U,A}) :=
    ⟨hm, fun he => ht (top_unique (he.ge.trans inf_le_right)),
      (stable_inf_subflag hu hc hs).1 _ rfl⟩
  rw [hf.stabilizer.2] at hmem
  rcases hmem with he|he
  · exact (Eq.ge he).trans inf_le_left
  · exact hu.trans ((Eq.ge he).trans inf_le_left)

end AlgebraicGeometry.GroupScheme.«GL»
