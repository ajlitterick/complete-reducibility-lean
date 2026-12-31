import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Diagonal.Hyperbolic
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Embeddings

/-! # The connected centraliser of diagonal SO₂ in Example 3.10(1–2) -/

open AlgebraicGeometry
universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal.Boundary

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {m d : ℕ}

local notation "P" => k × k
local notation "V" => (k × k) × k × k

private def scales (k : Type u) [Field k] :
    kˣ × kˣ →* (((k × k) × k × k) ≃ₗ[k] ((k × k) × k × k)) where
  toFun t := (scale k t.1).prodCongr (scale k t.2)
  map_one' := by simp only [Prod.fst_one, Prod.snd_one, map_one]; rfl
  map_mul' _ _ := by simp only [Prod.fst_mul, Prod.snd_mul, map_mul]; rfl

private lemma scales_injective : Function.Injective (scales k) := by
  intro t s he
  have h := DFunLike.congr_fun he ((1,0),(1,0))
  change ((t.1.val * 1,_),(t.2.val * 1,_)) = ((s.1.val * 1,_),(s.2.val * 1,_)) at h
  exact Prod.ext (Units.ext (by simpa using congrArg (fun x : V => x.1.1) h))
    (Units.ext (by simpa using congrArg (fun x : V => x.2.1) h))

variable [IsAlgClosed k] (b : (k × k) ≃ₗ[k] (Fin m → k))
  (e : ((k × k) × k × k) ≃ₗ[k] (Fin d → k))

local notation "H" => hyperbolicPlane k
local notation "ρ" => natural H b
local notation "C" => centraliser (doubledPlane k) e (Representation.prod ρ ρ)

private lemma scales_mem (t s : kˣ) : scales k (t,s) ∈ C := by
  constructor
  · apply mem_commutant.mpr
    intro g z
    have hg := (natural_range H b).le (show action ρ g ∈ _ from ⟨g,rfl⟩)
    rw [special_orthogonal_plane] at hg
    obtain ⟨a,ha⟩ := hg
    have hc (u : kˣ) : scale k u * action ρ g = action ρ g * scale k u := by
      rw [← ha, ← map_mul, mul_comm u a, map_mul]
    exact Prod.ext (DFunLike.congr_fun (hc t) z.1) (DFunLike.congr_fun (hc s) z.2)
  · apply blocks_le e plane_nd plane_nd (same H) b b
    · rw [special_orthogonal_plane]
      exact ⟨t,rfl⟩
    · rw [special_orthogonal_plane]
      exact ⟨s,rfl⟩

private lemma scales_component (t : kˣ × kˣ) : scales k t ∈ component e C := by
  let a := Gm.pointsEquiv k k
  have hr := torus_rational (LinearEquiv.refl k P)
  let r := linear ((torus (LinearEquiv.refl k P)).comp a.toMonoidHom)
  let o := Representation.trivial k (WithConv (GmHopf k →ₐ[k] k)) P
  have hleft (g) : action (r.prod o) g = (scale k (a g)).prodCongr 1 :=
    LinearEquiv.ext fun _ => rfl
  have hright (g) : action (o.prod r) g = LinearEquiv.prodCongr 1 (scale k (a g)) :=
    LinearEquiv.ext fun _ => rfl
  have hl := rational_le_component e (prod_rational hr (trivial_rational (W := P)))
    (S := C) (fun g => by
      rw [hleft g, ← map_one (scale k)]
      exact scales_mem b e (a g) 1)
  have hu := rational_le_component e (prod_rational (trivial_rational (W := P)) hr)
    (S := C) (fun g => by
      rw [hright g, ← map_one (scale k)]
      exact scales_mem b e 1 (a g))
  obtain ⟨g,hg⟩ := a.surjective t.1
  obtain ⟨u,ht⟩ := a.surjective t.2
  have hm := (component e C).mul_mem (hl ⟨g,rfl⟩) (hu ⟨u,rfl⟩)
  rw [hleft g, hright u, hg, ht] at hm
  exact hm

/-- Independent reciprocal scalings of the two hyperbolic planes give
an injective homomorphism into the connected centraliser of diagonal SO₂. -/
theorem plane_centraliser_tori :
    ∃ i : kˣ × kˣ →* ↥(component e C), Function.Injective i ∧
      ∀ t s, (i (t,s)).val = (scale k t).prodCongr (scale k s) :=
  ⟨(scales k).codRestrict _ (scales_component b e),
    fun _ _ h => scales_injective (congrArg Subtype.val h), fun _ _ => rfl⟩

/-- In part (1) the connected centraliser cannot be a one-dimensional
torus. The two block signs give distinct nonidentity involutions. -/
theorem plane_centraliser_not_one_torus (h₂ : (2 : k) ≠ 0) :
    ¬ Nonempty (↥(component e C) ≃* kˣ) := by
  rintro ⟨f⟩
  obtain ⟨i,hi,_⟩ := plane_centraliser_tori b e
  let j := f.toMonoidHom.comp i
  have hj : Function.Injective j := f.injective.comp hi
  have hn : (-1 : kˣ) ≠ 1 := by
    intro he
    have hm : (-1 : k) = 1 := congrArg Units.val he
    exact h₂ (by rw [← one_add_one_eq_two]; exact neg_eq_iff_add_eq_zero.mp hm)
  have unique (t : kˣ × kˣ) (ht : t ≠ 1) (hs : t ^ 2 = 1) : j t = -1 := by
    have he : (j t).val ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, ← map_pow, hs, map_one]; rfl
    exact Units.ext ((sq_eq_one_iff.mp he).resolve_left
      (fun h => ht (hj ((Units.ext h).trans (map_one j).symm))))
  have hl := unique (-1,1) (fun h => hn (congrArg Prod.fst h)) (by ext <;> simp)
  have hr := unique (1,-1) (fun h => hn (congrArg Prod.snd h)) (by ext <;> simp)
  exact hn (congrArg Prod.fst (hj (hl.trans hr.symm)))

/-- In particular in characteristic two, the connected centraliser in
part (2) contains an element which is not unipotent. -/
theorem plane_centraliser_not_unipotent : ∃ g ∈ component e C, ¬ IsUnipotentElem g := by
  classical
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset ({0,1} : Finset k)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha
  let t := Units.mk0 a ha.1
  let g := scales k (t,1)
  refine ⟨g,scales_component b e _,?_⟩
  rintro ⟨n,hn⟩
  let v : V := ((1,0),0)
  let A : Module.End k V := g.toLinearMap - 1
  have hv : A v = (a-1) • v := by
    change ((a * 1, (↑t⁻¹ : k) * 0), scale k 1 0) - v = _
    simp [v]
  have hp (r : ℕ) : (A ^ r) v = (a-1) ^ r • v := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, pow_succ]
  have h := hp n
  rw [show A ^ n = 0 from hn] at h
  exact pow_ne_zero n (sub_ne_zero.mpr ha.2) (by
    simpa [v] using congrArg (fun z : V => z.1.1) h.symm)

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal.Boundary
