import AlgGroups.Structure.Kempf.RationalRep
import ReductiveReps.Weights.Splitting

/-! # The regular module of a group of order two -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

variable {k B G : Type u} [Field k] [CommRing B] [HopfAlgebra k B] [Group G]
local notation "Pt" => WithConv (B →ₐ[k] k)

/-- The regular module on functions with the action by left translations. -/
def regular (k G : Type u) [Field k] [Group G] : Representation k G (G → k) where
  toFun g := { toFun := fun v x => v (g⁻¹*x)
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun v => funext fun x =>
    congrArg v (by rw [inv_one,one_mul])
  map_mul' g h := LinearMap.ext fun v => funext fun x =>
    congrArg v (show (g*h)⁻¹*x = h⁻¹*(g⁻¹*x) by rw [mul_inv_rev,mul_assoc])

/-- Linear interpolation on the two distinct points. -/
theorem regular_rational (s : Pt) (hs : s ≠ 1) (h : ∀ g : Pt, g = 1 ∨ g = s) :
    IsRational (regular k Pt) := by
  have hx : ∃ a : B, s.ofConv a ≠ (1 : Pt).ofConv a := by
    by_contra! he
    exact hs (WithConv.ofConv_injective (AlgHom.ext he))
  obtain ⟨a,ha⟩ := hx
  intro ℓ v
  let f (g : Pt) := ℓ (regular k Pt g v)
  let e := (1 : Pt).ofConv a
  let c := (f s - f 1) / (s.ofConv a - e)
  refine ⟨algebraMap k B (f 1) + algebraMap k B c * (a - algebraMap k B e),fun g => ?_⟩
  rw [map_add,map_mul,map_sub,AlgHom.commutes,AlgHom.commutes,AlgHom.commutes]
  change f g = f 1 + c * (g.ofConv a - e)
  rcases h g with rfl|hg
  · simp [e]
  · rw [hg,show c * (s.ofConv a - e) = _ from div_mul_cancel₀ _ (sub_ne_zero.mpr ha)]
    abel

/-- In characteristic two there is no equivariant projection onto the
constant functions. -/
theorem regular_not_semisimple [CharP k 2] (s : G) (hs : s ≠ 1)
    (h : ∀ g : G, g = 1 ∨ g = s) :
    ¬ ((regular k G).restrict ⊤).IsSemisimpleRepresentation := by
  classical
  let ρ := (regular k G).restrict ⊤
  let z : G → k := fun _ => 1
  let E := k ∙ z
  have hf (g : (⊤ : Subgroup G)) (v : G → k) (hv : v ∈ E) : ρ g v = v := by
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul]
    rfl
  intro hss
  obtain ⟨p,hp,hi,hc⟩ := hss.exists_projection E fun g v hv => by
    rw [show ((regular k G).restrict ⊤) g v = v from hf g v hv]
    exact hv
  let a : (⊤ : Subgroup G) := ⟨s,mem_top _⟩
  let v : G → k := Pi.single 1 1
  have he : z = v + ρ a v := by
    ext x
    change (1 : k) = v x + v (s⁻¹*x)
    rcases h x with rfl|rfl <;> simp [v,hs]
  have hz := hi z (Submodule.mem_span_singleton_self z)
  have he' := congrArg p he
  change p z = p (v + ((regular k G).restrict ⊤) a v) at he'
  rw [hz,map_add,hc,show ((regular k G).restrict ⊤) a (p v) = p v from hf a _ (hp v)] at he'
  have hu := congrFun he' 1
  simp [z,CharTwo.add_self_eq_zero] at hu

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy
