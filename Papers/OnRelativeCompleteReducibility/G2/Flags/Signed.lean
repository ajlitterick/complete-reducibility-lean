import Papers.OnRelativeCompleteReducibility.GL.Weights.FlagTransport
import Papers.OnRelativeCompleteReducibility.G2.Flags.WallFlags

/-! # Opposite pairs of the two standard types come from a single cocharacter -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k]
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin 7)))}
  {H P : Subgroup (Pt k (Fin 7))} {U W : Space k} {x : V k}
  {F D : Set (Space k)} {g : Pt k (Fin 7)}

theorem FormStabilizer.send_iff (h : FormStabilizer K) {u : Transform k} (hu : Preserves u) :
    Allowed K (send u '' F) ↔ Allowed K F := by
  obtain ⟨g,rfl⟩ := (act (k := k) (n := Fin 7)).surjective u
  exact allowed_move_iff ((h g).mpr hu)

theorem FormStabilizer.send_signed_iff (h : FormStabilizer K) {u : Transform k} (hu : Preserves u) :
    SignedFlags K (send u '' F) (send u '' D) ↔ SignedFlags K F D := by
  obtain ⟨g,rfl⟩ := (act (k := k) (n := Fin 7)).surjective u
  exact signedFlags_move_iff ((h g).mpr hu)

variable [IsAlgClosed k]

theorem swap_steps (s t : ℤ) :
    send swapAB '' steps (dynamicParabolic k _ (cocharOfWeights k (weights s t))) =
      steps (dynamicParabolic k _ (cocharOfWeights k (weights s t)).neg) := by
  obtain ⟨a,ha⟩ := (act (k := k) (n := Fin 7)).surjective swapAB
  rw [← ha]
  change move a '' _ = _
  rw [move_steps]
  congr 2
  apply conj_eq_iff_action.mpr
  intro z x
  rw [neg_cocharOfWeights, ha, act_scale, act_scale]
  ext i
  fin_cases i <;> simp [swapAB_apply, scale_apply, weights, -zpow_neg, neg_sub]

theorem FormStabilizer.signed_standard (h : FormStabilizer K) {s t : ℤ}
    (hs : steps (dynamicParabolic k _ (cocharOfWeights k (weights s t))) = F) :
    SignedFlags K F (send swapAB '' F) := by
  obtain ⟨r,hr⟩ := h.cochar s t
  exact ⟨r, by rw [hr,hs], by rw [hr,← swap_steps,hs]⟩

theorem FormStabilizer.signed_lines (h : FormStabilizer K)
    (hu : Singular U) (hd : Module.finrank k U = 1)
    (hw : Singular W) (he : Module.finrank k W = 1) (hc : Disjoint U (perp W)) :
    SignedFlags K (lineFlag U) (lineFlag W) := by
  obtain ⟨u,hp,h1,h2⟩ := singular_lines hu hd hw he hc
  rw [← h.send_signed_iff hp, hp.send_lineFlag, hp.send_lineFlag, h1, h2,
    rear, ← preserves_swapAB.send_lineFlag]
  exact h.signed_standard line_steps

theorem FormStabilizer.signed_planes (h : FormStabilizer K)
    (hu : Singular U) (hd : Module.finrank k U = 2)
    (hw : Singular W) (he : Module.finrank k W = 2) (hc : Disjoint U (perp W)) :
    SignedFlags K (planeFlag U) (planeFlag W) := by
  obtain ⟨u,hp,h1,h2⟩ := singular_planes hu hd hw he hc
  rw [← h.send_signed_iff hp, hp.send_planeFlag, hp.send_planeFlag, h1, h2,
    rear, ← preserves_swapAB.send_planeFlag]
  exact h.signed_standard plane_steps

end SplitG2
