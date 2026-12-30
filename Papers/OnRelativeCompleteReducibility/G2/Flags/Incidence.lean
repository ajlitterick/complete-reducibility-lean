import Papers.OnRelativeCompleteReducibility.G2.Flags.Minimal
import AlgGroups.Structure.G2.Roots.RootOperations

/-! # Incidence and invariance inside the form group -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k] {F D : Set (Space k)} {U W : Space k} {u v : Transform k}

def Fixes (g : Transform k) (F : Set (Space k)) : Prop := ∀ U ∈ F, send g U = U

def Forced (F : Set (Space k)) (U : Space k) : Prop :=
  ∀ g : Transform k, Preserves g → Fixes g F → send g U = U

lemma Forced.mono (h : Forced D U) (hle : D ⊆ F) : Forced F U :=
  fun g hg hf => h g hg fun _ hw => hf _ (hle hw)

lemma fixes_union : Fixes u (F ∪ D) ↔ Fixes u F ∧ Fixes u D := by
  simp only [Fixes,Set.forall_mem_union]

lemma Preserves.fixes_lineFlag (h : Preserves u) :
    Fixes u (lineFlag U) ↔ send u U = U := by
  refine ⟨fun h => h _ (line_mem _),?_⟩
  intro he
  simp only [Fixes,lineFlag,Set.forall_mem_insert,Set.forall_mem_singleton,h.send_perp,
    h.send_delta,he,and_self]

lemma Preserves.fixes_planeFlag (h : Preserves u) :
    Fixes u (planeFlag U) ↔ send u U = U := by
  refine ⟨fun h => h _ (plane_mem _),?_⟩
  intro he
  simp only [Fixes,planeFlag,Set.forall_mem_insert,Set.forall_mem_singleton,h.send_perp,he,and_self]

@[simp] lemma send_symm_send (u : Transform k) (W : Space k) :
    send u.symm (send u W) = W := by
  ext x
  rw [mem_send,LinearEquiv.symm_symm,send_mem]

@[simp] lemma send_send_symm (u : Transform k) (W : Space k) :
    send u (send u.symm W) = W := send_symm_send u.symm W

lemma Forced.send_by (h : Forced F U) (hp : Preserves u) :
    Forced (send u '' F) (send u U) := by
  intro v hv hf
  have he := h _ ((hp.trans hv).trans hp.symm) (fun W hw => by
    rw [send_trans,send_trans,hf _ (Set.mem_image_of_mem _ hw),send_symm_send])
  rw [send_trans,send_trans] at he
  apply (send u.symm).injective
  rwa [send_symm_send]

lemma Forced.mem {x : V k} (h : Forced F U) (hp : Preserves u) (hf : Fixes u F)
    (hx : x ∈ U) : u x ∈ U := send_le_iff.mp (h u hp hf).le _ hx

lemma send_eq_of_le (hle : send u U ≤ U) : send u U = U :=
  Submodule.eq_of_le_of_finrank_eq hle (finrank_send _ _)

variable (k) in
def standardChamber : Set (Space k) := lineFlag (front k 1) ∪ planeFlag (front k 2)

lemma fixes_standard (hp : Preserves u) :
    Fixes u (standardChamber k) ↔ send u (front k 1) = front k 1 ∧
      send u (front k 2) = front k 2 := by
  rw [standardChamber,fixes_union,hp.fixes_lineFlag,hp.fixes_planeFlag]

lemma fixes_positive (d : Direction) (t : k) :
    Fixes (positive d t) (standardChamber k) := by
  rw [fixes_standard (preserves_positive _ _)]
  constructor
  · apply send_eq_of_le
    rw [send_le_iff]
    intro x hx
    obtain ⟨a,b,c,e,f,l⟩ := mem_front_1.mp hx
    rw [mem_front_1]
    cases d <;> simp [positive,longFirst_apply,longSecond_apply,up_apply,shortA_apply,
      shortB_apply,shortC_apply,a,b,c,e,f,l]
  · apply send_eq_of_le
    rw [send_le_iff]
    intro x hx
    obtain ⟨a,b,c,e,f⟩ := mem_front_2.mp hx
    rw [mem_front_2]
    cases d <;> simp [positive,longFirst_apply,longSecond_apply,up_apply,shortA_apply,
      shortB_apply,shortC_apply,a,b,c,e,f]

lemma Forced.positive_mem {x : V k} (h : Forced (standardChamber k) U) (d : Direction)
    (t : k) (hx : x ∈ U) : positive d t x ∈ U :=
  h.mem (preserves_positive _ _) (fixes_positive d t) hx

end SplitG2
