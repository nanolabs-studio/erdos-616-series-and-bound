module

public import PivotTransfer
import all PivotTransfer
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Image

namespace Nano.Pivots
open Finset
variable {t : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V W : Finset α} {i j p q x z : α} {E L : α → Finset α}

public theorem card_region_left (A B R : Finset α) :
    (R ∩ (A \ B)).card + (R ∩ (A ∩ B)).card = (R ∩ A).card := by
  have t := card_sdiff_add_card_inter (R ∩ A) B
  have eq : R ∩ (A \ B) = (R ∩ A) \ B := by
    ext z
    simp [and_assoc]
  rwa [eq,← inter_assoc]

public theorem card_region (A B R : Finset α) :
    (R ∩ region A B).card + 2 * (R ∩ (A ∩ B)).card =
    (R ∩ A).card + (R ∩ B).card := by
  have u := card_region_left A B R
  have v := card_region_left B A R
  rw [inter_comm B A] at v
  have d : Disjoint (R ∩ (A \ B)) (R ∩ (B \ A)) := by
    apply disjoint_left.mpr
    intro x h g
    exact (mem_sdiff.mp (mem_inter.mp h).2).2 (mem_sdiff.mp (mem_inter.mp g).2).1
  rw [region,inter_union_distrib_left,card_union_of_disjoint d]
  omega

public theorem outside_anchors (h : Geometry t F) (c : Center t F A B) (hd : D ∈ F) :
    t ≤ (D ∩ region A B).card := by
  obtain ⟨E,f⟩ := h.choose_fan c
  exact (f.hit_base h hd).trans
    (card_le_card (inter_subset_inter (fun _ x => x) (repeated_inside A B E)))

public theorem span_arms (h : Geometry t F) (c : Center t F A B)
    (b : Arm F A B i C) (d : Arm F A B j D) (ne : i ≠ j) :
    (A ∩ (C ∩ D)).card + (B ∩ (C ∩ D)).card = (C ∩ D).card := by
  have sm := h.split c b d ne
  have dis : Disjoint (C ∩ D) (A ∩ B) := by
    apply disjoint_left.mpr
    intro z hz h'
    have r := sm hz
    simp only [region,mem_union,mem_sdiff] at r
    rw [mem_inter] at h'
    tauto
  have e := card_region A B (C ∩ D)
  rw [inter_eq_left.mpr sm,disjoint_iff_inter_eq_empty.mp dis,card_empty,
      inter_comm _ A,inter_comm (C ∩ D) B] at e
  omega

public theorem half_bound (h : Geometry t F) (c : Center t F A B)
    (b : Arm F A B i C) (d : Arm F A B j D) :
    2*(A ∩ (C ∩ D)).card ≤ (C ∩ D).card+1 := by
  have e := card_region A C D
  have l := outside_anchors h (b.next h c) d.edge
  rw [inter_comm D A,h.tight c d,inter_comm D C,inter_comm D (A ∩ C),inter_assoc] at e
  omega

public theorem half_even (h : Geometry t F) (c : Center t F A B)
    (b : Arm F A B i C) (d : Arm F A B j D) (ne : i ≠ j) {v : ℕ}
    (size : (C ∩ D).card = 2*v) : (A ∩ (C ∩ D)).card = v := by
  have := span_arms h c b d ne
  have := half_bound h c b d
  have := half_bound h c.flip b.flip d.flip
  omega

public theorem arms_disjoint (b : Arm F A B i C) (d : Arm F A B j D) (ne : i ≠ j) :
    Disjoint (A ∩ B) (C ∩ D) := by
  apply disjoint_left.mpr
  intro z hz t
  exact ne ((b.unique hz (mem_inter.mp t).1).symm.trans (d.unique hz (mem_inter.mp t).2))

public theorem card_parts {Z : Finset α} (d : Disjoint U V) :
    (Z ∩ (U ∪ V)).card=(Z ∩ U).card+(Z ∩ V).card := by
  rw [inter_union_distrib_left,card_union_of_disjoint
    (Disjoint.mono inter_subset_right inter_subset_right d)]

public theorem Fan.common (f : Fan t F A B E) (h : Geometry t F) (hi : i ∈ A ∩ B)
    (hj : j ∈ A ∩ B) (ne : i ≠ j) : E i ∩ E j ⊆ repeated A B E :=
  fun _ hz => (f.repeat_iff h).mpr ⟨i,hi,j,hj,ne,hz⟩

public theorem Fan.transfer_host (f : Fan t F A B E) (h : Geometry t F) (hr : R ∈ F)
    (sz : (R ∩ repeated A B E).card = t) :
    ∃ G, Center t F R G ∧ Disjoint (R ∩ G) (repeated A B E) ∧
      repeated A B E ⊆ region R G := by
  obtain ⟨G,hg,dis⟩ := h.free (R ∩ repeated A B E) sz.le
  have miss : Disjoint (R ∩ G) (repeated A B E) := by
    refine disjoint_left.mpr fun z hz hw => ?_
    exact disjoint_left.mp dis (mem_inter.mpr ⟨(mem_inter.mp hz).1,hw⟩) (mem_inter.mp hz).2
  exact ⟨G,(f.transferred h hr hg miss).1,miss,f.transferred_repeat h hr hg miss⟩

public theorem arm_lateral (h : Geometry t F) (c : Center t F A B) (b : Arm F A B i C) :
    ((A ∩ C) \ B).card = t := by
  have v := card_sdiff_add_card_inter (A ∩ C) B
  rw [inter_assoc,inter_comm C B,←inter_assoc,b.cut,card_singleton,h.tight c b] at v
  omega

#print axioms card_region_left
#print axioms card_region
#print axioms outside_anchors
#print axioms span_arms
#print axioms half_bound
#print axioms half_even
#print axioms arms_disjoint
#print axioms card_parts
#print axioms Fan.common
#print axioms Fan.transfer_host
#print axioms arm_lateral

end Nano.Pivots
