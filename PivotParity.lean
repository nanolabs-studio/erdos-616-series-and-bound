module

public import PivotForce
import all PivotForce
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
variable {H J K Z : Finset α} {k : α}

public theorem Fan.no_short_side (f : Fan t F A B E) (h : Geometry t F) (cap : Bound t F)
    (inc : repeated A B E ⊆ W) (sub : W ⊆ region A B)
    (size : (A ∩ W).card = t) : False := by
  obtain ⟨i,hi,q,hq,qw⟩ := f.some_gap h cap size
  obtain ⟨qa,qb⟩ := mem_sdiff.mp hq
  have iq : i ≠ q := fun e => qb (e ▸ (mem_inter.mp hi).2)
  have a := f.arm i hi
  obtain ⟨D,d⟩ := h.pick (a.next h f.base) qa
  have touch : t ≤ (D ∩ W).card := (f.hit_base h d.edge).trans
    (card_le_card (inter_subset_inter (fun _ z => z) inc))
  obtain ⟨j,hj,k,hk,ij,ik,jk,jd,kd⟩ := omitted_pair h cap f.base a d qb qw sub touch
  have out : ∀ u ∈ A ∩ B, i ≠ u → q ∉ E u := by
    intro u hu iu xq
    exact qw (inc (f.common h hi hu iu (mem_inter.mpr ⟨(mem_inter.mp qa).2,xq⟩)))
  obtain ⟨L,g,eq⟩ := h.fan_at (a.flip.next h f.base.flip) (a.flip.swap f.base.flip)
  obtain ⟨big,yj,zj⟩ := same_complement h f.base a (f.arm j hj) d ij iq
    (out j hj ij) jd g eq sub
  obtain ⟨_,yk,zk⟩ := same_complement h f.base a (f.arm k hk) d ik iq
    (out k hk ik) kd g eq sub
  have large := common_too_large sub (repeated_inside B (E i) L)
    (opposite_gain d qw sub size touch) (Subset.trans (f.common h hj hk jk) inc) big yj yk zj zk
  exact Nat.not_lt_of_ge large
    (bound_left h cap f.base.flip (f.arm j hj).flip (f.arm k hk).flip jk)

public theorem Fan.hit_full (f : Fan t F A B E) (h : Geometry t F) (cap : Bound t F)
    (hr : R ∈ F) : t+1 ≤ (R ∩ repeated A B E).card := by
  by_contra fail
  have lower := f.hit_base h hr
  have size : (R ∩ repeated A B E).card = t := by omega
  obtain ⟨G,c,miss,sub⟩ := f.transfer_host h hr size
  obtain ⟨L,g,inc⟩ := f.relabel h hr c.right miss
  exact g.no_short_side h cap inc sub size

public theorem outside_full (h : Geometry t F) (cap : Bound t F)
    (c : Center t F A B) (hd : D ∈ F) :
    t+1 ≤ (D ∩ region A B).card := by
  obtain ⟨E,f⟩ := h.choose_fan c
  exact (f.hit_full h cap hd).trans
    (card_le_card (inter_subset_inter (fun _ x => x) (repeated_inside A B E)))

public theorem exact_half_bound (h : Geometry t F) (cap : Bound t F)
    (c : Center t F A B) (b : Arm F A B i C) (d : Arm F A B j D) :
    2*(A ∩ (C ∩ D)).card ≤ (C ∩ D).card := by
  have e := card_region A C D
  have l := outside_full h cap (b.next h c) d.edge
  rw [inter_comm D A,h.tight c d,inter_comm D C,inter_comm D (A ∩ C),inter_assoc] at e
  omega

public theorem equal_projections (h : Geometry t F) (cap : Bound t F)
    (c : Center t F A B) (b : Arm F A B i C) (d : Arm F A B j D) (ne : i ≠ j) :
    (C ∩ D).card = 2 * (A ∩ (C ∩ D)).card ∧
    (A ∩ (C ∩ D)).card = (B ∩ (C ∩ D)).card ∧
    (A ∩ (C ∩ D)).card + 2 ≤ t := by
  have := exact_half_bound h cap c b d
  have := exact_half_bound h cap c.flip b.flip d.flip
  have := span_arms h c b d ne
  have := cap c b d ne
  omega

#print axioms Fan.no_short_side
#print axioms Fan.hit_full
#print axioms outside_full
#print axioms exact_half_bound
#print axioms equal_projections

end Nano.Pivots
