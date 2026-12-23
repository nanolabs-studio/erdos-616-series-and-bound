module

public import PivotPinned
import all PivotPinned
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

public theorem DoubleNear.other_out (r : DoubleNear t F A B C D U i j q k) : q ∉ B := by
  intro b
  exact r.one ((r.left.first.swap r.left.center).unique
    (r.right.first.swap r.right.center).point.1 b).symm

public theorem DoubleNear.trace_left (r : DoubleNear t F A B C D U i j q k)
    (s : Start t F) (h : Geometry t F) (d : Drop t F A C D G z) :
    (G ∩ (B ∩ C)).card = t := by
  have ig := r.full s h d r.left.in_left
  have eq : G ∩ (B ∩ C) = insert i (((C ∩ D) \ A).erase z) := by
    rw [r.left.cut h,← d.common]
    ext x
    simp only [mem_inter,mem_insert,mem_sdiff]
    constructor
    · rintro ⟨xg,xi|⟨⟨xc,xd⟩,_⟩⟩
      · exact Or.inl xi
      exact Or.inr ⟨⟨xc,xd⟩,xg⟩
    rintro (xi|⟨⟨xc,xd⟩,xg⟩)
    · subst x
      exact ⟨ig,Or.inl rfl⟩
    refine ⟨xg,Or.inr ⟨⟨xc,xd⟩,fun xa => ?_⟩⟩
    exact (mem_sdiff.mp (d.sub (mem_inter.mpr ⟨mem_inter.mpr ⟨xa,xc⟩,xg⟩))).2 xd
  rw [eq,card_insert_of_notMem (show i ∉ ((C ∩ D) \ A).erase z from fun x =>
    (mem_sdiff.mp (mem_erase.mp x).2).2 (mem_inter.mp r.left.first.point.1).1),
    card_erase_of_mem d.inside,r.left.large]
  have := h.large
  omega

public theorem DoubleNear.anchor (r : DoubleNear t F A B C D U i j q k)
    (s : Start t F) (h : Geometry t F) (d : Drop t F A C D G z) : Center t F A G := by
  have qg := r.full s h d r.right.in_left
  have kg := r.reverse.full s h d.reverse r.right.reverse.in_left
  have qa := (mem_inter.mp r.right.first.point.1).1
  have ka := (mem_inter.mp r.right.second.point.1).1
  have qb := r.other_out
  have kb := r.reverse.other_out
  have qk := r.right.diff
  have sub : insert q (insert k (A ∩ B ∩ G)) ⊆ A ∩ G :=
    insert_subset (mem_inter.mpr ⟨qa,qg⟩) (insert_subset (mem_inter.mpr ⟨ka,kg⟩)
      (inter_subset_inter inter_subset_left (Subset.refl G)))
  have shift := card_le_card sub
  rw [card_insert_of_notMem (show q ∉ insert k (A ∩ B ∩ G) by
        simp only [mem_insert,mem_inter];tauto),
      card_insert_of_notMem (show k ∉ A ∩ B ∩ G by simp only [mem_inter];tauto)] at shift
  have ac := r.left.first.next h r.left.center
  have small := card_le_card d.sub
  rw [r.left.leftover h] at small
  have large := h.large
  have first := s.triangle ac.left ac.right d.first.right (by omega)
  rw [d.first.card] at first
  have enough := s.low ac.left d.first.right
  by_cases eq : (A ∩ G).card = t+1
  · exact ⟨ac.left,d.first.right,eq⟩
  have top := s.triangle ac.left r.left.center.right d.first.right (by omega)
  have bc := r.left.first.flip.next h r.left.center.flip
  have bound := outside_anchors h bc d.first.right
  have sum := card_region B C G
  rw [r.trace_left s h d,inter_comm G C,d.first.card,inter_comm G B] at sum
  exact (hit_arm_at_t h bc (r.left.first.flip.swap r.left.center.flip) d.first.right
    (by omega)).flip

public theorem DoubleNear.cross (r : DoubleNear t F A B C D U i j q k)
    (s : Start t F) (h : Geometry t F) (d : Drop t F A C D G z) :
    C ∩ G ⊆ A ∪ ((C ∩ D) \ A) := by
  let P := (A ∩ C) \ D
  let Q := ((C ∩ D) \ A).erase z
  have sub : P ∪ Q ⊆ C ∩ G := by
    apply union_subset
    · exact fun _ hx => mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).2,r.full s h d hx⟩
    dsimp [Q]
    rw [← d.common]
    exact inter_subset_inter inter_subset_left (Subset.refl G)
  have dis : Disjoint P Q := disjoint_left.mpr fun _ xp xq =>
    (mem_sdiff.mp xp).2 (mem_inter.mp (mem_sdiff.mp (mem_erase.mp xq).2).1).2
  have all := eq_of_subset_of_card_le sub (by
    rw [d.first.card,card_union_of_disjoint dis]
    dsimp [P,Q]
    rw [r.left.leftover h,card_erase_of_mem d.inside,r.left.large]
    omega)
  rw [← all]
  exact union_subset_union (Subset.trans sdiff_subset inter_subset_left) (erase_subset _ _)

#print axioms DoubleNear.other_out
#print axioms DoubleNear.trace_left
#print axioms DoubleNear.anchor
#print axioms DoubleNear.cross

end Nano.Pivots
