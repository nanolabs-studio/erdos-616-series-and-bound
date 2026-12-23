module

public import PivotPrivate
import all PivotPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Image

/-! A core of 3τ+1 points for a maximal intersection. -/
namespace Nano.Pivots
open Finset

public structure Block {α : Type} [DecidableEq α]
    (τ : ℕ) (F : Finset (Finset α)) (K A B : Finset α) : Prop where
  center : Center τ F A B
  count : K.card=(3*τ+1)
  left : (A ∩ K).card=(2*τ+1)
  right : (B ∩ K).card=(2*τ+1)

public structure Live {α : Type} [DecidableEq α]
    (τ : ℕ) (F : Finset (Finset α)) (K A B : Finset α) : Prop where
  block : Block τ F K A B
  reach : ∀ i ∈ A ∩ B, ∃ C, Arm F A B i C ∧ (C ∩ K).card=(2*τ+1)

variable {τ : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {i j p q x z : α} {E L : α → Finset α}
variable {K S T : Finset α}

public theorem block_of_top (h : Geometry τ F) (c : Center τ F A B)
    (b : Arm F A B i C) (d : Arm F A B j D) (ne : i ≠ j)
    (size : (C ∩ D).card=(2*τ)) :
    ∃ K : Finset α, Block τ F K A B ∧ (C ∩ K).card=(2*τ+1) ∧ (D ∩ K).card=(2*τ+1) := by
  have dis := arms_disjoint b d ne
  refine ⟨(A ∩ B) ∪ (C ∩ D),⟨c,?_,?_,?_⟩,?_,?_⟩
  · rw [card_union_of_disjoint dis,c.card,size]
    omega
  · rw [card_parts dis,inter_eq_right.mpr inter_subset_left,c.card,
      half_even h c b d ne (v:=τ) size]
    omega
  · rw [card_parts dis,inter_eq_right.mpr inter_subset_right,c.card,
      half_even h c.flip b.flip d.flip ne (v:=τ) size]
    omega
  · rw [card_parts dis,inter_comm C (A ∩ B),b.cut,card_singleton,
      inter_eq_right.mpr inter_subset_left,size]
    omega
  · rw [card_parts dis,inter_comm D (A ∩ B),d.cut,card_singleton,
      inter_eq_right.mpr inter_subset_right,size]
    omega

public theorem Block.flip (t : Block τ F K A B) : Block τ F K B A :=
  ⟨t.center.flip,t.count,t.right,t.left⟩

public theorem Live.flip (t : Live τ F K A B) : Live τ F K B A := by
  refine ⟨t.block.flip,?_⟩
  intro i hi
  obtain ⟨C,c,k⟩ := t.reach i (by rwa [inter_comm])
  exact ⟨C,c.flip,k⟩

public theorem Block.measures (t : Block τ F K A B) :
    A ∩ B ⊆ K ∧ K ⊆ A ∪ B := by
  have eq : A ∩ K ∩ (B ∩ K) = A ∩ B ∩ K := by
    ext z
    simp only [mem_inter]
    tauto
  have m := card_union_add_card_inter (A ∩ K) (B ∩ K)
  rw [eq,t.left,t.right,← union_inter_distrib_right] at m
  have l := card_le_card (show (A ∪ B) ∩ K ⊆ K from inter_subset_right)
  have r := card_le_card (show A ∩ B ∩ K ⊆ A ∩ B from inter_subset_left)
  rw [t.count] at l
  rw [t.center.card] at r
  have e : A ∩ B ∩ K = A ∩ B :=
    eq_of_subset_of_card_le inter_subset_left (by rw [t.center.card]; omega)
  have k : (A ∪ B) ∩ K = K :=
    eq_of_subset_of_card_le inter_subset_right (by rw [t.count]; omega)
  exact ⟨inter_eq_left.mp e,inter_eq_right.mp k⟩

public theorem Block.next (t : Block τ F K A B) (h : Geometry τ F) (a : Arm F A B i C)
    (ck : (C ∩ K).card=(2*τ+1)) : Block τ F K A C :=
  ⟨a.next h t.center,t.count,t.left,ck⟩

public theorem Block.omit (t : Block τ F K A B)
    (a : Arm F A B i C) (ck : (C ∩ K).card=(2*τ+1)) :
    K \ C = (A ∩ B).erase i := by
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨ne,inAB⟩ := mem_erase.mp hz
    exact mem_sdiff.mpr ⟨t.measures.1 inAB,fun zc => ne (a.unique inAB zc)⟩
  have w := card_sdiff_add_card_inter K C
  rw [inter_comm K C,ck,t.count] at w
  rw [card_erase_of_mem a.point.1,t.center.card]
  omega

public theorem Block.arm_inside (t : Block τ F K A B) (a : Arm F A B i C)
    (ck : (C ∩ K).card=(2*τ+1)) : K \ (A ∩ B) ⊆ C := by
  intro z hz
  obtain ⟨zk,no⟩ := mem_sdiff.mp hz
  by_contra bad
  have zn := mem_sdiff.mpr ⟨zk,bad⟩
  rw [t.omit a ck] at zn
  exact no (mem_erase.mp zn).2

public theorem Block.pair_of_rows (t : Block τ F K A B) (w : SmallOrMax τ F)
    (a : Arm F A B i C) (b : Arm F A B j D) (ne : i ≠ j)
    (ck : (C ∩ K).card=(2*τ+1)) (dk : (D ∩ K).card=(2*τ+1)) :
    C ∩ D = K \ (A ∩ B) := by
  have sub := subset_inter (t.arm_inside a ck) (t.arm_inside b dk)
  have high := w t.center a b ne
  symm
  apply eq_of_subset_of_card_le sub
  rw [card_sdiff_of_subset t.measures.1,t.count,t.center.card]
  omega

#print axioms block_of_top
#print axioms Block.flip
#print axioms Live.flip
#print axioms Block.measures
#print axioms Block.next
#print axioms Block.omit
#print axioms Block.arm_inside
#print axioms Block.pair_of_rows

end Nano.Pivots
