module

public import PivotCap
import all PivotCap
public import PivotParity
import all PivotParity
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

public def SmallOrMax {α : Type} [DecidableEq α] (t : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ {A B C D i j}, Center t F A B → Arm F A B i C → Arm F A B j D → i ≠ j →
    (C ∩ D).card + 3 ≤ 2*t ∨ (C ∩ D).card=2*t

public theorem max_side (h : Geometry t F) (c : Center t F A B)
    (a : Arm F A B i C) (b : Arm F A B j D) (ne : i ≠ j)
    (size : (C ∩ D).card = 2*t) : (B ∩ C) \ A ⊆ D := by
  have sm : B ∩ (C ∩ D) ⊆ (B ∩ C) \ A := by
    intro x hx
    obtain ⟨hb,both⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hb,(mem_inter.mp both).1⟩,
      fun ha => disjoint_left.mp (arms_disjoint a b ne) (mem_inter.mpr ⟨ha,hb⟩) both⟩
  have eq := eq_of_subset_of_card_le sm (by
    rw [arm_lateral h c.flip a.flip,half_even h c.flip a.flip b.flip ne size])
  rw [← eq]
  exact Subset.trans inter_subset_right inter_subset_right

public theorem max_transfer (s : Start t F) (h : Geometry t F) (w : SmallOrMax t F)
    (c : Center t F A B) (a : Arm F A B i C) (b : Arm F A B j D) (ne : i ≠ j)
    (size : (C ∩ D).card = 2*t) (u : Arm F B C p H) (diff : i ≠ p)
    (zc : z ∈ C) (za : z ∉ A) (zb : z ∉ B) (zd : z ∉ D) (zh : z ∈ H) :
    Arm F B D p H := by
  have bc := a.flip.next h c.flip
  have back := a.flip.swap c.flip
  obtain ⟨pb,pc⟩ := mem_inter.mp u.point.1
  have pa : p ∉ A := fun hp => diff (back.unique u.point.1 hp).symm
  have pd := max_side h c a b ne size (mem_sdiff.mpr ⟨u.point.1,pa⟩)
  have cut : (C ∩ D ∩ H).card = t := by
    have sb : insert z (C ∩ D ∩ H) ⊆ C ∩ H := insert_subset
      (mem_inter.mpr ⟨zc,zh⟩) (inter_subset_inter inter_subset_left (fun _ x => x))
    have top := card_le_card sb
    rw [card_insert_of_notMem (show z ∉ C ∩ D ∩ H from
      fun hz => zd (mem_inter.mp (mem_inter.mp hz).1).2), h.tight bc.flip u.flip] at top
    have := s.small_trace a.edge b.edge size.le u.edge
    omega
  have eq := s.exact_center b.edge a.edge (by rw [inter_comm, size]) u.edge
    (by rw [inter_comm D C,size,cut];omega)
  have strict : (A ∩ H).card + 3 ≤ 2*t := by
    rcases w bc back u diff with small|large
    · exact small
    have high := half_even h bc.flip back.flip u.flip diff large
    have lim : insert z (insert p (C ∩ (A ∩ H))) ⊆ C ∩ H := by
      exact insert_subset (mem_inter.mpr ⟨zc,zh⟩)
        (insert_subset (mem_inter.mpr ⟨pc,u.point.2⟩)
          (inter_subset_inter (fun _ x => x) inter_subset_right))
    have zp : z ≠ p := fun e => zb (e.symm ▸ pb)
    have extra := card_le_card lim
    rw [card_insert_of_notMem (show z ∉ insert p (C ∩ (A ∩ H)) by
      simp only [mem_insert,mem_inter];tauto),
      card_insert_of_notMem (show p ∉ C ∩ (A ∩ H) from fun k =>
        pa (mem_inter.mp (mem_inter.mp k).2).1),high,h.tight bc.flip u.flip] at extra
    omega
  have small : (A ∩ (D ∩ H)).card < t := by
    have bound := outside_anchors h eq c.left
    have diff' := card_region D H A
    rw [h.tight c b] at diff'
    omega
  refine ⟨u.edge,?_⟩
  symm
  apply eq_of_subset_of_card_le
  · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_inter.mpr ⟨pb,pd⟩,u.point.2⟩)
  rw [card_singleton]
  apply card_le_one.mpr
  have unique : ∀ x ∈ B ∩ D ∩ H, x=p := by
    intro x hx
    obtain ⟨bd,xh⟩ := mem_inter.mp hx
    obtain ⟨xb,xd⟩ := mem_inter.mp bd
    by_cases xc : x ∈ C
    · exact u.unique (mem_inter.mpr ⟨xb,xc⟩) xh
    have xa : x ∈ A := Classical.byContradiction fun nx =>
      xc (max_side h c b a ne.symm (by rw [inter_comm,size]) (mem_sdiff.mpr ⟨bd,nx⟩))
    have inc : insert x (C ∩ D ∩ H) ⊆ insert p (A ∩ (D ∩ H)) := by
      apply insert_subset (mem_insert_of_mem (mem_inter.mpr ⟨xa,mem_inter.mpr ⟨xd,xh⟩⟩))
      intro y hy
      obtain ⟨cd,yh⟩ := mem_inter.mp hy
      obtain ⟨yc,yd⟩ := mem_inter.mp cd
      rcases mem_union.mp (h.split c a b ne cd) with l|r
      · exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_sdiff.mp l).1,mem_inter.mpr ⟨yd,yh⟩⟩)
      exact mem_insert.mpr (.inl (u.unique (mem_inter.mpr ⟨(mem_sdiff.mp r).1,yc⟩) yh))
    have lim := (card_le_card inc).trans (card_insert_le _ _)
    rw [card_insert_of_notMem (show x ∉ C ∩ D ∩ H from fun k =>
      xc (mem_inter.mp (mem_inter.mp k).1).1),cut] at lim
    omega
  exact fun {x} xh {y} yh => (unique x xh).trans (unique y yh).symm

#print axioms max_side
#print axioms max_transfer

end Nano.Pivots
