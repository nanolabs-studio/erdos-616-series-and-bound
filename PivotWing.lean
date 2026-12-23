module

public import PivotBudget
import all PivotBudget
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

public structure Near {α : Type} [DecidableEq α] (t : ℕ) (F : Finset (Finset α))
    (A B C D : Finset α) (i j : α) : Prop where
  center : Center t F A B
  first : Arm F A B i C
  second : Arm F A B j D
  diff : i ≠ j
  small : (A ∩ C ∩ D).card + 1 = t
  large : ((C ∩ D) \ A).card = t

public theorem Near.reverse (r : Near t F A B C D i j) : Near t F A B D C j i :=
  ⟨r.center,r.second,r.first,r.diff.symm,
   by rw [inter_assoc,inter_comm D C,← inter_assoc];exact r.small,
   by rw [inter_comm D C];exact r.large⟩

public theorem Near.size (r : Near t F A B C D i j) : (C ∩ D).card+1=2*t := by
  have sum := card_sdiff_add_card_inter (C ∩ D) A
  rw [inter_comm _ A,← inter_assoc,r.large] at sum
  have := r.small
  omega

public theorem Near.sub (r : Near t F A B C D i j) (h : Geometry t F) :
    (C ∩ D) \ A ⊆ B := by
  intro z hz
  obtain ⟨both,out⟩ := mem_sdiff.mp hz
  exact (mem_sdiff.mp ((mem_union.mp (h.split r.center r.first r.second r.diff both)).resolve_left
    (fun hx => out (mem_sdiff.mp hx).1))).1

public theorem Near.leftover (r : Near t F A B C D i j) (h : Geometry t F) :
    ((A ∩ C) \ D).card = 2 := by
  have u := card_sdiff_add_card_inter (A ∩ C) D
  rw [h.tight r.center r.first] at u
  have := r.small
  omega

public theorem Near.in_left (r : Near t F A B C D i j) : i ∈ (A ∩ C) \ D :=
  mem_sdiff.mpr ⟨(r.first.swap r.center).point.1,fun v =>
    r.diff (r.second.unique r.first.point.1 v)⟩

public theorem Near.cut (r : Near t F A B C D i j) (h : Geometry t F) :
    B ∩ C = insert i ((C ∩ D) \ A) := by
  symm
  apply eq_of_subset_of_card_le
  · apply insert_subset (r.first.flip.swap r.center.flip).point.1
    exact fun _ hx => mem_inter.mpr ⟨r.sub h hx,(mem_inter.mp (mem_sdiff.mp hx).1).1⟩
  rw [h.tight r.center.flip r.first.flip,card_insert_of_notMem
    (show i ∉ (C ∩ D) \ A from fun hx => (mem_sdiff.mp hx).2
      (mem_inter.mp r.first.point.1).1),r.large]

public theorem Near.switch_bound (r : Near t F A B C D i j)
    (s : Start t F) (h : Geometry t F) (u : Arm F A C q H)
    (nq : q ∉ D) (iq : i ≠ q) :
    D ∩ H ⊆ A ∪ C ∧ j ∉ H := by
  have ac := r.first.next h r.center
  have empty : Disjoint (A ∩ C ∩ D) H := by
    refine disjoint_left.mpr fun x hx hg => ?_
    have e := u.unique (mem_inter.mp hx).1 hg
    exact nq (e ▸ (mem_inter.mp hx).2)
  have lim := s.four r.center.left r.first.edge r.second.edge u.edge empty
  rw [ac.card,h.tight r.center r.second,h.tight ac u,h.tight ac.flip u.flip,
    u.cut,card_singleton] at lim
  have sz := r.size
  have sm := r.small
  have sub : D ∩ H ⊆ A ∪ C := by
    apply sdiff_eq_empty_iff_subset.mp
    apply card_eq_zero.mp
    omega
  refine ⟨sub,?_⟩
  intro jh
  have rest : H ∩ region B D ⊆ H ∩ A := by
    intro x hx
    obtain ⟨xh,xr⟩ := mem_inter.mp hx
    refine mem_inter.mpr ⟨xh,?_⟩
    by_contra xa
    rcases mem_union.mp xr with xb|xd
    · obtain ⟨xb,nd⟩ := mem_sdiff.mp xb
      have be := h.split ac (r.first.swap r.center) u iq (mem_inter.mpr ⟨xb,xh⟩)
      have xc := (mem_sdiff.mp ((mem_union.mp be).resolve_left
        (fun z => xa (mem_sdiff.mp z).1))).1
      have bc : x ∈ B ∩ C := mem_inter.mpr ⟨xb,xc⟩
      rw [r.cut h] at bc
      rcases mem_insert.mp bc with xi | ht
      · exact xa (xi.symm ▸ (mem_inter.mp r.first.point.1).1)
      exact nd (mem_inter.mp (mem_sdiff.mp ht).1).2
    obtain ⟨xd,nb⟩ := mem_sdiff.mp xd
    have xc := (mem_union.mp (sub (mem_inter.mpr ⟨xd,xh⟩))).resolve_left xa
    exact nb (r.sub h (mem_sdiff.mpr ⟨mem_inter.mpr ⟨xc,xd⟩,xa⟩))
  have qb : q ∉ B := fun b => iq ((r.first.swap r.center).unique u.point.1 b).symm
  have qj : q ≠ j := fun z => nq (z.symm ▸ r.second.point.2)
  have ja := (mem_inter.mp r.second.point.1).1
  have jb := (mem_inter.mp r.second.point.1).2
  have qa := (mem_inter.mp u.point.1).1
  have jd := r.second.point.2
  have lo : insert q (insert j (H ∩ region B D)) ⊆ H ∩ A :=
    insert_subset (mem_inter.mpr ⟨u.point.2,qa⟩) (insert_subset (mem_inter.mpr ⟨jh,ja⟩) rest)
  have ct := card_le_card lo
  rw [card_insert_of_notMem (show q ∉ insert j (H ∩ region B D) by
        simp only [mem_insert,region,mem_inter,mem_union,mem_sdiff];tauto),
      card_insert_of_notMem (show j ∉ H ∩ region B D by
        simp only [region,mem_inter,mem_union,mem_sdiff];tauto),
      inter_comm H A,h.tight ac u] at ct
  have bound := outside_anchors h (r.second.flip.next h r.center.flip) u.edge
  omega

#print axioms Near.reverse
#print axioms Near.size
#print axioms Near.sub
#print axioms Near.leftover
#print axioms Near.in_left
#print axioms Near.cut
#print axioms Near.switch_bound

end Nano.Pivots
