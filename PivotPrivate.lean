module

public import PivotExtreme
import all PivotExtreme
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

public theorem private_point (s : Start t F) (h : Geometry t F) (w : SmallOrMax t F)
    (c : Center t F A B) (a : Arm F A B i C) (b : Arm F A B j D) (ne : i ≠ j)
    (size : (C ∩ D).card = 2*t) (f : Fan t F B C E) (atA : E i = A)
    (zc : z ∈ C) (za : z ∉ A) (zb : z ∉ B) (zd : z ∉ D) :
    z ∉ repeated B C E := by
  intro hit
  obtain ⟨p,hp,q,hq,pq,zz⟩ := (f.repeat_iff h).mp hit
  obtain ⟨zp,zq⟩ := mem_inter.mp zz
  have ip : i ≠ p := by
    intro eq
    subst p
    rw [atA] at zp
    exact za zp
  have iq : i ≠ q := by
    intro eq
    subst q
    rw [atA] at zq
    exact za zq
  have ap := max_transfer s h w c a b ne size (f.arm p hp) ip zc za zb zd zp
  have aq := max_transfer s h w c a b ne size (f.arm q hq) iq zc za zb zd zq
  rcases mem_union.mp (h.split (b.flip.next h c.flip) ap aq pq zz) with hb|hd
  · exact zb (mem_sdiff.mp hb).1
  exact zd (mem_sdiff.mp hd).1

public theorem max_step (s : Start t F) (h : Geometry t F) (w : SmallOrMax t F)
    (c : Center t F A B) (a : Arm F A B i C) (b : Arm F A B j D) (ne : i ≠ j)
    (size : (C ∩ D).card = 2*t) (g : Arm F A C q G) (diff : i ≠ q) :
    (B ∩ G).card = 2*t := by
  have ac := a.next h c
  have bc := a.flip.next h c.flip
  have back := a.swap c
  rcases w ac back g diff with small|large
  · have count := half_bound h ac.flip back.flip g.flip
    have sub : C ∩ D ∩ G ⊆ A ∩ C ∩ G ∪ C ∩ (B ∩ G) := by
      intro x hx
      obtain ⟨cd,xg⟩ := mem_inter.mp hx
      have xc := (mem_inter.mp cd).1
      rcases mem_union.mp (h.split c a b ne cd) with xa|xb
      · exact mem_union_left _ (mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_sdiff.mp xa).1,xc⟩,xg⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨xc,mem_inter.mpr ⟨(mem_sdiff.mp xb).1,xg⟩⟩)
    have m := (card_le_card sub).trans (card_union_le _ _)
    rw [g.cut,card_singleton] at m
    have lo := s.small_trace a.edge b.edge size.le g.edge
    have inside : (C ∩ D ∩ G).card = t := by omega
    have short : (G ∩ region B C).card ≤ t := by
      have q' := card_region B C G
      rw [inter_comm G (B ∩ C), inter_comm B C, inter_assoc, inter_comm G B,
        inter_comm G C,h.tight ac.flip g.flip] at q'
      omega
    obtain ⟨E,f,atA⟩ := h.fan_at bc (a.flip.swap c.flip)
    have eq : G ∩ repeated B C E = G ∩ region B C :=
      eq_of_subset_of_card_le (inter_subset_inter (fun _ x => x) (repeated_inside B C E))
        (short.trans (f.hit_base h g.edge))
    obtain ⟨z,hz,miss⟩ := exists_mem_notMem_of_card_lt_card
      (show (C ∩ D ∩ G).card < (C ∩ G).card by rw [inside,h.tight ac.flip g.flip];omega)
    obtain ⟨zc,zg⟩ := mem_inter.mp hz
    have zd : z ∉ D := fun d => miss (mem_inter.mpr ⟨mem_inter.mpr ⟨zc,d⟩,zg⟩)
    have za : z ∉ A := by
      intro xa
      have inAC := mem_inter.mpr ⟨xa,zc⟩
      have zb : z ∉ B := fun zB => diff ((back.unique inAC zB).symm.trans (g.unique inAC zg))
      exact zd (max_side h c.flip a.flip b.flip ne size (mem_sdiff.mpr ⟨inAC,zb⟩))
    have zb : z ∉ B := fun zB => zd (max_side h c a b ne size
      (mem_sdiff.mpr ⟨mem_inter.mpr ⟨zB,zc⟩,za⟩))
    have hz' : z ∈ G ∩ repeated B C E := by
      rw [eq]
      exact mem_inter.mpr ⟨zg,mem_union_right _ (mem_sdiff.mpr ⟨zc,zb⟩)⟩
    exact (private_point s h w c a b ne size f atA zc za zb zd (mem_inter.mp hz').2).elim
  exact large

#print axioms private_point
#print axioms max_step

end Nano.Pivots
