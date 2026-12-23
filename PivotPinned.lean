module

public import PivotMate
import all PivotMate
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

public structure DoubleNear {α : Type} [DecidableEq α] (t : ℕ) (F : Finset (Finset α))
    (A B C D U : Finset α) (i j q k : α) : Prop where
  left : Near t F A B C D i j
  right : Near t F A U C D q k
  one : i ≠ q
  two : j ≠ k

public structure Drop {α : Type} [DecidableEq α] (t : ℕ) (F : Finset (Finset α))
    (A C D G : Finset α) (z : α) : Prop where
  first : Center t F C G
  second : Center t F D G
  common : C ∩ D ∩ G = ((C ∩ D) \ A).erase z
  inside : z ∈ (C ∩ D) \ A

public theorem DoubleNear.reverse (r : DoubleNear t F A B C D U i j q k) :
    DoubleNear t F A B D C U j i k q :=
  ⟨r.left.reverse,r.right.reverse,r.two,r.one⟩

public theorem DoubleNear.exchange (r : DoubleNear t F A B C D U i j q k) :
    DoubleNear t F A U C D B q k i j :=
  ⟨r.right,r.left,r.one.symm,r.two.symm⟩

public theorem Drop.reverse (d : Drop t F A C D G z) : Drop t F A D C G z :=
  ⟨d.second,d.first,by rw [inter_comm D C];exact d.common,
    by rw [inter_comm D C];exact d.inside⟩

public theorem Drop.out (d : Drop t F A C D G z) : z ∉ G := by
  intro zg
  have zh : z ∈ C ∩ D ∩ G := mem_inter.mpr ⟨(mem_sdiff.mp d.inside).1,zg⟩
  rw [d.common] at zh
  exact (mem_erase.mp zh).1 rfl

public theorem Drop.sub (d : Drop t F A C D G z) : A ∩ C ∩ G ⊆ (A ∩ C) \ D := by
  intro x hx
  obtain ⟨hac,xg⟩ := mem_inter.mp hx
  refine mem_sdiff.mpr ⟨hac,?_⟩
  intro xd
  have xh : x ∈ C ∩ D ∩ G :=
    mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hac).2,xd⟩,xg⟩
  rw [d.common] at xh
  exact (mem_sdiff.mp (mem_erase.mp xh).2).2 (mem_inter.mp hac).1

public theorem Near.drop_at (r : Near t F A B C D i j) (s : Start t F)
    (hz : z ∈ (C ∩ D) \ A) : ∃ G, Drop t F A C D G z := by
  have size := r.size
  obtain ⟨G,c,d,eq⟩ := min_on_pair s r.first.edge r.second.edge (by omega)
    (Subset.trans (erase_subset z ((C ∩ D) \ A)) sdiff_subset)
    (by rw [card_erase_of_mem hz,r.large];omega)
  exact ⟨G,⟨c,d,eq,hz⟩⟩

public theorem Near.pin (r : Near t F A B C D i j) (s : Start t F) (h : Geometry t F)
    (d : Drop t F A C D G z) (u : Arm F A C x G) : i = x := by
  have hx : x ∈ A ∩ C ∩ G := by rw [u.cut];exact mem_singleton_self x
  by_contra ne
  obtain ⟨_,m,_⟩ := r.switched s h u (mem_sdiff.mp (d.sub hx)).2 ne
  exact d.out (m.sub h d.inside)

public theorem DoubleNear.full (r : DoubleNear t F A B C D U i j q k)
    (s : Start t F) (h : Geometry t F) (d : Drop t F A C D G z) :
    (A ∩ C) \ D ⊆ G := by
  have ac := r.left.first.next h r.left.center
  have low := h.trace A ac.left C ac.right (ac.ne h) G d.first.right
  rw [ac.card] at low
  have high : 2 ≤ (A ∩ C ∩ G).card := by
    by_contra ng
    obtain ⟨x,xe⟩ := card_eq_one.mp (show (A ∩ C ∩ G).card = 1 by omega)
    have arm : Arm F A C x G := ⟨d.first.right,xe⟩
    exact r.one ((r.left.pin s h d arm).trans (r.right.pin s h d arm).symm)
  have eq := eq_of_subset_of_card_le d.sub (by rw [r.left.leftover h];exact high)
  rw [← eq]
  exact inter_subset_right

#print axioms DoubleNear.reverse
#print axioms DoubleNear.exchange
#print axioms Drop.reverse
#print axioms Drop.out
#print axioms Drop.sub
#print axioms Near.drop_at
#print axioms Near.pin
#print axioms DoubleNear.full

end Nano.Pivots
