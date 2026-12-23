module

public import PivotCap
import all PivotCap
public import PivotProjection
import all PivotProjection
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

/-- If one arm sees two of the common points outside the two wings, there
can be at most t common points outside the wings. -/
public theorem off_budget (h : Geometry t F) (c : Center t F B C)
    (a : Arm F B C i A) (g : G ∈ F) (l : H ∈ F) (ne : G ≠ H)
    (off : 2 ≤ (((G ∩ H) \ region B C) ∩ A).card) :
    ((G ∩ H) \ region B C).card ≤ t := by
  let V := (G ∩ H) \ region B C
  obtain ⟨L,f,atA⟩ := h.fan_at c a
  have dup : Disjoint V (repeated B C L) := by
    exact disjoint_left.mpr fun _ xv xr => (mem_sdiff.mp xv).2 (repeated_inside B C L xr)
  have high := f.disjoint_budget h dup
  have part := card_sdiff_add_card_inter (G ∩ H) (region B C)
  change V.card + _ = _ at part
  have lo : ∀ j ∈ B ∩ C, V.card - t ≤ (V ∩ L j).card := by
    intro j hj
    have r := h.trace G g H l ne (L j) (f.arm j hj).edge
    have sub : G ∩ H ∩ L j ⊆ (V ∩ L j) ∪ (G ∩ H ∩ region B C) := by
      intro z hz
      by_cases inside : z ∈ region B C
      · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hz).1,inside⟩)
      exact mem_union_left _ (mem_inter.mpr
        ⟨mem_sdiff.mpr ⟨(mem_inter.mp hz).1,inside⟩,(mem_inter.mp hz).2⟩)
    have lim := (card_le_card sub).trans (card_union_le _ _)
    omega
  by_contra fail
  change ¬ V.card ≤ t at fail
  have total := (sum_le_sum lo).trans high
  rw [sum_const_nat (fun _ _ => rfl),c.card] at total
  have eq : V.card - t = 1 := by
    by_contra bad
    have u : 2 ≤ V.card-t := by omega
    have low := Nat.mul_le_mul_left t u
    rw [Nat.add_mul,one_mul] at total
    have := h.large
    omega
  have strong : (∑ _j ∈ B ∩ C, (V.card-t)) < ∑ j ∈ B ∩ C, (V ∩ L j).card := by
    apply sum_lt_sum lo
    exact ⟨i,a.point.1,by rw [atA,eq];exact off⟩
  rw [sum_const_nat (fun _ _ => rfl),c.card,eq,mul_one] at strong
  omega

public theorem hit_arm_at_t (h : Geometry t F) (c : Center t F B C)
    (a : Arm F B C i A) (g : G ∈ F) (eq : (G ∩ region B C).card = t) :
    Center t F G A := by
  obtain ⟨L,f,atA⟩ := h.fan_at c a
  have lo := f.hit_base h g
  have hi := card_le_card (inter_subset_inter (Subset.refl G) (repeated_inside B C L))
  obtain ⟨R,d,miss,_⟩ := f.transfer_host h g (by omega)
  obtain ⟨x,hx⟩ := card_eq_one.mp ((f.transferred h g d.right miss).2 i a.point.1)
  have q : Arm F G R x (L i) := ⟨(f.arm i a.point.1).edge,hx⟩
  rw [atA] at q
  exact q.next h d

public theorem min_on_pair (s : Start t F) (hc : C ∈ F) (hd : D ∈ F)
    (cap : (C ∩ D).card ≤ 2*t) (sub : J ⊆ C ∩ D)
    (size : (C ∩ D).card = t+J.card) :
    ∃ G, Center t F C G ∧ Center t F D G ∧ C ∩ D ∩ G = J := by
  obtain ⟨G,hg,miss⟩ := s.free ((C ∩ D) \ J) (by rw [card_sdiff_of_subset sub];omega)
  have bound := s.small_trace hc hd cap hg
  have eq : C ∩ D ∩ G = J := by
    apply eq_of_subset_of_card_le _ (by omega)
    intro x hx
    by_contra bad
    exact disjoint_left.mp miss (mem_sdiff.mpr ⟨(mem_inter.mp hx).1,bad⟩) (mem_inter.mp hx).2
  exact ⟨G,s.exact_center hc hd cap hg (by rw [eq,size]),
    s.exact_center hd hc (by rw [inter_comm];exact cap) hg (by rw [inter_comm D C,eq,size]),eq⟩

#print axioms off_budget
#print axioms hit_arm_at_t
#print axioms min_on_pair

end Nano.Pivots
