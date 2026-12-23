module

public import PivotAnchor
import all PivotAnchor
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

public theorem DoubleNear.rest_size (r : DoubleNear t F A B C D U i j q k)
    (g : Drop t F A C D G z) (l : Drop t F A C D H x) (zx : z ≠ x) :
    (((C ∩ D) \ A) ∩ (G ∩ H)).card + 2 = t := by
  have eq : ((C ∩ D) \ A) ∩ (G ∩ H) = (((C ∩ D) \ A).erase z).erase x := by
    ext y
    constructor
    · intro hy
      obtain ⟨yr,ygh⟩ := mem_inter.mp hy
      obtain ⟨yg,yh⟩ := mem_inter.mp ygh
      exact mem_erase.mpr ⟨fun e => l.out (e ▸ yh),
        mem_erase.mpr ⟨fun e => g.out (e ▸ yg),yr⟩⟩
    intro hy
    obtain ⟨yx,yz⟩ := mem_erase.mp hy
    have yr := (mem_erase.mp yz).2
    have yx' : y ∈ ((C ∩ D) \ A).erase x := mem_erase.mpr ⟨yx,yr⟩
    rw [← g.common] at yz
    rw [← l.common] at yx'
    exact mem_inter.mpr ⟨yr,mem_inter.mpr ⟨(mem_inter.mp yz).2,(mem_inter.mp yx').2⟩⟩
  rw [eq,card_erase_of_mem (mem_erase.mpr ⟨zx.symm,l.inside⟩),
    card_erase_of_mem g.inside,r.left.large]
  have lt := card_pos.mpr (show (((C ∩ D) \ A).erase z).Nonempty from
    ⟨x,mem_erase.mpr ⟨zx.symm,l.inside⟩⟩)
  rw [card_erase_of_mem g.inside,r.left.large] at lt
  omega

public theorem DoubleNear.saturated (r : DoubleNear t F A B C D U i j q k)
    (s : Start t F) (h : Geometry t F) (g : Drop t F A C D G z)
    (l : Drop t F A C D H x) (zx : z ≠ x) :
    (G ∩ H) \ region B C ⊆ A ∪ ((C ∩ D) \ A) := by
  have ng : G ≠ H := by
    intro eq
    have zh : z ∈ C ∩ D ∩ H := by rw [l.common]; exact mem_erase.mpr ⟨zx,g.inside⟩
    exact g.out (eq.symm ▸ (mem_inter.mp zh).2)
  have ig := r.full s h g r.left.in_left
  have ih := r.full s h l r.left.in_left
  have kg := r.reverse.full s h g.reverse r.right.reverse.in_left
  have kh := r.reverse.full s h l.reverse r.right.reverse.in_left
  obtain ⟨ia,ib⟩ := mem_inter.mp r.left.first.point.1
  have ic := r.left.first.point.2
  have ka := (mem_inter.mp r.right.second.point.1).1
  have kb := r.reverse.other_out
  have kc := (mem_sdiff.mp r.right.reverse.in_left).2
  have ik : i ≠ k := fun eq => kb (eq ▸ ib)
  let V := (G ∩ H) \ region B C
  have vi : i ∈ V := by
    simp only [V,region,mem_inter,mem_union,mem_sdiff];tauto
  have vk : k ∈ V := by
    simp only [V,region,mem_inter,mem_union,mem_sdiff];tauto
  have limit : V.card ≤ t := by
    apply off_budget h (r.left.first.flip.next h r.left.center.flip)
      (r.left.first.flip.swap r.left.center.flip) g.first.right l.first.right ng
    exact one_lt_card.mpr ⟨i,mem_inter.mpr ⟨vi,ia⟩,k,mem_inter.mpr ⟨vk,ka⟩,ik⟩
  let W := ((C ∩ D) \ A) ∩ (G ∩ H)
  have inc : W ⊆ V := by
    intro y hy
    obtain ⟨yr,ygh⟩ := mem_inter.mp hy
    have yb := r.left.sub h yr
    have yc := (mem_inter.mp (mem_sdiff.mp yr).1).1
    refine mem_sdiff.mpr ⟨ygh,?_⟩
    simp only [region,mem_union,mem_sdiff];tauto
  have out : ∀ a ∈ W, a ∉ A := fun _ ya => (mem_sdiff.mp (mem_inter.mp ya).1).2
  have rest : W.card + 2 = t := r.rest_size g l zx
  have eq : insert i (insert k W) = V := by
    apply eq_of_subset_of_card_le (insert_subset vi (insert_subset vk inc))
    rw [card_insert_of_notMem (show i ∉ insert k W by
      exact fun he => (out i ((mem_insert.mp he).resolve_left ik)) ia),
      card_insert_of_notMem (show k ∉ W from fun he => out k he ka)]
    omega
  change V ⊆ _
  rw [← eq]
  exact insert_subset (mem_union_left _ ia) (insert_subset (mem_union_left _ ka)
    (Subset.trans inter_subset_left subset_union_right))

#print axioms DoubleNear.rest_size
#print axioms DoubleNear.saturated

end Nano.Pivots
