module

public import PivotThreeAvoid
import all PivotThreeAvoid
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Image

namespace Nano.Pivots
open Finset

open Nano.R46 (freq)
variable {t : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D G H R U V W S : Finset α} {i j k x y z : α} {E : α → Finset α}

public theorem Fan.not_three (f : Fan t F A B E) (s : Start t F) (h : Geometry t F)
    (u : Bound t F) (lim : PairCap F (2*t-3)) (hx : x ∈ A \ B)
    (sz : (pins A B E x).card = 3) : False := by
  obtain ⟨G,ret⟩ := f.three_return h u lim sz hx
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (pins A B E x).card by omega)
  have xb := (mem_sdiff.mp hx).2
  obtain ⟨near,far,big,_⟩ := f.return_sizes h u sz xb hi (ret i hi)
  obtain ⟨R,hr,xr,sub,thin⟩ := avoid_return h x near far
  let Q := B ∩ G ∩ R
  let M := (B ∪ G) ∩ R
  let V := fun j => (E j ∩ R) ∩ (B ∪ G)
  have split : M.card + Q.card = (B ∩ R).card + (G ∩ R).card := by
    have eq := card_union_add_card_inter (B ∩ R) (G ∩ R)
    rw [←union_inter_distrib_right,show B ∩ R ∩ (G ∩ R) = B ∩ G ∩ R by
      ext z; simp only [mem_inter];tauto] at eq
    exact eq
  have gd := (ret i hi).edge
  have one : ∀ j ∈ pins A B E x, M.card ≤ (t+2) + (V j).card := by
    intro j hj
    have a := f.arm j (mem_filter.mp hj).1
    have g := ret j hj
    have q := (f.return_sizes h u sz xb hj g).2.2.2
    have e := s.four f.base.right gd a.edge hr (miss_return g xb sub)
    have cut := card_sdiff_add_card_inter (E j ∩ R) (B ∪ G)
    have b := s.low f.base.right a.edge
    have c := s.low gd a.edge
    have d := s.low a.edge hr
    change M.card ≤ (t+2) + ((E j ∩ R) ∩ (B ∪ G)).card
    change M.card + (B ∩ G ∩ R).card = _ at split
    omega
  have total : (pins A B E x).biUnion V ⊆ M \ Q := by
    intro z hz
    obtain ⟨j,hj,hz⟩ := mem_biUnion.mp hz
    obtain ⟨er,bg⟩ := mem_inter.mp hz
    obtain ⟨zj,zr⟩ := mem_inter.mp er
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨bg,zr⟩,?_⟩
    intro q
    exact disjoint_left.mp (miss_return (ret j hj) xb sub)
      (mem_inter.mpr ⟨(mem_inter.mp q).1,zj⟩) zr
  have inc : Q ⊆ M := fun _ hz =>
    mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp (mem_inter.mp hz).1).1,(mem_inter.mp hz).2⟩
  have budget := card_le_card total
  have parts : (↑(pins A B E x) : Set α).PairwiseDisjoint V :=
    f.return_parts h u xb far ret xr sub
  rw [card_biUnion parts,card_sdiff_of_subset inc] at budget
  have lower := sum_le_sum one
  rw [sum_const,sum_add_distrib,sum_const,sz,nsmul_eq_mul,nsmul_eq_mul] at lower
  have br := s.low f.base.right hr
  have gr := s.low gd hr
  have := card_le_card inc
  change Q.card + 3 ≤ t at thin
  omega

public theorem Fan.four_rows (f : Fan t F A B E) (s : Start t F)
    (crit : Critical t F) (ht : 5 ≤ t) (hx : x ∈ pool A B E) :
    4 ≤ freq (A ∩ B) E x := by
  have h := s.geometry crit
  have u : Bound t F := s.reduced crit (s.both_missing crit ht)
  have a := f.three_rows h u hx
  by_contra ng
  exact f.not_three s h u (s.limit_pairs crit ht) (pool_left A B E hx)
    (show freq (A ∩ B) E x = 3 by omega)

#print axioms Fan.not_three
#print axioms Fan.four_rows

end Nano.Pivots
