module

public import PivotParamTests
import all PivotParamTests
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Image

/-! Guarded projection tests on two distinct pivots. -/
namespace Nano.Pivots
open Finset
variable {P : Spec} {ι : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {m n j k : ℕ} {w : List Ray} {y b labels : List ℕ}
    {L : List (Finset α)}
variable {a c d e g u : ViewP}
local infixl:72 " ⋈₄ " => ViewP.both

public theorem any_append (l r : List TestP) :
    AnyP P ι w y (l ++ r) ↔ AnyP P ι w y l ∨ AnyP P ι w y r := by
  induction l with
  | nil => simp [AnyP]
  | cons a t ih => simp only [List.cons_append,AnyP,ih,or_assoc]

public def twoGuard (P : Spec) (a c d e : ViewP) : List TestP :=
  [⟨(P.t+2),[],0,[a ⋈₄ c]⟩, ⟨2,[],0,[a ⋈₄ c ⋈₄ d]⟩,
   ⟨2,[],0,[a ⋈₄ c ⋈₄ e]⟩, ⟨1,[],0,[a ⋈₄ c ⋈₄ (d ⋈₄ e)]⟩]

public def excessGuard (P : Spec) (a c g : ViewP) : TestP :=
  ⟨(P.t+1),[g ⋈₄ (a ⋈₄ c),g ⋈₄ (a ⋈₄ c)],0,[g ⋈₄ a,g ⋈₄ c]⟩

public def balanceLeft (v z : ViewP) : TestP := ⟨0,[v,v],1,[z]⟩
public def balanceRight (v z : ViewP) : TestP := ⟨0,[z],1,[v,v]⟩
public def skipValue (k : Ray) (z : ViewP) : List TestP :=
  [⟨k+1,[],0,[z]⟩,⟨1,[z],k,[]⟩]

public def Balances (P : Spec) (ι : ℕ) (w : List Ray) (y : List ℕ) (v z : ViewP) : Prop :=
  (balanceLeft v z).Holds P ι w y ∧ (balanceRight v z).Holds P ι w y ∧
  ∀ k ∈ P.skip, AnyP P ι w y (skipValue k z)

public theorem Project.balanced {v z : ViewP} {q : ℕ}
    (pr : Project (P.t.val ι) F (v.count (P.t.val ι) (values ι w) y) q) (size : v.count (P.t.val ι) (values ι w) y + q = z.count (P.t.val ι) (values ι w) y)
    (out : P.Valid ι F) : Balances P ι w y v z := by
  obtain ⟨_,_,_,_,x,y',seen⟩ := pr
  simp only [Balances,balanceLeft,balanceRight,TestP.Holds,Ray.val_add,Ray.val0,Ray.val1,scores,skipValue,AnyP,
    or_false,Nat.zero_add,Nat.add_zero]
  refine ⟨by omega,by omega,?_⟩
  intro k hk
  have ne : v.count (P.t.val ι) (values ι w) y + q ≠ k.val ι := fun he => out.absent k hk (he ▸ seen)
  omega

variable (p : RealP P ι F w labels y L R)
include p

public theorem RealP.extract (ha : a.named labels=true) (hc : c.named labels=true)
    (hd : d.named labels=true) (he : e.named labels=true)
    (guard : ¬ AnyP P ι w y (twoGuard P a c d e)) :
    Center (P.t.val ι) F (a.read L R) (c.read L R) ∧
    ∃ i j, Arm F (a.read L R) (c.read L R) i (d.read L R) ∧
      Arm F (a.read L R) (c.read L R) j (e.read L R) ∧ i ≠ j := by
  unfold twoGuard at guard
  simp only [AnyP,TestP.Holds,Ray.val_add,Ray.val0,Ray.val1,Ray.val2,scores,or_false,p.t.measure p.h,ViewP.read_both p.t.sep,
    Nat.add_zero,Nat.zero_add] at guard
  have ua := p.t.member _ ha
  have uc := p.t.member _ hc
  have ud := p.t.member _ hd
  have ue := p.t.member _ he
  have := p.h.low _ ua _ uc
  have := p.s.triple ua uc ud
  have := p.s.triple ua uc ue
  have bad : (a.read L R ∩ c.read L R ∩ (d.read L R ∩ e.read L R)).card=0 := by omega
  obtain ⟨i,hi⟩ := card_eq_one.mp
    (show (a.read L R ∩ c.read L R ∩ d.read L R).card=1 by omega)
  obtain ⟨j,hj⟩ := card_eq_one.mp
    (show (a.read L R ∩ c.read L R ∩ e.read L R).card=1 by omega)
  refine ⟨⟨ua,uc,by omega⟩,i,j,⟨ud,hi⟩,⟨ue,hj⟩,?_⟩
  rintro rfl
  rw [← inter_assoc,hi] at bad
  have ze := mem_inter.mp (show i ∈ a.read L R ∩ c.read L R ∩ e.read L R by simp [hj])
  rw [singleton_inter_of_mem ze.2,card_singleton] at bad
  contradiction

public theorem RealP.fixed (ha : a.named labels=true) (hc : c.named labels=true)
    (hd : d.named labels=true) (he : e.named labels=true) :
    AnyP P ι w y (twoGuard P a c d e) ∨
      Balances P ι w y (a ⋈₄ (d ⋈₄ e)) (d ⋈₄ e) ∧
      (TestP.mk 0 [a ⋈₄ (d ⋈₄ e),c ⋈₄ (d ⋈₄ e)] 0 [d ⋈₄ e]).Holds P ι w y ∧
      (TestP.mk 0 [d ⋈₄ e] 0 [a ⋈₄ (d ⋈₄ e),c ⋈₄ (d ⋈₄ e)]).Holds P ι w y := by
  apply or_iff_not_imp_left.mpr
  intro z
  obtain ⟨b,i,j,x,y',ne⟩ := p.extract ha hc hd he z
  obtain ⟨sz,pr⟩ := project_rule p.s p.out.critical p.h b x y' ne
  refine ⟨Project.balanced (q:=(c.read L R ∩ (d.read L R ∩ e.read L R)).card)
    ?_ ?_ p.out,?_⟩
  · simpa only [p.t.measure p.h,ViewP.read_both p.t.sep] using pr
  · simpa only [p.t.measure p.h,ViewP.read_both p.t.sep] using sz
  simp only [TestP.Holds,Ray.val0,scores,p.t.measure p.h,ViewP.read_both p.t.sep,
    Nat.add_zero,Nat.zero_add]
  exact ⟨sz.le,sz.ge⟩

public theorem RealP.valley
    (hg : g.named labels=true) (b : Center (P.t.val ι) F (a.read L R) (c.read L R))
    (guard : ¬ (excessGuard P a c g).Holds P ι w y) :
    (g.read L R ∩ region (a.read L R) (c.read L R)).card=(P.t.val ι) := by
  have t := card_region (a.read L R) (c.read L R) (g.read L R)
  have := outside_anchors p.h b (p.t.member _ hg)
  unfold excessGuard at guard
  simp only [TestP.Holds,Ray.val_add,Ray.val0,Ray.val1,scores,p.t.measure p.h,ViewP.read_both p.t.sep,
    Nat.add_zero,Nat.zero_add] at guard
  omega

public def transferOne (P : Spec) (a c d g : ViewP) : List TestP :=
  [⟨(P.t+2),[],0,[a ⋈₄ c]⟩,⟨2,[],0,[a ⋈₄ c ⋈₄ d]⟩,
   excessGuard P a c g,⟨0,[g ⋈₄ d],(P.t+1),[]⟩]

public theorem RealP.single (ha : a.named labels=true) (hc : c.named labels=true)
    (hd : d.named labels=true) (hg : g.named labels=true) :
    AnyP P ι w y (transferOne P a c d g) := by
  have ua := p.t.member _ ha
  have uc := p.t.member _ hc
  have ud := p.t.member _ hd
  have ug := p.t.member _ hg
  have := p.h.low _ ua _ uc
  have := p.s.triple ua uc ud
  by_contra ng
  unfold transferOne at ng
  have bad : ¬ (excessGuard P a c g).Holds P ι w y := fun ok => ng (Or.inr (Or.inr (Or.inl ok)))
  simp only [AnyP,TestP.Holds,Ray.val_add,Ray.val0,Ray.val1,Ray.val2,scores,or_false,p.t.measure p.h,ViewP.read_both p.t.sep,
    Nat.add_zero,Nat.zero_add] at ng
  have b : Center (P.t.val ι) F (a.read L R) (c.read L R) := ⟨ua,uc,by omega⟩
  obtain ⟨i,hi⟩ := card_eq_one.mp
    (show (a.read L R ∩ c.read L R ∩ d.read L R).card=1 by omega)
  have := moved_one p.h b ug (p.valley hg b bad) (show Arm F _ _ i _ from ⟨ud,hi⟩)
  omega

public theorem RealP.transfer (ha : a.named labels=true) (hc : c.named labels=true)
    (hd : d.named labels=true) (he : e.named labels=true) (hg : g.named labels=true) :
    AnyP P ι w y (twoGuard P a c d e) ∨ (excessGuard P a c g).Holds P ι w y ∨
      Balances P ι w y (g ⋈₄ (d ⋈₄ e)) (d ⋈₄ e) := by
  apply or_iff_not_imp_left.mpr
  intro z
  apply or_iff_not_imp_left.mpr
  intro zz
  obtain ⟨b,i,j,x,y',ne⟩ := p.extract ha hc hd he z
  have pr := moved_two p.s p.out.critical p.h b (p.t.member _ hg) (p.valley hg b zz) x y' ne
  refine Project.balanced (q:=(d.read L R ∩ e.read L R).card -
    (g.read L R ∩ (d.read L R ∩ e.read L R)).card) ?_ ?_ p.out
  · simpa only [p.t.measure p.h,ViewP.read_both p.t.sep] using pr
  simp only [p.t.measure p.h,ViewP.read_both p.t.sep]
  exact Nat.add_sub_of_le (card_le_card inter_subset_right)

#print axioms any_append
#print axioms Project.balanced
#print axioms RealP.extract
#print axioms RealP.fixed
#print axioms RealP.valley
#print axioms RealP.single
#print axioms RealP.transfer

end Nano.Pivots
