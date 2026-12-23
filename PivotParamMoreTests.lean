module

public import PivotParamPivotTests
import all PivotParamPivotTests
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Image

/-! Incidence and change of centre in explicit numerical form. -/
namespace Nano.Pivots
open Finset
variable {P : Spec} {ι : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {m n j k : ℕ} {w : List Ray} {y b labels : List ℕ}
    {L : List (Finset α)}
variable {a c d e g u : ViewP}
local infixl:72 " ⋈₄ " => ViewP.both

public def AllP (P : Spec) (ι : ℕ) (w : List Ray) (y : List ℕ) : List TestP → Prop
  | [] => True
  | q :: qs => q.Holds P ι w y ∧ AllP P ι w y qs

public def pairing (P : Spec) (a c d e : ViewP) : List TestP :=
  let v := d ⋈₄ e
  let z := v ⋈₄ (a ⋈₄ c)
  [⟨(P.t+2),[],0,[a ⋈₄ c]⟩,⟨0,[v,z,z],(P.t+1),[v ⋈₄ a,v ⋈₄ c]⟩]

public def fullGuard (P : Spec) (a c d e g : ViewP) : List TestP :=
  let v := d ⋈₄ e
  let z := v ⋈₄ (a ⋈₄ c)
  [⟨(P.t+2),[],0,[a ⋈₄ c]⟩,⟨0,[v,z,z],P.t,[v ⋈₄ a,v ⋈₄ c]⟩,⟨2,[],0,[a ⋈₄ c ⋈₄ g]⟩]

public def fullTests (P : Spec) (a c d e g : ViewP) : List TestP :=
  let v := d ⋈₄ e
  let t := v ⋈₄ g
  let z := v ⋈₄ (a ⋈₄ c)
  let r := t ⋈₄ (a ⋈₄ c)
  let m := [t ⋈₄ a,t ⋈₄ c,z,z]
  let n := [v ⋈₄ a,v ⋈₄ c,r,r]
  [⟨0,[d ⋈₄ g],(P.t+1),[]⟩, ⟨0,[e ⋈₄ g],(P.t+1),[]⟩,
   ⟨P.t,[t],0,[v]⟩,⟨0,[v],P.t,[t]⟩,⟨0,m,0,n⟩,⟨0,n,0,m⟩]

public def fifth (P : Spec) (a c d e g : ViewP) : List TestP :=
  let v := d ⋈₄ e
  let z := v ⋈₄ (a ⋈₄ c)
  let r := g ⋈₄ d
  let s := g ⋈₄ e
  let h := r ⋈₄ (a ⋈₄ c)
  let j := s ⋈₄ (a ⋈₄ c)
  [⟨(P.t+2),[],0,[a ⋈₄ c]⟩,⟨1,[z,z],0,[v ⋈₄ a,v ⋈₄ c]⟩,
   ⟨P.t,[h,h,j,j],0,[r ⋈₄ a,r ⋈₄ c,s ⋈₄ a,s ⋈₄ c]⟩]

public theorem five_upper (A B D G R : Finset α) :
    (D ∩ (region A B ∩ region R G)).card ≤
      (D ∩ R ∩ region A B).card + (D ∩ G ∩ region A B).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro z hz
  simp only [mem_inter,mem_union] at *
  have : z ∈ R ∨ z ∈ G :=
    (mem_union.mp hz.2.2).imp (fun a => (mem_sdiff.mp a).1) (fun a => (mem_sdiff.mp a).1)
  tauto

variable (p : RealP P ι F w labels y L R)
include p

public theorem RealP.pairing (ha : a.named labels=true) (hc : c.named labels=true)
    (hd : d.named labels=true) (he : e.named labels=true) (ne : d.apart P w e=true) :
    AnyP P ι w y (pairing P a c d e) := by
  unfold Nano.Pivots.pairing
  simp only [AnyP,TestP.Holds,Ray.val_add,Ray.val0,Ray.val1,Ray.val2,scores,or_false,p.t.measure p.h,ViewP.read_both p.t.sep,
    Nat.add_zero,Nat.zero_add]
  have ua := p.t.member _ ha
  have uc := p.t.member _ hc
  have ud := p.t.member _ hd
  have ue := p.t.member _ he
  have := p.h.low _ ua _ uc
  by_cases b : (a.read L R ∩ c.read L R).card=((P.t.val ι)+1)
  · have := (pairing_rule p.s p.out.critical p.h (show Center (P.t.val ι) F _ _ from ⟨ua,uc,b⟩) ud ue
      (p.t.distinct (P:=P) p.h hd he ne)).1
    have := card_region (a.read L R) (c.read L R) (d.read L R ∩ e.read L R)
    exact Or.inr (by omega)
  exact Or.inl (by omega)

public theorem RealP.full (ha : a.named labels=true) (hc : c.named labels=true)
    (hd : d.named labels=true) (he : e.named labels=true) (hg : g.named labels=true)
    (ne : d.apart P w e=true) :
    AnyP P ι w y (fullGuard P a c d e g) ∨ AllP P ι w y (fullTests P a c d e g) := by
  apply or_iff_not_imp_left.mpr
  intro bad
  unfold fullGuard at bad
  simp only [AnyP,TestP.Holds,Ray.val_add,Ray.val0,Ray.val2,scores,or_false,p.t.measure p.h,ViewP.read_both p.t.sep,
    Nat.add_zero,Nat.zero_add] at bad
  have ua := p.t.member _ ha
  have uc := p.t.member _ hc
  have ud := p.t.member _ hd
  have ue := p.t.member _ he
  have ug := p.t.member _ hg
  have := p.h.low _ ua _ uc
  have := p.s.triple ua uc ug
  have b : Center (P.t.val ι) F (a.read L R) (c.read L R) := ⟨ua,uc,by omega⟩
  obtain ⟨i,hi⟩ := card_eq_one.mp
    (show (a.read L R ∩ c.read L R ∩ g.read L R).card=1 by omega)
  obtain ⟨cap,exact'⟩ := pairing_rule p.s p.out.critical p.h b ud ue (p.t.distinct (P:=P) p.h hd he ne)
  have := card_region (a.read L R) (c.read L R) (d.read L R ∩ e.read L R)
  obtain ⟨x₁,x₂,x₃,x₄⟩ := exact' (by omega) (show Arm F _ _ i _ from ⟨ug,hi⟩)
  have := p.h.low _ ud _ ue
  have := card_region (a.read L R) (c.read L R) (d.read L R ∩ e.read L R ∩ g.read L R)
  unfold fullTests
  simp only [AllP,TestP.Holds,Ray.val_add,Ray.val0,Ray.val1,scores,and_true,p.t.measure p.h,ViewP.read_both p.t.sep,
    Nat.add_zero,Nat.zero_add]
  exact ⟨x₁.le,x₂.le,by omega,by omega,by omega,by omega⟩

public theorem RealP.fifth (ha : a.named labels=true) (hc : c.named labels=true)
    (hd : d.named labels=true) (he : e.named labels=true) (hg : g.named labels=true) :
    AnyP P ι w y (fifth P a c d e g) := by
  unfold Nano.Pivots.fifth
  simp only [AnyP,TestP.Holds,Ray.val_add,Ray.val0,Ray.val1,Ray.val2,scores,or_false,p.t.measure p.h,ViewP.read_both p.t.sep,
    Nat.add_zero,Nat.zero_add]
  have ua := p.t.member _ ha
  have uc := p.t.member _ hc
  have := p.h.low _ ua _ uc
  have := card_region (a.read L R) (c.read L R) (d.read L R ∩ e.read L R)
  by_contra x
  have b : Center (P.t.val ι) F (a.read L R) (c.read L R) := ⟨ua,uc,by omega⟩
  have := five_rule p.h b (p.t.member _ hd) (p.t.member _ he) (p.t.member _ hg) (by omega)
  have := five_upper (a.read L R) (c.read L R) (g.read L R) (e.read L R) (d.read L R)
  have := card_region (a.read L R) (c.read L R) (g.read L R ∩ d.read L R)
  have := card_region (a.read L R) (c.read L R) (g.read L R ∩ e.read L R)
  omega

#print axioms five_upper
#print axioms RealP.pairing
#print axioms RealP.full
#print axioms RealP.fifth

end Nano.Pivots
