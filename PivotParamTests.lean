module

public import PivotParamView
import all PivotParamView
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Image

/-! Intersection inequalities as explicit disjunctions of two sums. -/
namespace Nano.Pivots
open Finset
variable {P : Spec} {ι : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {m n j k : ℕ} {w : List Ray} {y b labels : List ℕ}
    {L : List (Finset α)}
variable {a c d e g u : ViewP}
local infixl:72 " ⋈₄ " => ViewP.both

public structure TestP where
  left : Ray
  sub : List ViewP
  right : Ray
  add : List ViewP

public def scores (P : Spec) (ι : ℕ) (w : List Ray) (y : List ℕ) : List ViewP → ℕ
  | [] => 0
  | q :: qs => q.count (P.t.val ι) (values ι w) y + scores P ι w y qs

public def TestP.Holds (P : Spec) (ι : ℕ) (w : List Ray) (y : List ℕ) (p : TestP) : Prop :=
  p.left.val ι + scores P ι w y p.sub ≤ p.right.val ι + scores P ι w y p.add

public def AnyP (P : Spec) (ι : ℕ) (w : List Ray) (y : List ℕ) : List TestP → Prop
  | [] => False
  | q :: qs => q.Holds P ι w y ∨ AnyP P ι w y qs

/-- All information needed to justify a list of numerical tests. -/
public structure RealP {α : Type} [DecidableEq α] (P : Spec) (ι : ℕ) (F : Finset (Finset α))
    (w : List Ray) (labels y : List ℕ) (L : List (Finset α)) (R : Finset α) : Prop where
  t : ExtensionP F (values ι w) labels y L R
  h : Geometry (P.t.val ι) F
  s : Start (P.t.val ι) F
  out : P.Valid ι F

public def lowerPair (P : Spec) (a : ViewP) : List TestP := [⟨(P.t+1),[],0,[a ⋈₄ .latest]⟩]
public def upperPair (P : Spec) (a : ViewP) : List TestP := [⟨0,[a ⋈₄ .latest],P.cap,[]⟩]

public def oneTriple (a c d : ViewP) : List TestP :=
  [⟨1,[],0,[a ⋈₄ c ⋈₄ d]⟩]

public def lowTriple (P : Spec) (a c d : ViewP) : List TestP :=
  [⟨(P.t+2),[],0,[a ⋈₄ c]⟩, ⟨P.t,[a ⋈₄ c ⋈₄ d,a ⋈₄ c ⋈₄ d],0,[a ⋈₄ d,c ⋈₄ d]⟩]

public def highTriple (P : Spec) (a c d : ViewP) : List TestP :=
  [⟨(P.t+1),[],0,[a ⋈₄ c ⋈₄ d]⟩, ⟨0,[a ⋈₄ d,c ⋈₄ d],(P.t.times 2+1),[a ⋈₄ c ⋈₄ d]⟩]

public def fourScan (P : Spec) (a c d e : ViewP) : List TestP :=
  [⟨1,[],0,[a ⋈₄ c ⋈₄ d ⋈₄ e]⟩,
   ⟨0,[a ⋈₄ c,a ⋈₄ d,c ⋈₄ d,a ⋈₄ e,c ⋈₄ e,d ⋈₄ e],
    (P.t.times 5+3),[a ⋈₄ c ⋈₄ d,a ⋈₄ c ⋈₄ e,a ⋈₄ d ⋈₄ e,c ⋈₄ d ⋈₄ e]⟩]
variable (p : RealP P ι F w labels y L R)
include p

public theorem RealP.pair (ha : a.named labels=true) (ne : a.apart P w .latest=true) :
    AnyP P ι w y (lowerPair P a) ∧ AnyP P ι w y (upperPair P a) := by
  unfold lowerPair upperPair
  simp only [AnyP,TestP.Holds,Ray.val_add,Ray.val0,Ray.val1,scores,or_false,p.t.measure p.h,ViewP.read_both p.t.sep,
    Nat.add_zero,Nat.zero_add]
  exact ⟨p.h.low _ (p.t.member _ ha) R p.t.fresh,
         p.out.limit (p.t.member _ ha) p.t.fresh (p.t.distinct (P:=P) p.h ha rfl ne)⟩

public theorem RealP.triangles (ha : a.named labels=true) (hc : c.named labels=true)
    (hd : d.named labels=true) :
    AnyP P ι w y (oneTriple a c d) ∧ AnyP P ι w y (lowTriple P a c d) ∧ AnyP P ι w y (highTriple P a c d) := by
  unfold oneTriple lowTriple highTriple
  simp only [AnyP,TestP.Holds,Ray.val_add,Ray.val0,Ray.val1,Ray.val2,Ray.val_times,scores,or_false,p.t.measure p.h,ViewP.read_both p.t.sep,
    Nat.add_zero,Nat.zero_add]
  have ua := p.t.member _ ha
  have uc := p.t.member _ hc
  have ud := p.t.member _ hd
  refine ⟨p.s.triple ua uc ud,?_,?_⟩
  · by_cases q : (a.read L R ∩ c.read L R).card=((P.t.val ι)+1)
    · have h := outside_size p.h (show Center (P.t.val ι) F _ _ from ⟨ua,uc,q⟩) ud
      exact Or.inr (by omega)
    have := p.h.low _ ua _ uc
    exact Or.inl (by omega)
  rcases le_or_gt ((P.t.val ι)+1) (a.read L R ∩ c.read L R ∩ d.read L R).card with v|v
  · exact Or.inl v
  exact Or.inr (p.s.triangle ua uc ud (by omega))

public theorem RealP.quartet (ha : a.named labels=true) (hc : c.named labels=true)
    (hd : d.named labels=true) (he : e.named labels=true) :
    AnyP P ι w y (fourScan P a c d e) := by
  unfold fourScan
  simp only [AnyP,TestP.Holds,Ray.val_add,Ray.val0,Ray.val1,Ray.val3,Ray.val_times,scores,or_false,p.t.measure p.h,ViewP.read_both p.t.sep,
    Nat.add_zero,Nat.zero_add]
  by_cases q : (a.read L R ∩ c.read L R ∩ d.read L R ∩ e.read L R).card=0
  · have := empty_quartet p.s (p.t.member _ ha) (p.t.member _ hc)
      (p.t.member _ hd) (p.t.member _ he) q
    exact Or.inr (by omega)
  exact Or.inl (by omega)

#print axioms RealP.pair
#print axioms RealP.triangles
#print axioms RealP.quartet

end Nano.Pivots
