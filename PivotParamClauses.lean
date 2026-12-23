module

public import PivotParamMoreTests
import all PivotParamMoreTests
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Image

/-! A finite vocabulary of permitted disjunctions and its soundness. -/
namespace Nano.Pivots
open Finset
variable {P : Spec} {ι : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {m n j k : ℕ} {w : List Ray} {y b labels : List ℕ}
    {L : List (Finset α)}
variable {a c d e g u : ViewP}
local infixl:72 " ⋈₄ " => ViewP.both

public inductive AimP where
  | low
  | high
  | excludeSize (k : Ray)

public def AimP.ready (ban : List Ray) : AimP → Bool
  | .excludeSize k => ban.contains k
  | _ => true

public def AimP.ask (v z : ViewP) : AimP → List TestP
  | .low => [balanceLeft v z]
  | .high => [balanceRight v z]
  | .excludeSize k => skipValue k z

public theorem Balances.pick (bc : Balances P ι w y a c) (u : AimP) (ok : u.ready P.skip=true) :
    AnyP P ι w y (u.ask a c) := by
  cases u with
  | low => exact Or.inl bc.1
  | high => exact Or.inl bc.2.1
  | excludeSize k => exact bc.2.2 k (by simpa [AimP.ready] using ok)

public def takeOne : List TestP → ℕ → List TestP
  | [], _ => []
  | a::_, 0 => [a]
  | _::s, n+1 => takeOne s n

public theorem AllP.pick {l : List TestP} (bs : AllP P ι w y l) (i : ℕ) (h : i < l.length) :
    AnyP P ι w y (takeOne l i) := by
  induction l generalizing i with
  | nil => simp at h
  | cons a t ih =>
    cases i with
    | zero => exact Or.inl bs.1
    | succ k => exact ih bs.2 k (by simpa using h)

public inductive ProbeP where
  | lb (a : ViewP)
  | ub (a : ViewP)
  | three (a c d : ViewP)
  | triangle (a c d : ViewP)
  | outside (a c d : ViewP)
  | four (a c d e : ViewP)
  | one (a c d g : ViewP)
  | fixed (a c d e : ViewP) (v : AimP)
  | sumUpper (a c d e : ViewP)
  | sumLower (a c d e : ViewP)
  | transfer (a c d e g : ViewP) (v : AimP)
  | incidence (a c d e : ViewP)
  | incidenceEq (a c d e g : ViewP) (i : ℕ)
  | fifth (a c d e g : ViewP)

public def ProbeP.ready (P : Spec) (w : List Ray) (labels : List ℕ) : ProbeP → Bool
  | .lb a | .ub a => a.named labels && a.apart P w .latest
  | .three a c d | .triangle a c d | .outside a c d =>
      a.named labels && c.named labels && d.named labels
  | .four a c d e | .sumUpper a c d e | .sumLower a c d e | .one a c d e =>
      a.named labels && c.named labels && d.named labels && e.named labels
  | .fixed a c d e v =>
      a.named labels && c.named labels && d.named labels && e.named labels && v.ready P.skip
  | .transfer a c d e g v =>
      a.named labels && c.named labels && d.named labels && e.named labels && g.named labels &&
      v.ready P.skip
  | .incidence a c d e =>
      a.named labels && c.named labels && d.named labels && e.named labels && d.apart P w e
  | .incidenceEq a c d e g i =>
      a.named labels && c.named labels && d.named labels && e.named labels && g.named labels &&
      d.apart P w e && decide (i < 6)
  | .fifth a c d e g =>
      a.named labels && c.named labels && d.named labels && e.named labels && g.named labels

public def ProbeP.clause (P : Spec) : ProbeP → List TestP
  | .lb a => lowerPair P a
  | .ub a => upperPair P a
  | .three a c d => oneTriple a c d
  | .triangle a c d => highTriple P a c d
  | .outside a c d => lowTriple P a c d
  | .four a c d e => fourScan P a c d e
  | .one a c d g => transferOne P a c d g
  | .fixed a c d e v => twoGuard P a c d e ++ v.ask (a ⋈₄ (d ⋈₄ e)) (d ⋈₄ e)
  | .sumUpper a c d e =>
      twoGuard P a c d e ++ [⟨0,[a ⋈₄ (d ⋈₄ e),c ⋈₄ (d ⋈₄ e)],0,[d ⋈₄ e]⟩]
  | .sumLower a c d e =>
      twoGuard P a c d e ++ [⟨0,[d ⋈₄ e],0,[a ⋈₄ (d ⋈₄ e),c ⋈₄ (d ⋈₄ e)]⟩]
  | .transfer a c d e g v =>
      twoGuard P a c d e ++ (excessGuard P a c g :: v.ask (g ⋈₄ (d ⋈₄ e)) (d ⋈₄ e))
  | .incidence a c d e => pairing P a c d e
  | .incidenceEq a c d e g i => fullGuard P a c d e g ++ takeOne (fullTests P a c d e g) i
  | .fifth a c d e g => Nano.Pivots.fifth P a c d e g

public theorem RealP.probe (p : RealP P ι F w labels y L R) (q : ProbeP)
    (ok : q.ready P w labels=true) : AnyP P ι w y (q.clause P) := by
  cases q <;> simp only [ProbeP.ready,Bool.and_eq_true,decide_eq_true_eq] at ok <;>
    simp only [ProbeP.clause]
  · exact (p.pair ok.1 ok.2).1
  · exact (p.pair ok.1 ok.2).2
  · exact (p.triangles ok.1.1 ok.1.2 ok.2).1
  · exact (p.triangles ok.1.1 ok.1.2 ok.2).2.2
  · exact (p.triangles ok.1.1 ok.1.2 ok.2).2.1
  · exact p.quartet ok.1.1.1 ok.1.1.2 ok.1.2 ok.2
  · exact p.single ok.1.1.1 ok.1.1.2 ok.1.2 ok.2
  · rw [any_append]
    obtain ⟨⟨⟨⟨x₁,x₂⟩,x₃⟩,x₄⟩,u⟩ := ok
    exact (p.fixed x₁ x₂ x₃ x₄).imp_right fun h => h.1.pick _ u
  · rw [any_append]
    exact (p.fixed ok.1.1.1 ok.1.1.2 ok.1.2 ok.2).imp_right fun h => Or.inl h.2.1
  · rw [any_append]
    exact (p.fixed ok.1.1.1 ok.1.1.2 ok.1.2 ok.2).imp_right fun h => Or.inl h.2.2
  · rw [any_append,AnyP]
    obtain ⟨⟨⟨⟨⟨x₁,x₂⟩,x₃⟩,x₄⟩,x₅⟩,u⟩ := ok
    exact (p.transfer x₁ x₂ x₃ x₄ x₅).imp_right fun h => h.imp_right fun h' => h'.pick _ u
  · obtain ⟨⟨⟨⟨x₁,x₂⟩,x₃⟩,x₄⟩,ne⟩ := ok
    exact p.pairing x₁ x₂ x₃ x₄ ne
  · rw [any_append]
    obtain ⟨⟨⟨⟨⟨⟨x₁,x₂⟩,x₃⟩,x₄⟩,x₅⟩,ne⟩,num⟩ := ok
    exact (p.full x₁ x₂ x₃ x₄ x₅ ne).imp_right fun h => h.pick _ num
  obtain ⟨⟨⟨⟨x₁,x₂⟩,x₃⟩,x₄⟩,x₅⟩ := ok
  exact p.fifth x₁ x₂ x₃ x₄ x₅

#print axioms Balances.pick
#print axioms AllP.pick
#print axioms RealP.probe

end Nano.Pivots
