/- Diego Roldan · Nanø Labs Research. Erdős 616, claim B.
   Comparison against the expression in submission q4gbsa only. -/
import PivotRecentred
import Mathlib.Tactic.Linarith

namespace Nano.ReviewBound
open Nano.Recentred

theorem bound (r : ℕ) (h : 3 ≤ r) :
    FC.Hypergraph.localTransversalBound r (3*r-3) 1 ≤
      (((40000*(r+2)+200000)/200001 : ℕ) : ℕ∞) :=
  erdos_616_linear r h

example {α : Type} [DecidableEq α] (r : ℕ) (hr : 3 ≤ r) (H : Set (Finset α))
    (a : ∀ A ∈ H, A.card=r)
    (b : ∀ U : Finset α, U.card ≤ 3*r-3 → ∀ A ∈ H, A ⊆ U →
      ∃ z ∈ A, ∀ B ∈ H, B ⊆ U → z ∈ B) :
    ∃ T : Finset α, T.card ≤ (40000*(r+2)+200000)/200001 ∧
      ∀ A ∈ H, ∃ z ∈ T, z ∈ A :=
  linear_cover hr a b

def previous (r : ℕ) := (80000*(r+2)+400000)/400001

theorem comparison (r : ℕ) : linCeil r ≤ previous r := by
  apply (lin_round r _).mpr
  unfold previous
  omega

theorem thresholds (t : ℕ) :
    (linCeil (5*t+2) ≤ t ↔ 160000 ≤ t) ∧ (previous (5*t+2) ≤ t ↔ 320000 ≤ t) := by
  unfold linCeil previous
  omega

theorem sample : linCeil 800002 = 160000 ∧ previous 800002 = 160001 := by decide

#print axioms bound
#print axioms Nano.Recentred.erdos_616_linear
#print axioms Nano.Recentred.linear_cover
#print axioms Nano.Recentred.erdos_616_second_class
#print axioms comparison
#print axioms thresholds
#print axioms sample

end Nano.ReviewBound
