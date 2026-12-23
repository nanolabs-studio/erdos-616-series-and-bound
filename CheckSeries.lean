/- Diego Roldan · Nanø Labs Research. Erdős 616, claim A.
   Independent import check. The range 9..19 skips the prior ranks 36 and 41. -/
import PivotFullSeries
import PivotFrom36
import PivotUpper36
import PivotStatement
import Mathlib.Tactic.Linarith

namespace Nano.ReviewSeries
open Nano.Pivots

theorem upper (t : ℕ) (ht : 7 ≤ t) :
    FC.Hypergraph.localTransversalBound (5*t+1) (3*(5*t+1)-3) 1 ≤ (t : ℕ∞) :=
  erdos_616_from_36 t ht

theorem exact_range (t : ℕ) (ht : 9 ≤ t) (hmax : t ≤ 19) :
    FC.Hypergraph.localTransversalBound (5*t+1) (3*(5*t+1)-3) 1 = (t : ℕ∞) :=
  erdos_616_exact_36_96 t (by omega) hmax

example {α : Type} [DecidableEq α] (t : ℕ) (ht : 7 ≤ t) (H : Set (Finset α))
    (size : ∀ A ∈ H, A.card = 5*t+1)
    (rule : ∀ U : Finset α, U.card ≤ 3*(5*t+1)-3 → ∀ A ∈ H, A ⊆ U →
      ∃ z ∈ A, ∀ B ∈ H, B ⊆ U → z ∈ B) :
    ∃ T : Finset α, T.card ≤ t ∧ ∀ A ∈ H, ∃ z ∈ T, z ∈ A :=
  transversal_from_36 t ht H size rule

example : FC.Hypergraph.localTransversalBound 46 135 1 = ((9 : ℕ) : ℕ∞) :=
  exact_range 9 (by decide) (by decide)
example : FC.Hypergraph.localTransversalBound 51 150 1 = ((10 : ℕ) : ℕ∞) :=
  exact_range 10 (by decide) (by decide)
example : FC.Hypergraph.localTransversalBound 56 165 1 = ((11 : ℕ) : ℕ∞) :=
  exact_range 11 (by decide) (by decide)
example : FC.Hypergraph.localTransversalBound 61 180 1 = ((12 : ℕ) : ℕ∞) :=
  exact_range 12 (by decide) (by decide)
example : FC.Hypergraph.localTransversalBound 66 195 1 = ((13 : ℕ) : ℕ∞) :=
  exact_range 13 (by decide) (by decide)
example : FC.Hypergraph.localTransversalBound 71 210 1 = ((14 : ℕ) : ℕ∞) :=
  exact_range 14 (by decide) (by decide)
example : FC.Hypergraph.localTransversalBound 76 225 1 = ((15 : ℕ) : ℕ∞) :=
  exact_range 15 (by decide) (by decide)
example : FC.Hypergraph.localTransversalBound 81 240 1 = ((16 : ℕ) : ℕ∞) :=
  exact_range 16 (by decide) (by decide)
example : FC.Hypergraph.localTransversalBound 86 255 1 = ((17 : ℕ) : ℕ∞) :=
  exact_range 17 (by decide) (by decide)
example : FC.Hypergraph.localTransversalBound 91 270 1 = ((18 : ℕ) : ℕ∞) :=
  exact_range 18 (by decide) (by decide)
example : FC.Hypergraph.localTransversalBound 96 285 1 = ((19 : ℕ) : ℕ∞) :=
  exact_range 19 (by decide) (by decide)

#print axioms upper
#print axioms exact_range
#print axioms Nano.Pivots.erdos_616_from_36
#print axioms Nano.Pivots.erdos_616_exact_36_96
#print axioms Nano.Pivots.exact_both

end Nano.ReviewSeries
