module

public import PivotUpper36
import all PivotUpper36
public import PivotFullNumbered
import all PivotFullNumbered
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Image

namespace Nano.Pivots
open Finset

public theorem erdos_616_exact_36_96 (t : ℕ) (ht : 7 ≤ t) (small : t ≤ 19) :
    FC.Hypergraph.localTransversalBound (5*t+1) (3*(5*t+1)-3) 1 = (t : ℕ∞) := by
  apply le_antisymm (erdos_616_from_36 t ht)
  have old := Full.lower_all_ranks (5*t+1) (by omega)
  rwa [show (3*(5*t+1)+16)/16 = t by omega] at old

public theorem exact_both (t : ℕ) (ht : 7 ≤ t) (small : t ≤ 19) :
    (∀ (α : Type) [DecidableEq α] (H : Set (Finset α)), SeriesRule t H → Covers H t) ∧
    ∃ (H : Set (Finset Full.Ground)), SeriesRule t H ∧ ¬ Covers H (t-1) := by
  refine ⟨fun _ _ _ a => covers_from_7 ht a, Full.denseExample (5*t+1) (t-1),
          ?_,Full.dense_insufficient _ _⟩
  have p := Full.model_local (r:=5*t+1) (s:=t-1) (by omega) (by omega)
  refine ⟨p.1,fun U hu => p.2 U (by omega)⟩

public theorem erdos_616_next_101 (t : ℕ) (ht : 20 ≤ t) (small : t ≤ 35) :
    FC.Hypergraph.localTransversalBound (5*t+1) (3*(5*t+1)-3) 1 = ((t-1 : ℕ) : ℕ∞) ∨
    FC.Hypergraph.localTransversalBound (5*t+1) (3*(5*t+1)-3) 1 = (t : ℕ∞) := by
  have up := erdos_616_from_36 t (by omega)
  have lo := Full.lower_all_ranks (5*t+1) (by omega)
  rw [show (3*(5*t+1)+16)/16 = t-1 by omega] at lo
  generalize FC.Hypergraph.localTransversalBound (5*t+1) (3*(5*t+1)-3) 1 = z at *
  induction z using ENat.recTopCoe with
  | top => simp at up
  | coe k =>
    have u : k ≤ t := by exact_mod_cast up
    have l : t-1 ≤ k := by exact_mod_cast lo
    exact_mod_cast (show k=t-1 ∨ k=t by omega)

public theorem exact_91 :
    FC.Hypergraph.localTransversalBound 91 270 1 = 18 :=
  erdos_616_exact_36_96 18 (by decide) (by decide)

public theorem exact_96 :
    FC.Hypergraph.localTransversalBound 96 285 1 = 19 :=
  erdos_616_exact_36_96 19 (by decide) (by decide)

#print axioms erdos_616_exact_36_96
#print axioms exact_both
#print axioms erdos_616_next_101
#print axioms exact_91
#print axioms exact_96

end Nano.Pivots
