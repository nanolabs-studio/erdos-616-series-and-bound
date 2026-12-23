module

public import PivotStatement
import all PivotStatement
public import PivotFrom36
import all PivotFrom36
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Image

namespace Nano.Pivots
open Finset

public theorem numbered_from_36 (t : ℕ) (ht : 7 ≤ t) (n : ℕ)
    (H : Finset (Finset (Fin n))) (h : FC.Finset.IsUniform H (5*t+1))
    (p : ∀ S : Finset (Fin n), S.card ≤ 3*(5*t+1)-3 →
      FC.Set.HasFiniteTransversal (FC.Finset.hypergraphInduce H S : Set (Finset (Fin n))) 1) :
    FC.Set.HasFiniteTransversal (H : Set (Finset (Fin n))) t := by
  refine transversal_from_36 t ht (↑H : Set (Finset (Fin n))) h ?_
  intro S s A a sub
  obtain ⟨D,c,g⟩ := p S s
  obtain ⟨z,d,q⟩ := g A (mem_filter.mpr ⟨a,sub⟩)
  refine ⟨z,q,?_⟩
  intro B b u
  obtain ⟨w,e,j⟩ := g B (mem_filter.mpr ⟨b,u⟩)
  have eq := card_le_one.mp c w e z d
  exact eq ▸ j

public theorem erdos_616_from_36 (t : ℕ) (ht : 7 ≤ t) :
    FC.Hypergraph.localTransversalBound (5*t+1) (3*(5*t+1)-3) 1 ≤ (t : ℕ∞) :=
  iInf₂_le t (numbered_from_36 t ht)

#print axioms numbered_from_36
#print axioms erdos_616_from_36

end Nano.Pivots
