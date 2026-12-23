module

public import PivotSeriesResult
import all PivotSeriesResult
public import PivotNoBalanced
import all PivotNoBalanced
public import PivotFinite
import all PivotFinite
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
    {H : Set (Finset α)}

public theorem Start.impossible_from_25 (s : Start t F) (crit : Critical t F) (ht : 25 ≤ t) :
    False := by
  exact no_balanced ht (s.geometry crit) (s.reduced crit (s.both_missing crit (by omega))) s.center

public theorem covers_from_25 (ht : 25 ≤ t) (rule : SeriesRule t H) : Covers H t := by
  by_contra fail
  obtain ⟨_,_,s,crit⟩ := finite_start (by omega) rule fail
  exact s.impossible_from_25 crit ht

/- Arbitrary populations and collections of finite sets, including infinite collections. -/
public theorem transversal_series (t : ℕ) (ht : 25 ≤ t) (H : Set (Finset α))
    (uniform : ∀ A ∈ H, A.card = 5*t+1)
    (local_rule : ∀ U : Finset α, U.card ≤ 3*(5*t+1)-3 → ∀ A ∈ H, A ⊆ U →
        ∃ z ∈ A, ∀ B ∈ H, B ⊆ U → z ∈ B) :
    ∃ T : Finset α, T.card ≤ t ∧ ∀ A ∈ H, ∃ z ∈ T, z ∈ A := by
  have rule : SeriesRule t H := ⟨uniform,fun U h => local_rule U (by omega)⟩
  obtain ⟨T,sz,meet⟩ := covers_from_25 ht rule
  refine ⟨T,sz,?_⟩
  intro A ha
  obtain ⟨z,hz⟩ := meet A ha
  exact ⟨z,(mem_inter.mp hz).2,(mem_inter.mp hz).1⟩

#print axioms Start.impossible_from_25
#print axioms covers_from_25
#print axioms transversal_series

end Nano.Pivots
