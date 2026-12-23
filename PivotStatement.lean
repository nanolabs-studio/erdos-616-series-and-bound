/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import PivotBoundAll
import all PivotBoundAll
public import Mathlib.Data.ENat.Lattice

/-!
Comparison file for Erdős problem 616, nanø Research, 2026.

Modified extract from the Formal Conjectures project, Apache License 2.0.
https://github.com/google-deepmind/formal-conjectures/tree/5f895c05f41b1e370046994efbea9156eccb9252
From FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean and
FormalConjecturesForMathlib/Combinatorics/Hypergraph/Extremal.lean:
retain the four definitions below, omit all other declarations, adapt imports to
Mathlib v4.37.1 and prove the upper bound for the series starting at rank 126.
The four definitions are qualified explicitly under Nano.Pivots.FC to allow
comparison in the same project as other ranks.
-/

namespace Nano.Pivots.FC

namespace Set

@[expose] public def HasFiniteTransversal {V : Type*} (F : Set (Finset V)) (k : ℕ) : Prop :=
  ∃ S : Finset V, S.card ≤ k ∧ ∀ e ∈ F, ∃ v ∈ S, v ∈ e

end Set

namespace Finset

variable {V : Type*} [DecidableEq V]

@[expose] public def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

@[expose] public def hypergraphInduce (H : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  H.filter (· ⊆ S)

end Finset

namespace Hypergraph

@[expose] public noncomputable def localTransversalBound (r v a : ℕ) : ℕ∞ :=
  ⨅ (b : ℕ) (_ : ∀ (n : ℕ) (H : Finset (Finset (Fin n))), Finset.IsUniform H r →
    (∀ S : Finset (Fin n), S.card ≤ v →
      Set.HasFiniteTransversal (Finset.hypergraphInduce H S : Set (Finset (Fin n))) a) →
    Set.HasFiniteTransversal (H : Set (Finset (Fin n))) b), (b : ℕ∞)

end Hypergraph

end Nano.Pivots.FC

namespace Nano.Pivots
open Finset

public theorem numbered_series (t : ℕ) (ht : 25 ≤ t) (n : ℕ)
    (H : Finset (Finset (Fin n))) (h : FC.Finset.IsUniform H (5*t+1))
    (p : ∀ S : Finset (Fin n), S.card ≤ 3*(5*t+1)-3 →
      FC.Set.HasFiniteTransversal (FC.Finset.hypergraphInduce H S : Set (Finset (Fin n))) 1) :
    FC.Set.HasFiniteTransversal (H : Set (Finset (Fin n))) t := by
  refine transversal_series t ht (↑H : Set (Finset (Fin n))) h ?_
  intro S s A a sub
  obtain ⟨D,c,g⟩ := p S s
  obtain ⟨z,d,q⟩ := g A (mem_filter.mpr ⟨a,sub⟩)
  refine ⟨z,q,?_⟩
  intro B b u
  obtain ⟨w,e,j⟩ := g B (mem_filter.mpr ⟨b,u⟩)
  have eq := card_le_one.mp c w e z d
  exact eq ▸ j

public theorem erdos_616_from_126 (t : ℕ) (ht : 25 ≤ t) :
    FC.Hypergraph.localTransversalBound (5*t+1) (3*(5*t+1)-3) 1 ≤ (t : ℕ∞) :=
  iInf₂_le t (numbered_series t ht)

#print axioms numbered_series
#print axioms erdos_616_from_126

end Nano.Pivots
