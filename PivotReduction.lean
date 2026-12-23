module

public import PivotGap
import all PivotGap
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
    {A B C D R G U V W : Finset α} {i j p q x z : α} {E L : α → Finset α}
variable {H J K Z : Finset α} {k : α}

public def Missing (t : ℕ) {α : Type} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ {A B C D i j}, Center t F A B → Arm F A B i C → Arm F A B j D → i ≠ j →
    (C ∩ D).card + 1 ≠ 2*t ∧ (C ∩ D).card + 2 ≠ 2*t

public theorem Start.small_or_max (s : Start t F) (crit : Critical t F) (m : Missing t F) :
    SmallOrMax t F := by
  intro A B C D i j c a b ne
  have neq : C ≠ D := fun he => ne (b.unique a.point.1 (he ▸ a.point.2))
  have := s.cap crit a.edge b.edge neq
  have := m c a b ne
  omega

public theorem Start.reduced (s : Start t F) (crit : Critical t F) (m : Missing t F) :
    Bound t F := by
  intro A B C D i j c a b ne
  exact no_top s (s.geometry crit) (s.small_or_max crit m) c a b ne

public theorem Start.two_exclusions (s : Start t F) (crit : Critical t F) (m : Missing t F)
    (c : Center t F A B) (a : Arm F A B i C) (b : Arm F A B j D) (ne : i ≠ j) :
    (C ∩ D).card = 2 * (A ∩ (C ∩ D)).card ∧
    (A ∩ (C ∩ D)).card = (B ∩ (C ∩ D)).card ∧
    (A ∩ (C ∩ D)).card + 2 ≤ t :=
  equal_projections (s.geometry crit) (s.reduced crit m) c a b ne

public theorem Start.no_short_trace (s : Start t F) (crit : Critical t F) (m : Missing t F)
    (f : Fan t F A B E) (hr : R ∈ F) : t+1 ≤ (R ∩ repeated A B E).card :=
  f.hit_full (s.geometry crit) (s.reduced crit m) hr

#print axioms Start.small_or_max
#print axioms Start.reduced
#print axioms Start.two_exclusions
#print axioms Start.no_short_trace

end Nano.Pivots
