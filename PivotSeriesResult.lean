module

public import PivotSeriesPart5
import all PivotSeriesPart5

/-! Uniform exclusions at all ranks 5t+1 from 26 on. -/
namespace Nano.Pivots
open Finset
variable {α : Type} [DecidableEq α] {F : Finset (Finset α)} {t ι : ℕ}
    {A B C D R : Finset α} {i j : α} {E : α → Finset α}

public theorem series5_impossible (s : Start (series5.t.val ι) F)
    (crit : Critical (series5.t.val ι) F) :
    ¬ Occurs (series5.t.val ι) F (2*series5.t.val ι-2) := by
  intro occ
  exact case16n1no (series5_valid s crit) (s.geometry crit)
    (series5_root (s.geometry crit) occ)

public theorem Start.no_second (s : Start t F) (crit : Critical t F) (ht : 5 ≤ t) :
    ¬ Occurs t F (2*t-2) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [← series5_t u] at s crit ⊢
  exact series5_impossible s crit

public theorem Start.both_missing (s : Start t F) (crit : Critical t F) (ht : 5 ≤ t) :
    Missing t F := by
  apply s.one_gap crit
  intro A B C D i j c a b ne eq
  exact s.no_second crit ht ⟨A,B,C,D,i,j,c,a,b,ne,by omega⟩

public theorem Start.balanced_arms (s : Start t F) (crit : Critical t F) (ht : 5 ≤ t)
    (c : Center t F A B) (a : Arm F A B i C) (b : Arm F A B j D) (ne : i ≠ j) :
    (C ∩ D).card = 2 * (A ∩ (C ∩ D)).card ∧
    (A ∩ (C ∩ D)).card = (B ∩ (C ∩ D)).card ∧
    (A ∩ (C ∩ D)).card + 2 ≤ t :=
  s.two_exclusions crit (s.both_missing crit ht) c a b ne

public theorem Start.arm_sizes (s : Start t F) (crit : Critical t F) (ht : 5 ≤ t)
    (c : Center t F A B) (a : Arm F A B i C) (b : Arm F A B j D) (ne : i ≠ j) :
    t+1 ≤ (C ∩ D).card ∧ (C ∩ D).card % 2 = 0 ∧ (C ∩ D).card + 4 ≤ 2*t := by
  have := s.low a.edge b.edge
  have := s.balanced_arms crit ht c a b ne
  omega

public theorem Start.repeated_hit (s : Start t F) (crit : Critical t F) (ht : 5 ≤ t)
    (f : Fan t F A B E) (hr : R ∈ F) : t+1 ≤ (R ∩ repeated A B E).card :=
  s.no_short_trace crit (s.both_missing crit ht) f hr

public theorem even_intersection_series (ht : 5 ≤ t)
    (size : ∀ X ∈ F, X.card = 5*t+1)
    (rule : ∀ U : Finset α, U.card ≤ 15*t → ∀ X ∈ F, X ⊆ U →
      ∃ z ∈ X, ∀ Y ∈ F, Y ⊆ U → z ∈ Y)
    (free : ∀ U : Finset α, U.card ≤ t → ∃ X ∈ F, Disjoint U X)
    (crit : ∀ X ∈ F, ∃ U : Finset α, U.card ≤ t ∧ Disjoint U X ∧
      ∀ Y ∈ F, Y ≠ X → (U ∩ Y).Nonempty)
    (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F) (hd : D ∈ F)
    (ab : (A ∩ B).card=t+1) (ac : A ∩ B ∩ C = {i}) (ad : A ∩ B ∩ D = {j})
    (ne : i ≠ j) :
    ∃ k : ℕ, t+1 ≤ 2*k ∧ k+2 ≤ t ∧
      (C ∩ D).card = 2*k ∧ (A ∩ (C ∩ D)).card = k ∧ (B ∩ (C ∩ D)).card = k := by
  have s : Start t F := ⟨by omega,size,rule,free⟩
  have c : Center t F A B := ⟨ha,hb,ab⟩
  obtain ⟨p,q,r⟩ := s.balanced_arms crit ht c ⟨hc,ac⟩ ⟨hd,ad⟩ ne
  refine ⟨(A ∩ (C ∩ D)).card,?_,r,p,rfl,q.symm⟩
  rw [← p]
  exact s.low hc hd

#print axioms series5_impossible
#print axioms Start.no_second
#print axioms Start.both_missing
#print axioms Start.balanced_arms
#print axioms Start.arm_sizes
#print axioms Start.repeated_hit
#print axioms even_intersection_series

end Nano.Pivots
