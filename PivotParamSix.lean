module

public import PivotParamPairRule
import all PivotParamPairRule
public import PivotReduction
import all PivotReduction
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Image

/-! Canonical orientation for the series of certificates. -/
namespace Nano.Pivots
open Finset

public def RootCase {α : Type} [DecidableEq α] (τ : ℕ) (F : Finset (Finset α)) (s : ℕ) : Prop :=
  ∃ A B C D i j, Center τ F A B ∧ Arm F A B i C ∧ Arm F A B j D ∧ i ≠ j ∧
    (C ∩ D).card=s ∧ (A ∩ (C ∩ D)).card=s/2 ∧ (B ∩ (C ∩ D)).card=s-s/2

variable {τ : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {i j p q x z : α} {E L : α → Finset α}
variable {K S T : Finset α}

public theorem start_sorted (h : Geometry τ F) {m : ℕ} (a : Occurs τ F m) : RootCase τ F m := by
  obtain ⟨A,B,C,D,i,j,c,b,d,ne,size⟩ := a
  have sm := span_arms h c b d ne
  have := half_bound h c b d
  have := half_bound h c.flip b.flip d.flip
  rcases le_total (A ∩ (C ∩ D)).card (B ∩ (C ∩ D)).card with l|r
  · exact ⟨A,B,C,D,i,j,c,b,d,ne,size,by omega,by omega⟩
  exact ⟨B,A,C,D,i,j,c.flip,b.flip,d.flip,ne,size,by omega,by omega⟩

public theorem root_intersections (h : Geometry τ F) (c : Center τ F A B)
    (b : Arm F A B i C) (d : Arm F A B j D) (ne : i ≠ j) :
    A.card=(5*τ+1) ∧ B.card=(5*τ+1) ∧ C.card=(5*τ+1) ∧ D.card=(5*τ+1) ∧
    (A ∩ B).card=(τ+1) ∧ (A ∩ C).card=(τ+1) ∧ (A ∩ D).card=(τ+1) ∧
    (B ∩ C).card=(τ+1) ∧ (B ∩ D).card=(τ+1) ∧ (A ∩ B ∩ C).card=1 ∧
    (A ∩ B ∩ D).card=1 ∧ (A ∩ B ∩ (C ∩ D)).card=0 := by
  exact ⟨h.size _ c.left,h.size _ c.right,h.size _ b.edge,h.size _ d.edge,
    c.card,h.tight c b,h.tight c d,h.tight c.flip b.flip,h.tight c.flip d.flip,
    by rw [b.cut,card_singleton],by rw [d.cut,card_singleton],
    by rw [disjoint_iff_inter_eq_empty.mp (arms_disjoint b d ne),card_empty]⟩

public theorem outside_size (h : Geometry τ F) (c : Center τ F A B) (hr : R ∈ F) :
    τ + 2*(A ∩ B ∩ R).card ≤ (A ∩ R).card + (B ∩ R).card := by
  have u := card_region A B R
  rw [inter_comm R (A ∩ B),inter_comm R A,inter_comm R B] at u
  have := outside_anchors h c hr
  omega

#print axioms start_sorted
#print axioms root_intersections
#print axioms outside_size

end Nano.Pivots
