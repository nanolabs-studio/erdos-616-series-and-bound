module

public import PivotInitial
import all PivotInitial
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Image

/-! A four-team inequality and its equality cases. -/
namespace Nano.Pivots
open Finset
variable {τ : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {i j p q x z : α} {E L : α → Finset α}

public theorem count_cut (A B C : Finset α) :
    (C \ (A ∪ B)).card + (A ∩ C).card + (B ∩ C).card =
      C.card + (A ∩ B ∩ C).card := by
  have t := union_three A B C
  have l := card_sdiff_add_card_inter C (A ∪ B)
  rw [inter_comm C (A ∪ B)] at l
  have := card_union_add_card_inter (A ∪ B) C
  have := card_union_add_card_inter A B
  omega

public theorem Start.four (s : Start τ F)
    (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F) (hd : D ∈ F)
    (none : Disjoint (A ∩ B ∩ C) D) :
    (A ∩ B).card + (A ∩ C).card + (B ∩ C).card + (A ∩ D).card +
      (B ∩ D).card + ((C ∩ D) \ (A ∪ B)).card ≤
        (5*τ+3) + (A ∩ B ∩ C).card + (A ∩ B ∩ D).card := by
  let V := (C \ (A ∪ B)) ∪ (D \ (A ∪ B))
  have large : (15*τ+1) ≤ (A ∪ B ∪ V).card := by
    by_contra fail
    obtain ⟨z,za,hz⟩ := s.rule (A ∪ B ∪ V) (by omega) A ha
      (Subset.trans subset_union_left subset_union_left)
    have zb := hz B hb (Subset.trans subset_union_right subset_union_left)
    have zc : z ∈ C := by
      apply hz C hc
      intro y hy
      by_cases yes : y ∈ A ∪ B
      · exact mem_union_left _ yes
      exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hy,yes⟩))
    have zd : z ∈ D := by
      apply hz D hd
      intro y hy
      by_cases yes : y ∈ A ∪ B
      · exact mem_union_left _ yes
      exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hy,yes⟩))
    exact disjoint_left.mp none (mem_inter.mpr ⟨mem_inter.mpr ⟨za,zb⟩,zc⟩) zd
  have eq : (C \ (A ∪ B)) ∩ (D \ (A ∪ B)) = (C ∩ D) \ (A ∪ B) := by
    ext z
    simp only [mem_sdiff,mem_inter]
    tauto
  have t := card_union_add_card_inter (C \ (A ∪ B)) (D \ (A ∪ B))
  rw [eq] at t
  change V.card + _ = _ at t
  have x := count_cut A B C
  have y := count_cut A B D
  have w := card_union_add_card_inter A B
  rw [s.size A ha,s.size B hb] at w
  rw [s.size C hc] at x
  rw [s.size D hd] at y
  have := card_union_le (A ∪ B) V
  omega

public theorem Start.triangle (s : Start τ F) (ha : A ∈ F) (hb : B ∈ F)
    (hc : C ∈ F) (t : (A ∩ B ∩ C).card ≤ τ) :
    (A ∩ C).card + (B ∩ C).card ≤ (2*τ+1) + (A ∩ B ∩ C).card := by
  obtain ⟨U,sub,inside,sz⟩ := exists_subsuperset_card_eq
    (show A ∩ B ∩ C ⊆ A ∩ B from inter_subset_left) t
    (show τ ≤ (A ∩ B).card from le_trans (by omega : τ ≤ (τ+1)) (s.low ha hb))
  obtain ⟨D,hd,d⟩ := s.free U sz.le
  have q := s.four ha hb hc hd (Disjoint.mono_left sub d)
  have x := card_avoids inside d
  rw [sz] at x
  have := s.low ha hd
  have := s.low hb hd
  omega

public theorem Start.trace_small (s : Start τ F) (ha : A ∈ F) (hb : B ∈ F)
    (hc : C ∈ F) (t : (A ∩ B ∩ C).card ≤ τ) :
    (A ∩ B).card ≤ τ + (A ∩ B ∩ C).card := by
  have eq : A ∩ C ∩ B = A ∩ B ∩ C := by rw [inter_assoc,inter_comm C B,← inter_assoc]
  have p := s.triangle ha hc hb (by rw [eq]; exact t)
  rw [eq] at p
  have := s.low hc hb
  omega

public theorem Start.tight (s : Start τ F) (c : Center τ F A B)
    (a : Arm F A B i C) : (A ∩ C).card=(τ+1) := by
  have t := s.triangle c.left c.right a.edge (by rw [a.cut,card_singleton];have := s.large;omega)
  rw [a.cut,card_singleton] at t
  have := s.low c.left a.edge
  have := s.low c.right a.edge
  omega

public theorem Start.split (s : Start τ F) (c : Center τ F A B)
    (a : Arm F A B i C) (b : Arm F A B j D) (ne : i ≠ j) :
    C ∩ D ⊆ region A B := by
  have d : Disjoint (A ∩ B ∩ C) D := by
    apply disjoint_left.mpr
    intro z hz h'
    obtain ⟨h1,h2⟩ := mem_inter.mp hz
    exact ne ((a.unique h1 h2).symm.trans (b.unique h1 h'))
  have q := s.four c.left c.right a.edge b.edge d
  rw [c.card,s.tight c a,s.tight c.flip a.flip,s.tight c b,s.tight c.flip b.flip,
    a.cut,b.cut,card_singleton,card_singleton] at q
  have sub : C ∩ D ⊆ A ∪ B := sdiff_eq_empty_iff_subset.mp
    (card_eq_zero.mp (by omega))
  intro z hz
  have inU := mem_union.mp (sub hz)
  have out : ¬(z ∈ A ∧ z ∈ B) := fun h =>
    disjoint_left.mp d (mem_inter.mpr ⟨mem_inter.mpr h,(mem_inter.mp hz).1⟩) (mem_inter.mp hz).2
  simp only [region,mem_union,mem_sdiff]
  tauto

#print axioms count_cut
#print axioms Start.four
#print axioms Start.triangle
#print axioms Start.trace_small
#print axioms Start.tight
#print axioms Start.split

end Nano.Pivots
