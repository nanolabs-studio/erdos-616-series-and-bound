module

public import PivotPenultimate
import all PivotPenultimate
public import LocalStar
import all LocalStar
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Image

/-! The pair test and its equality case, for any companion of the first pair. -/
namespace Nano.Pivots
open Finset
variable {τ : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {i j p q x z : α} {E L : α → Finset α}
variable {K S T : Finset α}

public theorem Fan.budget_rule (f : Fan τ F A B E) (h : Geometry τ F) (hr : R ∈ F) (hg : G ∈ F)
    (ne : R ≠ G) :
    (R ∩ G).card ≤ (τ+1) + (R ∩ G ∩ region A B).card ∧
    ((R ∩ G).card = (τ+1) + (R ∩ G ∩ region A B).card →
      ∀ i ∈ A ∩ B, R ∩ G ∩ region A B ⊆ R ∩ G ∩ E i ∧
        (R ∩ G ∩ E i).card = (R ∩ G).card-τ) := by
  let T := R ∩ G
  let D := T ∩ region A B
  let L := fun i => T ∩ E i
  have sm : D ⊆ T := inter_subset_left
  have len : T.card = τ + (T.card-τ) := by
    have low : (τ+1) ≤ T.card := h.low R hr G hg
    omega
  have sub : ∀ i ∈ A ∩ B, L i ⊆ T := fun _ _ => inter_subset_left
  have high : ∀ i ∈ A ∩ B, T.card-τ ≤ (L i).card := by
    intro i hi
    have p : T.card ≤ τ + (L i).card := h.trace R hr G hg ne (E i) (f.arm i hi).edge
    omega
  have dis : (↑(A ∩ B) : Set α).PairwiseDisjoint (fun i => L i \ D) := by
    intro i hi j hj neq
    apply disjoint_left.mpr
    intro z hz h'
    obtain ⟨zi,out⟩ := mem_sdiff.mp hz
    obtain ⟨zt,ze⟩ := mem_inter.mp zi
    have zj := (mem_inter.mp (mem_sdiff.mp h').1).2
    exact out (mem_inter.mpr ⟨zt,h.split f.base (f.arm i hi) (f.arm j hj) neq
      (mem_inter.mpr ⟨ze,zj⟩)⟩)
  have hc : (A ∩ B).card = τ+1 := f.base.card
  have res := Nano.Star.common_bound (show 0 < τ by have := h.large;omega) hc len sm sub dis high
  change T.card ≤ (τ+1)+D.card ∧ (T.card = (τ+1)+D.card → _)
  refine ⟨by omega,?_⟩
  intro eq i hi
  exact Nano.Star.exact_trace hc len sm sub dis high (by omega) i hi

public theorem pairing_rule (s : Start τ F) (crit : Critical τ F) (h : Geometry τ F) (c : Center τ F A B)
    (hr : R ∈ F) (hg : G ∈ F) (ne : R ≠ G) :
    (R ∩ G).card ≤ (τ+1) + (R ∩ G ∩ region A B).card ∧
    ((R ∩ G).card = (τ+1) + (R ∩ G ∩ region A B).card →
       ∀ {i C}, Arm F A B i C →
       (R ∩ C).card=(τ+1) ∧ (G ∩ C).card=(τ+1) ∧ (R ∩ G ∩ C).card=(R ∩ G).card-τ ∧
       (R ∩ G ∩ C ∩ region A B).card=(R ∩ G ∩ region A B).card) := by
  constructor
  · obtain ⟨E,f⟩ := h.choose_fan c
    exact (f.budget_rule h hr hg ne).1
  intro eq i C a
  obtain ⟨L,f,fi⟩ := h.fan_at c a
  obtain ⟨inc,sz⟩ := (f.budget_rule h hr hg ne).2 eq i a.point.1
  rw [fi] at inc sz
  have full : (R ∩ G).card = τ + (R ∩ G ∩ C).card := by omega
  have cap := s.cap crit hr hg ne
  have cr := s.exact_center hr hg cap a.edge full
  have cg := s.exact_center hg hr (by rw [inter_comm]; exact cap)
    a.edge (by rw [inter_comm G R]; exact full)
  have e : R ∩ G ∩ C ∩ region A B = R ∩ G ∩ region A B := by
    apply Subset.antisymm
    · exact inter_subset_inter inter_subset_left (fun _ hz => hz)
    exact subset_inter inc inter_subset_right
  exact ⟨cr.card,cg.card,sz,congrArg Finset.card e⟩

public theorem empty_quartet (s : Start τ F) (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F) (hd : D ∈ F)
    (none : (A ∩ B ∩ C ∩ D).card=0) :
    (A ∩ B).card + (A ∩ C).card + (B ∩ C).card + (A ∩ D).card +
    (B ∩ D).card + (C ∩ D).card ≤ (5*τ+3)+(A ∩ B ∩ C).card+(A ∩ B ∩ D).card+
      (A ∩ C ∩ D).card+(B ∩ C ∩ D).card := by
  have r := s.four ha hb hc hd (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp none))
  have t := count_cut A B (C ∩ D)
  rw [← inter_assoc A C D,← inter_assoc B C D,← inter_assoc (A ∩ B) C D] at t
  omega

public def Occurs {α : Type} [DecidableEq α] (τ : ℕ) (F : Finset (Finset α)) (s : ℕ) : Prop :=
  ∃ A B C D i j, Center τ F A B ∧ Arm F A B i C ∧ Arm F A B j D ∧
    i ≠ j ∧ (C ∩ D).card=s

public def Project {α : Type} [DecidableEq α] (τ : ℕ) (F : Finset (Finset α)) (p q : ℕ) : Prop :=
  1 ≤ p ∧ 1 ≤ q ∧ p ≤ τ ∧ q ≤ τ ∧ p ≤ q+1 ∧ q ≤ p+1 ∧ Occurs τ F (p+q)

public theorem project_rule (s : Start τ F) (crit : Critical τ F) (h : Geometry τ F) (c : Center τ F A B) (a : Arm F A B i C)
    (b : Arm F A B j D) (ne : i ≠ j) :
    (A ∩ (C ∩ D)).card + (B ∩ (C ∩ D)).card = (C ∩ D).card ∧
      Project τ F (A ∩ (C ∩ D)).card (B ∩ (C ∩ D)).card := by
  have sm := span_arms h c a b ne
  have := half_bound h c a b
  have := half_bound h c.flip a.flip b.flip
  have := h.low C a.edge D b.edge
  have diff : C ≠ D := fun he => ne (b.unique a.point.1 (he ▸ a.point.2))
  have := s.cap crit a.edge b.edge diff
  exact ⟨sm,by omega,by omega,by omega,by omega,by omega,by omega,
    ⟨A,B,C,D,i,j,c,a,b,ne,sm.symm⟩⟩

public theorem moved_one (h : Geometry τ F) (c : Center τ F A B) (hr : R ∈ F)
    (hit : (R ∩ region A B).card=τ) (a : Arm F A B i C) : (R ∩ C).card=(τ+1) := by
  obtain ⟨G,hg,dis⟩ := h.free (R ∩ region A B) hit.le
  obtain ⟨E,f,e⟩ := h.fan_at c a
  have miss : Disjoint (R ∩ G) (repeated A B E) := by
    apply disjoint_left.mpr
    intro z hz h'
    exact disjoint_left.mp dis
      (mem_inter.mpr ⟨(mem_inter.mp hz).1,repeated_inside A B E h'⟩) (mem_inter.mp hz).2
  obtain ⟨base,all⟩ := f.transferred h hr hg miss
  have small := all i a.point.1
  rw [e] at small
  obtain ⟨q,hq⟩ := card_eq_one.mp small
  exact h.tight base (show Arm F R G q C from ⟨a.edge,hq⟩)

public theorem moved_two (s : Start τ F) (crit : Critical τ F) (h : Geometry τ F) (c : Center τ F A B) (hr : R ∈ F)
    (hit : (R ∩ region A B).card=τ) (a : Arm F A B i C) (b : Arm F A B j D) (ne : i ≠ j) :
    Project τ F (R ∩ (C ∩ D)).card ((C ∩ D).card - (R ∩ (C ∩ D)).card) := by
  obtain ⟨G,hg,dis⟩ := h.free (R ∩ region A B) hit.le
  obtain ⟨L,l,e⟩ := h.fan_at c a
  let E := fun k => if k=j then D else L k
  have f : Fan τ F A B E := l.replace b
  have ei : E i=C := by simp [E,ne,e]
  have ej : E j=D := by simp [E]
  have miss : Disjoint (R ∩ G) (repeated A B E) := by
    apply disjoint_left.mpr
    intro z hz h'
    exact disjoint_left.mp dis
      (mem_inter.mpr ⟨(mem_inter.mp hz).1,repeated_inside A B E h'⟩) (mem_inter.mp hz).2
  obtain ⟨p,q,m,n,pq⟩ := f.moved_pair h hr hg miss a.point.1 b.point.1 ne
  rw [ei] at m
  rw [ej] at n
  obtain ⟨sizes,pr⟩ := project_rule s crit h (f.transferred h hr hg miss).1 m n pq
  rwa [← sizes,Nat.add_sub_cancel_left]

public theorem Fan.five_rule (f : Fan τ F A B E) (h : Geometry τ F)
    (hr : R ∈ F) (hg : G ∈ F) (hc : C ∈ F)
    (miss : Disjoint (R ∩ G) (region A B)) :
    τ ≤ (C ∩ (region A B ∩ region R G)).card := by
  have sc := repeated_inside A B E
  have t := f.transferred_repeat h hr hg (Disjoint.mono_right sc miss)
  exact (f.hit_base h hc).trans (card_le_card (inter_subset_inter (fun _ e => e) (subset_inter sc t)))

public theorem five_rule (h : Geometry τ F) (c : Center τ F A B) (hr : R ∈ F) (hg : G ∈ F)
    (hd : D ∈ F) (miss : (R ∩ G ∩ region A B).card=0) :
    τ ≤ (D ∩ (region A B ∩ region R G)).card := by
  obtain ⟨E,f⟩ := h.choose_fan c
  exact f.five_rule h hr hg hd (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp miss))

#print axioms Fan.budget_rule
#print axioms pairing_rule
#print axioms empty_quartet
#print axioms project_rule
#print axioms moved_one
#print axioms moved_two
#print axioms Fan.five_rule
#print axioms five_rule

end Nano.Pivots
