module

public import PivotFrame
import all PivotFrame
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image

/-! The local hypothesis, intersections of triples and the cost of avoiding τ points. -/
namespace Nano.Pivots
open Finset
variable {τ : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {i j p q x z : α} {E L : α → Finset α}

public def LocalRule {α : Type} [DecidableEq α] (τ : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ U : Finset α, U.card ≤ (15*τ) → ∀ A ∈ F, A ⊆ U →
    ∃ z ∈ A, ∀ B ∈ F, B ⊆ U → z ∈ B

public structure Start {α : Type} [DecidableEq α] (τ : ℕ) (F : Finset (Finset α)) : Prop where
  large : 4 ≤ τ
  size : ∀ A ∈ F, A.card=(5*τ+1)
  rule : LocalRule τ F
  free : ∀ U : Finset α, U.card ≤ τ → ∃ A ∈ F, Disjoint U A

public theorem Start.pair (s : Start τ F) (ha : A ∈ F) (hb : B ∈ F) :
    1 ≤ (A ∩ B).card := by
  have := s.large
  have sm : (A ∪ B).card ≤ (15*τ) := by
    have := card_union_le A B
    rw [s.size A ha,s.size B hb] at this
    omega
  obtain ⟨z,za,hz⟩ := s.rule (A ∪ B) sm A ha subset_union_left
  exact card_pos.mpr ⟨z,mem_inter.mpr ⟨za,hz B hb subset_union_right⟩⟩

public theorem union_three (A B C : Finset α) :
    (A ∪ B ∪ C).card + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card =
      A.card + B.card + C.card + (A ∩ B ∩ C).card := by
  have p := card_union_add_card_inter A B
  have q := card_union_add_card_inter (A ∪ B) C
  have r := card_union_add_card_inter (A ∩ C) (B ∩ C)
  have he : A ∩ C ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext z
    simp only [mem_inter]
    tauto
  rw [he,← union_inter_distrib_right] at r
  omega

public theorem Start.triple (s : Start τ F) (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F) :
    1 ≤ (A ∩ B ∩ C).card := by
  by_contra fail
  have t := union_three A B C
  rw [s.size A ha,s.size B hb,s.size C hc] at t
  have := s.pair ha hb
  have := s.pair ha hc
  have := s.pair hb hc
  obtain ⟨z,za,hz⟩ := s.rule (A ∪ B ∪ C) (by omega) A ha
    (Subset.trans subset_union_left subset_union_left)
  have zb := hz B hb (Subset.trans subset_union_right subset_union_left)
  have zc := hz C hc subset_union_right
  exact fail (card_pos.mpr ⟨z,mem_inter.mpr ⟨mem_inter.mpr ⟨za,zb⟩,zc⟩⟩)

public theorem Start.low (s : Start τ F) (ha : A ∈ F) (hb : B ∈ F) :
    (τ+1) ≤ (A ∩ B).card := by
  by_contra fail
  obtain ⟨C,hc,d⟩ := s.free (A ∩ B) (by omega)
  have hi := s.triple ha hb hc
  rw [disjoint_iff_inter_eq_empty.mp d,card_empty] at hi
  omega

public theorem card_avoids (sub : U ⊆ A) (miss : Disjoint U B) :
    (A ∩ B).card + U.card ≤ A.card := by
  have lim : A ∩ B ∪ U ⊆ A := union_subset inter_subset_left sub
  have no : Disjoint (A ∩ B) U := Disjoint.mono_left inter_subset_right miss.symm
  rw [← card_union_of_disjoint no]
  exact card_le_card lim

public theorem Start.shadow (s : Start τ F) {m : ℕ} (hm : (A ∩ B).card = m)
    (hc : C ∈ F) (ac : m ≤ (A ∩ C).card) (bc : m ≤ (B ∩ C).card)
    (sub : U ⊆ A ∩ B) (hu : U.card=τ) (avoid : Disjoint U C) :
    (C \ (A ∪ B)).card + m + τ ≤ (5*τ+1) := by
  have small := card_avoids sub avoid
  rw [hm,hu] at small
  have p := union_three A B C
  have q := card_union_add_card_inter A B
  have r := card_union_add_card_inter (A ∪ B) C
  have t := card_sdiff_add_card_inter C (A ∪ B)
  rw [inter_comm C (A ∪ B),s.size C hc] at t
  omega

public theorem Start.minimum (s : Start τ F) :
    ∃ A ∈ F, ∃ B ∈ F, ∀ R ∈ F, ∀ G ∈ F, (A ∩ B).card ≤ (R ∩ G).card := by
  obtain ⟨C,hc,_⟩ := s.free ∅ (by simp)
  have p : (F ×ˢ F).Nonempty := ⟨(C,C),mem_product.mpr ⟨hc,hc⟩⟩
  obtain ⟨⟨A,B⟩,q,r⟩ := exists_min_image (F ×ˢ F)
    (fun t => (t.1 ∩ t.2).card) p
  exact ⟨A,(mem_product.mp q).1,B,(mem_product.mp q).2,
    fun R hr G hg => r (R,G) (mem_product.mpr ⟨hr,hg⟩)⟩

public theorem Start.shrink (s : Start τ F) (ha : A ∈ F) (hb : B ∈ F)
    {m : ℕ} (hm : (A ∩ B).card=m)
    (least : ∀ R ∈ F, ∀ G ∈ F, m ≤ (R ∩ G).card)
    (q : ℕ) (sub : U ⊆ A ∩ B) (size : U.card ≤ τ*q) :
    ∃ V : Finset α, V.card ≤ q * ((4*τ+1)-m) ∧
      ∀ z ∈ U, ∃ R ∈ F, R ⊆ A ∪ B ∪ V ∧ z ∉ R := by
  induction q generalizing U with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    intro z hz
    rw [Nat.mul_zero] at size
    have := card_pos.mpr ⟨z,hz⟩
    omega
  | succ q ih =>
    rw [Nat.mul_succ] at size
    obtain ⟨T,ts,tc⟩ := exists_subset_card_eq (min_le_right τ U.card)
    have low := s.low ha hb
    obtain ⟨Z,tz,zs,zc⟩ := exists_subsuperset_card_eq (Subset.trans ts sub)
      (show T.card ≤ τ by omega) (by omega)
    obtain ⟨C,hc,d⟩ := s.free Z zc.le
    have lim := s.shadow hm hc (least A ha C hc) (least B hb C hc) zs zc d
    have e : (U \ T).card ≤ τ*q := by
      rw [card_sdiff_of_subset ts]
      omega
    obtain ⟨V,vc,w⟩ := ih (Subset.trans sdiff_subset sub) e
    refine ⟨V ∪ (C \ (A ∪ B)),?_,?_⟩
    · have h := card_union_le V (C \ (A ∪ B))
      rw [Nat.succ_mul]
      omega
    intro z hz
    by_cases h : z ∈ T
    · refine ⟨C,hc,?_,fun a => disjoint_left.mp d (tz h) a⟩
      intro y hy
      by_cases inside : y ∈ A ∪ B
      · exact mem_union_left _ inside
      exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hy,inside⟩))
    obtain ⟨R,hr,sr,no⟩ := w z (mem_sdiff.mpr ⟨hz,h⟩)
    exact ⟨R,hr,Subset.trans sr (union_subset_union (fun _ hw => hw) subset_union_left),no⟩

public theorem Start.center (s : Start τ F) : ∃ A B, Center τ F A B := by
  obtain ⟨A,ha,B,hb,least⟩ := s.minimum
  let m := (A ∩ B).card
  have sm : m ≤ (4*τ+1) := by
    obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (show τ ≤ A.card by rw [s.size A ha]; omega)
    obtain ⟨R,hr,d⟩ := s.free S hc.le
    have t := card_avoids hs d
    have l := least A ha R hr
    rw [s.size A ha,hc] at t
    change (A ∩ B).card ≤ (4*τ+1)
    omega
  have need : ∀ q : ℕ, m ≤ τ*q → (15*τ+1) + m ≤ (10*τ+2) + q*((4*τ+1)-m) := by
    intro q slots
    obtain ⟨V,hv,cover⟩ := s.shrink ha hb (show (A ∩ B).card=m from rfl)
      least q (fun _ hu => hu) slots
    have large : (15*τ+1) ≤ (A ∪ B ∪ V).card := by
      by_contra fail
      obtain ⟨z,za,hz⟩ := s.rule (A ∪ B ∪ V) (by omega) A ha
        (Subset.trans subset_union_left subset_union_left)
      have zb := hz B hb (Subset.trans subset_union_right subset_union_left)
      obtain ⟨R,hr,sr,out⟩ := cover z (mem_inter.mpr ⟨za,zb⟩)
      exact out (hz R hr sr)
    have t := card_union_add_card_inter A B
    rw [s.size A ha,s.size B hb] at t
    have l := card_union_le (A ∪ B) V
    change (A ∪ B).card + m = _ at t
    omega
  have low : (τ+1) ≤ m := s.low ha hb
  refine ⟨A,B,ha,hb,?_⟩
  change m=(τ+1)
  have h₂ := need 2
  have h₃ := need 3
  have h₄ := need 4
  have h₅ := need 5
  omega

#print axioms Start.pair
#print axioms union_three
#print axioms Start.triple
#print axioms Start.low
#print axioms card_avoids
#print axioms Start.shadow
#print axioms Start.minimum
#print axioms Start.shrink
#print axioms Start.center

end Nano.Pivots
