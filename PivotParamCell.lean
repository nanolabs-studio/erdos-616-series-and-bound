module

public import PivotParamSix
import all PivotParamSix
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Image

/-! A set of teams represented by disjoint cells and membership masks. -/
namespace Nano.Pivots
open Finset
variable {τ : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {m n j k : ℕ} {w y b labels : List ℕ}
    {L : List (Finset α)}

public def totalSet {α : Type} [DecidableEq α] : List (Finset α) → Finset α
  | [] => ∅
  | U::q => U ∪ totalSet q

public def separate {α : Type} [DecidableEq α] : List (Finset α) → Prop
  | [] => True
  | U::q => Disjoint U (totalSet q) ∧ separate q

public def mark {α : Type} [DecidableEq α] : List (Finset α) → ℕ → Finset α
  | [], _ => ∅
  | U::q, a => (if a.testBit 0 then U else ∅) ∪ mark q (a >>> 1)

public def weight : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x::q, a => (if a.testBit 0 then x else 0) + weight q (a >>> 1)

public def loads {α : Type} (L : List (Finset α)) : List ℕ := L.map Finset.card

public def cuts {α : Type} [DecidableEq α] (L : List (Finset α)) (R : Finset α) : List ℕ :=
  L.map (fun x => (x ∩ R).card)

public def NodeP {α : Type} [DecidableEq α] (F : Finset (Finset α))
    (w labels : List ℕ) : Prop :=
  ∃ L : List (Finset α), separate L ∧ loads L=w ∧ ∀ a ∈ labels, mark L a ∈ F

public theorem mark_inside (L : List (Finset α)) (m : ℕ) : mark L m ⊆ totalSet L := by
  induction L generalizing m with
  | nil => simp [mark,totalSet]
  | cons u q ih =>
    rw [mark,totalSet]
    apply union_subset_union _ (ih _)
    split <;> simp

public theorem mark_and (p : separate L) (m n : ℕ) :
    mark L m ∩ mark L n = mark L (m &&& n) := by
  induction L generalizing m n with
  | nil => simp [mark]
  | cons u q ih =>
    obtain ⟨ds,hq⟩ := (show Disjoint u (totalSet q) ∧ separate q from p)
    have d1 := Disjoint.mono_right (mark_inside q (n >>> 1)) ds
    have d2 := Disjoint.mono_right (mark_inside q (m >>> 1)) ds
    rw [mark,mark,mark,Nat.testBit_and,Nat.shiftRight_and_distrib,← ih hq]
    cases em : m.testBit 0 <;> cases en : n.testBit 0 <;>
      simp only [Bool.and_false,Bool.and_true,ite_false,ite_true,Bool.false_eq_true,
        empty_union,union_inter_distrib_right,inter_union_distrib_left,inter_self,
        disjoint_iff_inter_eq_empty.mp d1,disjoint_iff_inter_eq_empty.mp d2.symm,union_empty]

public theorem mark_size (p : separate L) (m : ℕ) :
    (mark L m).card=weight (loads L) m := by
  induction L generalizing m with
  | nil => rfl
  | cons u q ih =>
    obtain ⟨ds,hq⟩ := (show Disjoint u (totalSet q) ∧ separate q from p)
    have d := Disjoint.mono_right (mark_inside q (m >>> 1)) ds
    rw [mark,show loads (u::q)=u.card::loads q from rfl,weight]
    split <;> simp [card_union_of_disjoint d,ih hq]

public theorem mark_trace (p : separate L) (R : Finset α) (m : ℕ) :
    (mark L m ∩ R).card=weight (cuts L R) m := by
  induction L generalizing m with
  | nil => simp [mark,cuts,weight]
  | cons u q ih =>
    obtain ⟨ds,hq⟩ := (show Disjoint u (totalSet q) ∧ separate q from p)
    have d := Disjoint.mono_right (mark_inside q (m >>> 1)) ds
    have d' : Disjoint (u ∩ R) (mark q (m >>> 1) ∩ R) :=
      Disjoint.mono inter_subset_left inter_subset_left d
    rw [mark,show cuts (u::q) R=(u ∩ R).card::cuts q R from rfl,weight]
    split <;> simp [union_inter_distrib_right,card_union_of_disjoint d',ih hq]

public theorem total_trace (p : separate L) (R : Finset α) :
    (totalSet L ∩ R).card=(cuts L R).sum := by
  induction L with
  | nil => simp [totalSet,cuts]
  | cons u q ih =>
    obtain ⟨ds,hq⟩ := (show Disjoint u (totalSet q) ∧ separate q from p)
    have d : Disjoint (u ∩ R) (totalSet q ∩ R) :=
      Disjoint.mono inter_subset_left inter_subset_left ds
    rw [totalSet,union_inter_distrib_right,card_union_of_disjoint d,ih hq]
    rfl

public def fits : List ℕ → List ℕ → Bool
  | [], [] => true
  | x::p, z::q => decide (z ≤ x) && fits p q
  | _, _ => false

public def lessCells (w b : List ℕ) := List.zipWith Nat.sub w b

public theorem fits_trace (p : separate L) (ds : Disjoint U R) :
    fits (lessCells (loads L) (cuts L U)) (cuts L R) = true := by
  induction L with
  | nil => rfl
  | cons a q ih =>
    have t : Disjoint (a ∩ U) (a ∩ R) :=
      Disjoint.mono inter_subset_right inter_subset_right ds
    have e := card_le_card (union_subset (inter_subset_left : a ∩ U ⊆ a)
      (inter_subset_left : a ∩ R ⊆ a))
    rw [card_union_of_disjoint t] at e
    change (decide ((a ∩ R).card ≤ a.card - (a ∩ U).card) &&
       fits (lessCells (loads q) (cuts q U)) (cuts q R))=true
    rw [ih (show Disjoint a (totalSet q) ∧ separate q from p).2]
    simp
    omega

public theorem mark_compare (p : fits w y=true) (m : ℕ) : weight y m ≤ weight w m := by
  induction w generalizing y m with
  | nil =>
    cases y with
    | nil => exact le_rfl
    | cons => contradiction
  | cons a q ih =>
    cases y with
    | nil => contradiction
    | cons v r =>
      simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at p
      rw [weight,weight]
      apply Nat.add_le_add _ (ih p.2 _)
      split <;> simp [p.1]

public theorem trace_take (p : separate L) (ok : fits (loads L) b=true) :
    ∃ U, U ⊆ totalSet L ∧ cuts L U=b ∧ U.card=b.sum := by
  induction L generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨∅,empty_subset _,rfl,rfl⟩
    | cons => contradiction
  | cons a q ih =>
    obtain ⟨dis,hq⟩ := (show Disjoint a (totalSet q) ∧ separate q from p)
    cases b with
    | nil => contradiction
    | cons v r =>
      rw [show loads (a::q)=a.card::loads q from rfl] at ok
      simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨V,sub,size⟩ := exists_subset_card_eq ok.1
      obtain ⟨U,inside,t,sz⟩ := ih hq ok.2
      have d := Disjoint.mono_right inside dis
      have agree : cuts q (V ∪ U)=cuts q U := by
        apply List.map_congr_left
        intro s hs
        have small : s ⊆ totalSet q := by
          clear t sz inside dis d hq ih p ok
          induction q with
          | nil => contradiction
          | cons z rest hr =>
            rw [totalSet]
            rcases List.mem_cons.mp hs with eq|hin
            · exact eq ▸ subset_union_left
            exact Subset.trans (hr hin) subset_union_right
        have h := Disjoint.mono small sub dis.symm
        rw [inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp h,empty_union]
      refine ⟨V ∪ U,union_subset_union sub inside,?_,?_⟩
      · change (a ∩ (V ∪ U)).card::cuts q (V ∪ U) = v::r
        rw [inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp d,union_empty,
          inter_eq_right.mpr sub,size,agree,t]
      rw [card_union_of_disjoint (Disjoint.mono_left sub d),size,sz,List.sum_cons]

public structure ExtensionP {α : Type} [DecidableEq α] (F : Finset (Finset α))
    (w labels y : List ℕ) (L : List (Finset α)) (R : Finset α) : Prop where
  sep : separate L
  sizes : loads L=w
  meet : cuts L R=y
  old : ∀ a ∈ labels, mark L a ∈ F
  fresh : R ∈ F
  different : ∀ a ∈ labels, mark L a ≠ R

public theorem NodeP.respond (p : NodeP F w labels) (h : Geometry τ F) (b : List ℕ)
    (ok : fits w b=true) (amt : b.sum ≤ τ) (all : ∀ a ∈ labels, 0 < weight b a) :
    ∃ y L R, fits (lessCells w b) y=true ∧ y.sum ≤ (5*τ+1) ∧ ExtensionP F w labels y L R := by
  obtain ⟨L,sep,rfl,old⟩ := p
  obtain ⟨U,_,k,sz⟩ := trace_take sep ok
  obtain ⟨R,hr,dis⟩ := h.free U (by omega)
  refine ⟨cuts L R,L,R,by rw [← k];exact fits_trace sep dis,?_,sep,rfl,rfl,old,hr,?_⟩
  · rw [← total_trace sep R]
    exact (card_le_card inter_subset_right).trans (h.size R hr).le
  intro a ha e
  have t := mark_trace sep U a
  rw [e,disjoint_iff_inter_eq_empty.mp dis.symm,card_empty,k] at t
  have := all a ha
  omega

public theorem ExtensionP.new_size (t : ExtensionP F w labels y L R) (h : Geometry τ F)
    (s : Start τ F) (crit : Critical τ F)
    (l : m ∈ labels) : (τ+1) ≤ weight y m ∧ weight y m ≤ (2*τ) := by
  rw [← t.meet,← mark_trace t.sep]
  exact ⟨h.low _ (t.old m l) R t.fresh,s.cap crit (t.old m l) t.fresh (t.different m l)⟩

#print axioms mark_inside
#print axioms mark_and
#print axioms mark_size
#print axioms mark_trace
#print axioms total_trace
#print axioms fits_trace
#print axioms mark_compare
#print axioms trace_take
#print axioms NodeP.respond
#print axioms ExtensionP.new_size

end Nano.Pivots
