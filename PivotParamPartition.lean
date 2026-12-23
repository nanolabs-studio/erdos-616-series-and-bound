module

public import PivotParamCell
import all PivotParamCell
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Image

/-! Refining disjoint cells without retaining empty cells. -/
namespace Nano.Pivots
open Finset
variable {τ : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {m n j k : ℕ} {w y b labels : List ℕ}
    {L : List (Finset α)}

public def consRegion {α : Type} [DecidableEq α] (U : Finset α) (q : List (Finset α)) :=
  if U=∅ then q else U::q

public def consCount (x : ℕ) (q : List ℕ) := if x=0 then q else x::q

public def consMask (x : ℕ) (bit : Bool) (a : ℕ) : ℕ :=
  if x=0 then a else 2*a + bit.toNat

public theorem cons_total (U : Finset α) (L : List (Finset α)) :
    totalSet (consRegion U L) = U ∪ totalSet L := by
  by_cases e : U=∅ <;> simp [e,consRegion,totalSet]

public theorem cons_load (U : Finset α) (L : List (Finset α)) :
    loads (consRegion U L) = consCount U.card (loads L) := by
  by_cases e : U=∅ <;> simp [e,consRegion,consCount,loads]

public theorem cons_sep (p : separate L) (d : Disjoint U (totalSet L)) :
    separate (consRegion U L) := by
  unfold consRegion
  split
  · exact p
  exact ⟨d,p⟩

public theorem cons_mark (U : Finset α) (L : List (Finset α)) (bit : Bool) (m : ℕ) :
    mark (consRegion U L) (consMask U.card bit m) =
    (if bit then U else ∅) ∪ mark L m := by
  by_cases e : U=∅
  · simp [e,consRegion,consMask]
  rw [consRegion,ite_eq_right e,consMask,ite_eq_right (mt card_eq_zero.mp e),mark]
  have low : (2*m+bit.toNat).testBit 0=bit := by
    rw [Nat.testBit_zero]
    cases bit <;> simp
  have high : (2*m+bit.toNat) >>> 1 = m := by
    rw [Nat.shiftRight_eq_div_pow]
    cases bit <;> simp; omega
  rw [low,high]

public def parts {α : Type} [DecidableEq α] (R : Finset α) :
    List (Finset α) → List (Finset α)
  | [] => []
  | U::q => consRegion (U \ R) (consRegion (U ∩ R) (parts R q))

public def partLoads : List ℕ → List ℕ → List ℕ
  | x::q, v::r => consCount (x-v) (consCount v (partLoads q r))
  | _, _ => []

public def partMask (fresh : Bool) : List ℕ → List ℕ → ℕ → ℕ
  | x::q, v::r, a => consMask (x-v) (!fresh && a.testBit 0)
      (consMask v (fresh || a.testBit 0) (partMask fresh q r (a >>> 1)))
  | _, _, _ => 0

public theorem parts_total (R : Finset α) (L : List (Finset α)) :
    totalSet (parts R L) = totalSet L := by
  induction L with
  | nil => rfl
  | cons u q ih =>
    rw [parts,cons_total,cons_total,ih,← union_assoc,sdiff_union_inter,totalSet]

public theorem parts_sep (R : Finset α) (p : separate L) : separate (parts R L) := by
  induction L with
  | nil => exact trivial
  | cons u q ih =>
    obtain ⟨d,t⟩ := (show Disjoint u (totalSet q) ∧ separate q from p)
    apply cons_sep (cons_sep (ih t) (by rw [parts_total];exact Disjoint.mono_left inter_subset_left d))
    rw [cons_total,parts_total]
    apply disjoint_union_right.mpr
    exact ⟨disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_inter.mp b).2,
         Disjoint.mono_left sdiff_subset d⟩

public theorem parts_load (R : Finset α) (L : List (Finset α)) :
    loads (parts R L) = partLoads (loads L) (cuts L R) := by
  induction L with
  | nil => rfl
  | cons u q ih =>
    have size : (u \ R).card=u.card-(u ∩ R).card := by
      have := card_sdiff_add_card_inter u R
      omega
    rw [parts,cons_load,cons_load,size,ih]
    rfl

public theorem parts_old (R : Finset α) (L : List (Finset α)) (m : ℕ) :
    mark (parts R L) (partMask false (loads L) (cuts L R) m) = mark L m := by
  induction L generalizing m with
  | nil => rfl
  | cons u q ih =>
    have size : (u \ R).card=u.card-(u ∩ R).card := by
      have := card_sdiff_add_card_inter u R
      omega
    rw [parts,show loads (u::q)=u.card::loads q from rfl,
      show cuts (u::q) R=(u ∩ R).card::cuts q R from rfl,partMask,← size,
      cons_mark,cons_mark,ih,mark]
    cases m.testBit 0 <;> simp [← union_assoc]

public theorem parts_fresh (R : Finset α) (L : List (Finset α)) (m : ℕ) :
    mark (parts R L) (partMask true (loads L) (cuts L R) m) = totalSet L ∩ R := by
  induction L generalizing m with
  | nil => simp [parts,mark,totalSet]
  | cons u q ih =>
    have size : (u \ R).card=u.card-(u ∩ R).card := by
      have := card_sdiff_add_card_inter u R
      omega
    rw [parts,show loads (u::q)=u.card::loads q from rfl,
      show cuts (u::q) R=(u ∩ R).card::cuts q R from rfl,partMask,← size,
      cons_mark,cons_mark,ih,totalSet,union_inter_distrib_right]
    simp

public def nextLoads (τ : ℕ) (w y : List ℕ) : List ℕ :=
  consCount ((5*τ+1)-y.sum) (partLoads w y)

public def nextLabels (τ : ℕ) (w labels y : List ℕ) : List ℕ :=
  consMask ((5*τ+1)-y.sum) true (partMask true w y 0) ::
    labels.map (fun m => consMask ((5*τ+1)-y.sum) false (partMask false w y m))

public def newPieces {α : Type} [DecidableEq α] (L : List (Finset α)) (R : Finset α) :=
  consRegion (R \ totalSet L) (parts R L)

public def oldMask (τ : ℕ) (w y : List ℕ) (m : ℕ) : ℕ :=
  consMask ((5*τ+1)-y.sum) false (partMask false w y m)

public def freshMask (τ : ℕ) (w y : List ℕ) : ℕ :=
  consMask ((5*τ+1)-y.sum) true (partMask true w y 0)

public theorem newPieces_law (p : separate L) (a : loads L=w) (d : cuts L R=y) (r : R.card=(5*τ+1)) :
    separate (newPieces L R) ∧ loads (newPieces L R)=nextLoads τ w y ∧
    mark (newPieces L R) (freshMask τ w y)=R ∧
    ∀ m, mark (newPieces L R) (oldMask τ w y m)=mark L m := by
  let U := R \ totalSet L
  have ds : Disjoint U (totalSet (parts R L)) := by
    rw [parts_total]
    exact disjoint_left.mpr fun _ e => (mem_sdiff.mp e).2
  have sz : U.card=(5*τ+1)-y.sum := by
    have e := card_sdiff_add_card_inter R (totalSet L)
    rw [inter_comm R (totalSet L),total_trace p,d,r] at e
    unfold U
    omega
  unfold newPieces
  refine ⟨cons_sep (parts_sep R p) ds,?_,?_,?_⟩
  · rw [cons_load,sz,parts_load,a,d,nextLoads]
  · rw [freshMask,← sz,cons_mark,← a,← d,parts_fresh,inter_comm (totalSet L) R]
    simp
  intro m
  rw [oldMask,← sz,cons_mark,← a,← d,parts_old]
  simp

public theorem ExtensionP.advance (t : ExtensionP F w labels y L R) (h : Geometry τ F) :
    NodeP F (nextLoads τ w y) (nextLabels τ w labels y) := by
  obtain ⟨sep,sz,fr,old⟩ := newPieces_law t.sep t.sizes t.meet (h.size R t.fresh)
  refine ⟨newPieces L R,sep,sz,?_⟩
  intro a ha
  change a ∈ freshMask τ w y :: labels.map (oldMask τ w y) at ha
  rcases List.mem_cons.mp ha with e|e
  · rw [e,fr]
    exact t.fresh
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp e
  rw [old]
  exact t.old m hm

#print axioms cons_total
#print axioms cons_load
#print axioms cons_sep
#print axioms cons_mark
#print axioms parts_total
#print axioms parts_sep
#print axioms parts_load
#print axioms parts_old
#print axioms parts_fresh
#print axioms newPieces_law
#print axioms ExtensionP.advance

end Nano.Pivots
