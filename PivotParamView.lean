module

public import PivotParamAffine
import all PivotParamAffine
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Image

/-! Reading every nonempty intersection from the labels and one new trace. -/
namespace Nano.Pivots
open Finset
variable {τ : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {m n j k : ℕ} {w y b labels : List ℕ}
    {L : List (Finset α)}

/-- A mask of earlier cells, the new edge, or the trace on some earlier cells. -/
public inductive ViewP where
  | old : ℕ → ViewP
  | latest : ViewP
  | trace : ℕ → ViewP

public def ViewP.both : ViewP → ViewP → ViewP
  | .old a, .old c => .old (a &&& c)
  | .old a, .latest => .trace a
  | .latest, .old a => .trace a
  | .latest, .latest => .latest
  | .latest, .trace a => .trace a
  | .trace a, .latest => .trace a
  | .old a, .trace c => .trace (a &&& c)
  | .trace a, .old c => .trace (a &&& c)
  | .trace a, .trace c => .trace (a &&& c)

public def ViewP.read (L : List (Finset α)) (R : Finset α) : ViewP → Finset α
  | .old a => mark L a
  | .latest => R
  | .trace a => mark L a ∩ R

public def ViewP.count (τ : ℕ) (w y : List ℕ) : ViewP → ℕ
  | .old a => weight w a
  | .latest => (5*τ+1)
  | .trace a => weight y a

public def ViewP.named (labels : List ℕ) : ViewP → Bool
  | .old a => labels.contains a
  | .latest => true
  | .trace _ => false

variable {a c d e g u : ViewP}

public theorem ViewP.read_both (p : separate L) (R : Finset α) (a c : ViewP) :
    (a.both c).read L R = a.read L R ∩ c.read L R := by
  cases a <;> cases c <;> simp only [both, read, ← mark_and p] <;>
    ext z <;> simp only [mem_inter] <;> tauto

public theorem ExtensionP.measure (t : ExtensionP F w labels y L R) (h : Geometry τ F) (a : ViewP) :
    a.count τ w y = (a.read L R).card := by
  cases a with
  | old v => exact (t.sizes ▸ mark_size t.sep v : (mark L v).card=weight w v).symm
  | latest => exact (h.size R t.fresh).symm
  | trace v => exact (t.meet ▸ mark_trace t.sep R v : (mark L v ∩ R).card=weight y v).symm

public theorem ExtensionP.member (t : ExtensionP F w labels y L R)
    (a : ViewP) (ha : a.named labels=true) : a.read L R ∈ F := by
  cases a with
  | old v => exact t.old v (by simpa [ViewP.named] using ha)
  | latest => exact t.fresh
  | trace => contradiction

public def ViewP.apart (P : Spec) (w : List Ray) : ViewP → ViewP → Bool
  | .latest, .old _ => true
  | .old _, .latest => true
  | .old a, .old c => (weigh w (a &&& c)).below P.rank
  | _, _ => false

public theorem ExtensionP.distinct {P : Spec} {z : ℕ} {w : List Ray}
    (t : ExtensionP F (values z w) labels y L R) (h : Geometry (P.t.val z) F)
    (ha : a.named labels=true) (hc : c.named labels=true) (ne : a.apart P w c = true) :
    a.read L R ≠ c.read L R := by
  cases a <;> cases c <;> simp only [ViewP.apart, ViewP.named, Bool.false_eq_true,
    List.contains_iff_mem] at ne ha hc
  · intro eq
    have sz := Ray.lt ne z
    rw [weigh_val,Spec.rank_val,← t.sizes, ← mark_size t.sep, ← mark_and t.sep] at sz
    change mark L _=mark L _ at eq
    rw [eq,inter_self,h.size _ (t.old _ hc)] at sz
    exact (lt_irrefl _ sz)
  · exact t.different _ ha
  exact (t.different _ hc).symm

#print axioms ViewP.read_both
#print axioms ExtensionP.measure
#print axioms ExtensionP.member
#print axioms ExtensionP.distinct

end Nano.Pivots
