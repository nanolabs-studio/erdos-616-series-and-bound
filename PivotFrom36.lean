module

public import PivotWalk
import all PivotWalk
public import PivotFourRows
import all PivotFourRows
public import PivotOrbitFour
import all PivotOrbitFour
public import PivotFinite
import all PivotFinite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Image

namespace Nano.Pivots
open Finset
variable {τ : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V W : Finset α} {i j p q x z : α} {E L : α → Finset α}

public theorem build_orbit_four (s : Start τ F) (crit : Critical τ F) (ht : 5 ≤ τ) :
    ∃ S : Finset (Finset α), ∃ K O L M m, OrbitS τ S K O L M m ∧
        ∀ x ∈ K, ∀ B ∈ S, x ∉ B → 4 ≤ mass S (M B) (pin x) := by
  classical
  have h := s.geometry crit
  have u : Bound τ F := s.reduced crit (s.both_missing crit ht)
  have ex := s.center
  obtain ⟨e,sel⟩ := h.selection
  obtain ⟨A,B,c,top⟩ := max_pool (e:=e) ex
  let m := (pool A B (e A B)).card
  let K := core A B (e A B)
  let S := F.filter fun X => Center τ F A X ∧ core A X (e A X) = K
  let O := F.biUnion id \ A
  let L (X : Finset α) := core X A (e X A)
  let M (X : Finset α) := jump (A ∩ X) (e A X)
  have cond : ∀ X ∈ S, Center τ F A X ∧ core A X (e A X) = K :=
    fun X hs => (mem_filter.mp hs).2
  have act : ∀ X ∈ S, Fan τ F A X (e A X) :=
    fun X hs => sel A X (cond X hs).1
  have rev : ∀ X ∈ S, Fan τ F X A (e X A) :=
    fun X hs => sel X A (cond X hs).1.flip
  have eq : ∀ X ∈ S, K ∩ X = A ∩ X := by
    intro X hx
    rw [←(cond X hx).2]
    exact Subset.antisymm (inter_subset_inter (core_left _ _ _) (fun _ z => z))
      (fun _ hz => mem_inter.mpr ⟨core_keep A X (e A X) hz,(mem_inter.mp hz).2⟩)
  have closed : ∀ X ∈ S, ∀ i ∈ A ∩ X, e A X i ∈ S := by
    intro X hx i hi
    have a := (act X hx).arm i hi
    have n := a.next h (cond X hx).1
    have ec := (act X hx).core_eq (sel _ _ n) h u a
    exact mem_filter.mpr ⟨a.edge,n,ec.symm.trans (cond X hx).2⟩
  have strong : ∀ x ∈ K, ∀ X ∈ S, x ∉ X → 4 ≤ mass S (M X) (pin x) := by
    intro x xk X hX xx
    rw [show M X = jump (A ∩ X) (e A X) from rfl,jump_freq (closed X hX)]
    apply (act X hX).four_rows s crit ht
    rw [←(cond X hX).2] at xk
    exact (mem_union.mp xk).resolve_left (fun v => xx (mem_inter.mp v).2)
  refine ⟨S,K,O,L,M,m,?_,strong⟩
  refine ⟨⟨B,mem_filter.mpr ⟨c.right,c,rfl⟩⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show K = core A B (e A B) from rfl,core_size,c.card]
  · exact disjoint_left.mpr fun x xk xo => (mem_sdiff.mp xo).2 (core_left A B (e A B) xk)
  · intro X hX x hx
    by_cases ha : x ∈ A
    · apply mem_union_left
      rw [←(cond X hX).2]
      exact core_keep A X (e A X) (mem_inter.mpr ⟨ha,hx⟩)
    exact mem_union_right _ (mem_sdiff.mpr
      ⟨mem_biUnion.mpr ⟨X,(cond X hX).1.right,hx⟩,ha⟩)
  · intro X hX
    rw [eq X hX,(cond X hX).1.card]
  · exact fun _ _ => core_left _ _ _
  · intro X hX
    rw [eq X hX,inter_comm]
    exact core_keep _ _ _
  · intro X hX
    have sub : O ∩ L X ⊆ L X \ A := fun _ hz => mem_sdiff.mpr
      ⟨(mem_inter.mp hz).2,(mem_sdiff.mp (mem_inter.mp hz).1).2⟩
    exact (card_le_card sub).trans
      ((card_le_card (outside_pool A X (e X A))).trans (top X A (cond X hX).1.flip))
  · intro X hX
    exact (jump_sum (closed X hX)).trans (cond X hX).1.card
  · intro x xk X hX xx
    rw [show M X = jump (A ∩ X) (e A X) from rfl,jump_freq (closed X hX)]
    exact (act X hX).one_row (mem_inter.mpr ⟨core_left A B (e A B) xk,xx⟩)
  · exact fun x hx X hX xx => le_trans (by decide : 3 ≤ 4) (strong x hx X hX xx)
  · intro X hX
    rw [←(cond X hX).2]
    simp only [M,jump_freq (closed X hX)]
    exact pool_moment (act X hX) h u
  · intro x xo X hX xx
    rw [show M X = jump (A ∩ X) (e A X) from rfl,jump_freq (closed X hX)]
    exact (act X hX).sparse_row h (mem_sdiff.mp xo).2 xx
  · intro X hX R hR
    rw [←(cond X hX).2]
    exact (act X hX).half_hit (rev X hX) h u (cond R hR).1
  · intro X hX Y hY pos R hR
    obtain ⟨i,hi,ey⟩ := jump_some (I:=A ∩ X) (E:=e A X) (C:=Y) pos
    have a : Arm F A X i Y := ey ▸ (act X hX).arm i hi
    have b := a.flip.next h (cond X hX).1.flip
    have r := sel X Y b
    have s := sel Y X b.flip
    have xeq : L X = core X Y (e X Y) := (rev X hX).core_eq r h u a.flip
    have yeq : L Y = core Y X (e Y X) :=
      (rev Y hY).core_eq s h u (a.swap (cond X hX).1).flip
    rw [xeq,yeq]
    exact r.both s h u (cond R hR).1.right

variable {t : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {H : Set (Finset α)}

public theorem Start.impossible_from_7 (s : Start t F) (crit : Critical t F) (ht : 7 ≤ t) :
    False := by
  obtain ⟨_,_,_,_,_,_,a,b⟩ := build_orbit_four s crit (by omega)
  exact no_orbit_four ht a b

public theorem covers_from_7 (ht : 7 ≤ t) (rule : SeriesRule t H) : Covers H t := by
  by_contra fail
  obtain ⟨_,_,s,crit⟩ := finite_start (by omega) rule fail
  exact s.impossible_from_7 crit ht

/- Arbitrary populations and collections of finite sets, including infinite collections. -/
public theorem transversal_from_36 (t : ℕ) (ht : 7 ≤ t) (H : Set (Finset α))
    (uniform : ∀ A ∈ H, A.card = 5*t+1)
    (local_rule : ∀ U : Finset α, U.card ≤ 3*(5*t+1)-3 → ∀ A ∈ H, A ⊆ U →
        ∃ z ∈ A, ∀ B ∈ H, B ⊆ U → z ∈ B) :
    ∃ T : Finset α, T.card ≤ t ∧ ∀ A ∈ H, ∃ z ∈ T, z ∈ A := by
  have rule : SeriesRule t H := ⟨uniform,fun U h => local_rule U (by omega)⟩
  obtain ⟨T,sz,meet⟩ := covers_from_7 ht rule
  refine ⟨T,sz,?_⟩
  intro A ha
  obtain ⟨z,hz⟩ := meet A ha
  exact ⟨z,(mem_inter.mp hz).2,(mem_inter.mp hz).1⟩

#print axioms build_orbit_four
#print axioms Start.impossible_from_7
#print axioms covers_from_7
#print axioms transversal_from_36

end Nano.Pivots
