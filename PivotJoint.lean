module

public import PivotCross
import all PivotCross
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

public theorem Fan.pool_in (f : Fan τ F A B E) (g : Fan τ F A B L)
    (h : Geometry τ F) (u : Bound τ F) : pool A B E ⊆ pool A B L := by
  intro z hz
  obtain ⟨i,hi,_,_,_,hz'⟩ := (f.repeat_iff h).mp (mem_inter.mp hz).2
  exact g.include_arm h u (f.arm i hi) (mem_inter.mpr ⟨pool_left A B E hz,(mem_inter.mp hz').1⟩)

public theorem Fan.same (f : Fan τ F A B E) (g : Fan τ F A B L)
    (h : Geometry τ F) (u : Bound τ F) : core A B E = core A B L := by
  have eq := Subset.antisymm (f.pool_in g h u) (g.pool_in f h u)
  rw [core,core,eq]

public theorem core_keep (A B : Finset α) (E : α → Finset α) :
    A ∩ B ⊆ core A B E := subset_union_left

public theorem core_part (A B R : Finset α) (E : α → Finset α) :
    (core A B E ∩ R).card = (A ∩ B ∩ R).card + (pool A B E ∩ R).card := by
  rw [core,union_inter_distrib_right]
  apply card_union_of_disjoint
  refine disjoint_left.mpr fun x hx hp => ?_
  exact (mem_sdiff.mp (pool_left A B E (mem_inter.mp hp).1)).2
    (mem_inter.mp (mem_inter.mp hx).1).2

public theorem divide_pool (A B : Finset α) (E : α → Finset α) :
    repeated A B E = pool A B E ∪ pool B A E ∧ Disjoint (pool A B E) (pool B A E) := by
  constructor
  · rw [pool,pool,←repeated_flip A B E]
    ext x
    simp only [mem_union,mem_inter]
    constructor
    · intro hx
      rcases mem_union.mp (repeated_inside A B E hx) with ha|hb
      · exact Or.inl ⟨(mem_sdiff.mp ha).1,hx⟩
      exact Or.inr ⟨(mem_sdiff.mp hb).1,hx⟩
    tauto
  exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp (pool_left A B E a)).2 (mem_inter.mp b).1

public theorem Fan.both (f : Fan τ F A B E) (g : Fan τ F B A L)
    (h : Geometry τ F) (u : Bound τ F) (hr : R ∈ F) :
    (τ+1) + 2 * (A ∩ B ∩ R).card ≤ (core A B E ∩ R).card + (core B A L ∩ R).card := by
  have eq := f.flip.same g h u
  rw [←eq,core_part,core_part,inter_comm B A]
  have z := f.hit_full h u hr
  obtain ⟨p,d⟩ := divide_pool A B E
  rw [p,card_parts d,inter_comm R (pool A B E),inter_comm R (pool B A E)] at z
  omega

public theorem Fan.half_hit (f : Fan τ F A B E) (g : Fan τ F B A L)
    (h : Geometry τ F) (u : Bound τ F) (a : Center τ F A R) :
    2 * (core A B E ∩ B ∩ R).card ≤ (core B A L ∩ R).card := by
  have v := f.both g h u a.right
  have sub : core A B E ∩ R ⊆ A ∩ R := inter_subset_inter (core_left A B E) (fun _ z => z)
  have size := card_le_card sub
  rw [a.card] at size
  have eq : core A B E ∩ B = A ∩ B := by
    refine Subset.antisymm (inter_subset_inter (core_left A B E) (fun _ z => z)) ?_
    exact fun _ hz => mem_inter.mpr ⟨core_keep A B E hz,(mem_inter.mp hz).2⟩
  rw [eq]
  omega

public theorem outside_pool (A B : Finset α) (E : α → Finset α) :
    (core B A E) \ A ⊆ pool B A E := by
  intro z hz
  obtain ⟨hc,ha⟩ := mem_sdiff.mp hz
  exact (mem_union.mp hc).resolve_left (fun h => ha (mem_inter.mp h).2)

#print axioms Fan.pool_in
#print axioms Fan.same
#print axioms core_keep
#print axioms core_part
#print axioms divide_pool
#print axioms Fan.both
#print axioms Fan.half_hit
#print axioms outside_pool

end Nano.Pivots
