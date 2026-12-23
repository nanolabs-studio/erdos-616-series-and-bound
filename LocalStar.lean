module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Local transversal problem. Conditional counting on a star: the analytic
reduction to a star and the finite searches are not assumptions hidden in the code.
Each bucket may contain the union of the traces of all choices at one pivot. -/
namespace Nano.Star
open Finset
variable {α ι : Type} [DecidableEq α] {I : Finset ι}
    {U H V : Finset α} {F : ι → Finset α} {x t : ℕ}

public theorem off_sum
    (hs : ∀ i ∈ I, F i ⊆ U)
    (hd : (I : Set ι).PairwiseDisjoint (fun i => F i \ H)) :
    ∑ i ∈ I, (F i \ H).card ≤ (U \ H).card := by
  rw [← card_biUnion hd]
  apply card_le_card
  intro z hz
  obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hz
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hu
  exact mem_sdiff.mpr ⟨hs i hi h1,h2⟩

public theorem incidence_budget
    (hh : H ⊆ U) (hs : ∀ i ∈ I, F i ⊆ U)
    (hd : (I : Set ι).PairwiseDisjoint (fun i => F i \ H)) :
    (∑ i ∈ I, (F i).card) + H.card ≤ U.card + I.card * H.card := by
  have h : ∑ i ∈ I, (F i).card ≤ ∑ i ∈ I, ((F i \ H).card + H.card) :=
    sum_le_sum (fun i _ => card_le_card_sdiff_add_card)
  rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl)] at h
  have := off_sum hs hd
  have hc := card_sdiff_add_card_eq_card hh
  omega

public theorem common_bound (hx : 0 < x) (hi : I.card = x+1)
    (hu : U.card = x+t) (hh : H ⊆ U) (hs : ∀ i ∈ I, F i ⊆ U)
    (hd : (I : Set ι).PairwiseDisjoint (fun i => F i \ H))
    (hf : ∀ i ∈ I, t ≤ (F i).card) :
    t ≤ H.card + 1 := by
  have h := incidence_budget hh hs hd
  have h' : ∑ _i ∈ I, t ≤ ∑ i ∈ I, (F i).card := sum_le_sum hf
  rw [sum_const_nat (fun _ _ => rfl), hi] at h'
  rw [hi,hu] at h
  by_contra! hbad
  have hmul := Nat.mul_lt_mul_of_pos_left hbad hx
  nlinarith

public theorem off_at_least_one (ht : t = H.card + 1)
    (hf : ∀ i ∈ I, t ≤ (F i).card) (i : ι) (hi : i ∈ I) :
    1 ≤ (F i \ H).card := by
  have h := hf i hi
  have h' : (F i).card ≤ (F i \ H).card + H.card := card_le_card_sdiff_add_card
  omega

public theorem off_single (hi : I.card = x+1) (hu : U.card = x+t)
    (hh : H ⊆ U) (hs : ∀ i ∈ I, F i ⊆ U)
    (hd : (I : Set ι).PairwiseDisjoint (fun i => F i \ H))
    (hf : ∀ i ∈ I, t ≤ (F i).card) (ht : t = H.card + 1)
    (i : ι) (h : i ∈ I) :
    (F i \ H).card = 1 := by
  have hp := off_at_least_one ht hf
  have hv := hp i h
  by_contra hbad
  have hlt : ∑ _i ∈ I, (1:ℕ) < ∑ j ∈ I, (F j \ H).card := by
    exact sum_lt_sum hp ⟨i,h,by omega⟩
  have hle := off_sum hs hd
  rw [sum_const_nat (fun _ _ => rfl), mul_one, hi] at hlt
  have := card_sdiff_add_card_eq_card hh
  omega

public theorem exact_trace (hi : I.card = x+1) (hu : U.card = x+t)
    (hh : H ⊆ U) (hs : ∀ i ∈ I, F i ⊆ U)
    (hd : (I : Set ι).PairwiseDisjoint (fun i => F i \ H))
    (hf : ∀ i ∈ I, t ≤ (F i).card) (ht : t = H.card + 1)
    (i : ι) (h : i ∈ I) :
    H ⊆ F i ∧ (F i).card = t := by
  have ha := off_single hi hu hh hs hd hf ht i h
  have hb := card_sdiff_add_card_inter (F i) H
  have hc := hf i h
  have he : F i ∩ H = H := by
    apply eq_of_subset_of_card_le inter_subset_right
    omega
  rw [he] at hb
  exact ⟨fun z hz => (mem_inter.mp (show z ∈ F i ∩ H from he.symm ▸ hz)).1, by omega⟩

public theorem unique_choice (hi : I.card = x+1) (hu : U.card = x+t)
    (hh : H ⊆ U) (hs : ∀ i ∈ I, F i ⊆ U)
    (hd : (I : Set ι).PairwiseDisjoint (fun i => F i \ H))
    (hf : ∀ i ∈ I, t ≤ (F i).card) (ht : t = H.card + 1)
    (i : ι) (h : i ∈ I) (hv : V ⊆ F i) (hsize : t ≤ V.card) :
    V = F i := by
  exact eq_of_subset_of_card_le hv ((exact_trace hi hu hh hs hd hf ht i h).2.le.trans hsize)

public theorem all_points (hi : I.card = x+1) (hu : U.card = x+t)
    (hh : H ⊆ U) (hs : ∀ i ∈ I, F i ⊆ U)
    (hd : (I : Set ι).PairwiseDisjoint (fun i => F i \ H))
    (hf : ∀ i ∈ I, t ≤ (F i).card) (ht : t = H.card + 1) :
    I.biUnion (fun i => F i \ H) = U \ H := by
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨i,h,hz'⟩ := mem_biUnion.mp hz
    obtain ⟨hu',hh'⟩ := mem_sdiff.mp hz'
    exact mem_sdiff.mpr ⟨hs i h hu',hh'⟩
  rw [card_biUnion hd,sum_const_nat (off_single hi hu hh hs hd hf ht),mul_one]
  have := card_sdiff_add_card_eq_card hh
  omega

#print axioms off_sum
#print axioms incidence_budget
#print axioms common_bound
#print axioms off_at_least_one
#print axioms off_single
#print axioms exact_trace
#print axioms unique_choice
#print axioms all_points

end Nano.Star
