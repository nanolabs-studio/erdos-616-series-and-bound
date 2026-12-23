module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Nano.R46
open Finset
variable {α ι : Type} [DecidableEq α] {I : Finset ι}
    {X Y : ι → Finset α} {U T : Finset α}

public def freq (I : Finset ι) (X : ι → Finset α) (z : α) : ℕ :=
  (I.filter fun i => z ∈ X i).card

public theorem freq_sum (I : Finset ι) (X : ι → Finset α) (z : α) :
    freq I X z = ∑ i ∈ I, (if z ∈ X i then 1 else 0 : ℕ) := by
  rw [← sum_filter]
  simp [freq]

public theorem freq_le (I : Finset ι) (X : ι → Finset α) (z : α) :
    freq I X z ≤ I.card := card_filter_le _ _

public theorem count_inter (A B : Finset α) :
    (A ∩ B).card = ∑ z ∈ A, (if z ∈ B then 1 else 0 : ℕ) := by
  rw [← sum_filter, show A.filter (· ∈ B) = A ∩ B by ext; simp]
  simp

public theorem count_points (I : Finset ι) (X : ι → Finset α) (U : Finset α) :
    ∑ i ∈ I, (U ∩ X i).card = ∑ z ∈ U, freq I X z := by
  simp_rw [freq_sum, count_inter]
  exact sum_comm

public theorem count_all (hs : ∀ i ∈ I, X i ⊆ U) :
    ∑ z ∈ U, freq I X z = ∑ i ∈ I, (X i).card := by
  rw [← count_points]
  apply sum_congr rfl
  intro i hi
  rw [inter_eq_right.mpr (hs i hi)]

public theorem freq_const {d : ℕ} (hs : ∀ i ∈ I, X i ⊆ U)
    (hc : ∀ i ∈ I, (X i).card = d) :
    ∑ z ∈ U, freq I X z = I.card * d := by
  rw [count_all hs,sum_const_nat hc]

public theorem weighted_count (hs : ∀ i ∈ I, X i ⊆ U) (f : α → ℕ) :
    ∑ i ∈ I, ∑ z ∈ X i, f z = ∑ z ∈ U, freq I X z * f z := by
  simp_rw [freq_sum,sum_mul]
  rw [sum_comm (s := U)]
  apply sum_congr rfl
  intro i hi
  have he : U.filter (· ∈ X i) = X i := by
    ext z
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun h => hs i hi h
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,he]

public theorem pairs_sum (hs : ∀ i ∈ I, X i ⊆ U) (Y : ι → Finset α) :
    (∑ i ∈ I, ∑ j ∈ I, (X i ∩ Y j).card) =
      ∑ z ∈ U, freq I X z * freq I Y z := by
  simp_rw [count_points]
  exact weighted_count hs (freq I Y)

public theorem exact_each {δ : Type} {S : Finset δ} {f g : δ → ℕ}
    (h : ∀ z ∈ S, f z ≤ g z) (e : ∑ z ∈ S, f z = ∑ z ∈ S, g z) :
    ∀ z ∈ S, f z = g z := by
  intro z hz
  exact (h z hz).eq_of_not_lt fun hh =>
    (ne_of_lt (sum_lt_sum h ⟨z,hz,hh⟩)) e

#print axioms freq_sum
#print axioms freq_le
#print axioms count_inter
#print axioms count_points
#print axioms count_all
#print axioms freq_const
#print axioms weighted_count
#print axioms pairs_sum
#print axioms exact_each

end Nano.R46
