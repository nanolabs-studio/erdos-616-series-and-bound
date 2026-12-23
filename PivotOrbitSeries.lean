module

public import PivotMassSeries
import all PivotMassSeries
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Image

namespace Nano.Pivots
open Finset

public structure OrbitS (t : ℕ) {α : Type} [DecidableEq α] (V : Finset (Finset α))
    (K U : Finset α) (L : Finset α → Finset α)
    (M : Finset α → Finset α → ℕ) (m : ℕ) : Prop where
  live : V.Nonempty
  size : K.card = (t+1)+m
  apart : Disjoint K U
  part : ∀ B ∈ V, B ⊆ K ∪ U
  num : ∀ B ∈ V, (K ∩ B).card = (t+1)
  sub : ∀ B ∈ V, L B ⊆ B
  keep : ∀ B ∈ V, K ∩ B ⊆ L B
  small : ∀ B ∈ V, (U ∩ L B).card ≤ m
  rows : ∀ B ∈ V, ∑ C ∈ V, M B C = (t+1)
  stick : ∀ x ∈ K, ∀ B ∈ V, x ∈ B → mass V (M B) (pin x) = 1
  enter : ∀ x ∈ K, ∀ B ∈ V, x ∉ B → 3 ≤ mass V (M B) (pin x)
  energy : ∀ B ∈ V,
      (∑ x ∈ K, if x ∈ B then 0 else mass V (M B) (pin x) * mass V (M B) (pin x)) +
      (t+1)*t ≤ (t+1)*t*t
  rare : ∀ x ∈ U, ∀ B ∈ V, x ∉ B → mass V (M B) (pin x) ≤ 1
  first : ∀ B ∈ V, ∀ R ∈ V, 2 * (K ∩ B ∩ R).card ≤ (L B ∩ R).card
  second : ∀ B ∈ V, ∀ C ∈ V, 0 < M B C → ∀ R ∈ V,
      (t+1) + 2 * (B ∩ C ∩ R).card ≤ (L B ∩ R).card + (L C ∩ R).card

variable {α : Type} [DecidableEq α]
    {V : Finset (Finset α)} {K U A B C D : Finset α}
    {L : Finset α → Finset α} {M : Finset α → Finset α → ℕ}
    {w : Finset α → ℕ} {m t : ℕ} {x : α}

public def balance (t : ℕ) {ι : Type} (V : Finset ι) (w : ι → ℕ) (M : ι → ι → ℕ) : Prop :=
  ∀ C ∈ V, ∑ B ∈ V, w B * M B C = (t+1) * w C

public theorem pin_small (x : α) (B : Finset α) : pin x B ≤ 1 := by
  unfold pin; split <;> decide

public theorem OrbitS.every (a : OrbitS t V K U L M m) (x : α) (b : B ∈ V) :
    mass V (M B) (pin x) ≤ (t+1) := by
  have cmp : mass V (M B) (pin x) ≤ mass V (M B) (fun _ => 1) :=
    mass_le fun i _ => pin_small x i
  rwa [mass_const,a.rows B b,mul_one] at cmp

public theorem OrbitS.in_bounds (a : OrbitS t V K U L M m)
    (bal : balance t V w M) (hx : x ∈ K) :
    3 * (∑ B ∈ V, w B) ≤ (t+3) * cover V w x ∧
    (2*t+1) * cover V w x ≤ (t+1) * (∑ B ∈ V, w B) := by
  have last : mass V w (fun B => mass V (M B) (pin x)) = (t+1) * cover V w x :=
    step_last bal (pin x)
  have dn : mass V w (fun _ => 3) ≤ mass V w
      (fun B => mass V (M B) (pin x) + 2 * pin x B) := by
    apply mass_le
    intro B b
    by_cases h : x ∈ B
    · rw [a.stick x hx B b h,show pin x B = 1 by simp [pin,h],mul_one]
    · exact le_trans (a.enter x hx B b h) (Nat.le_add_right _ _)
  have up : mass V w (fun B => mass V (M B) (pin x) + t * pin x B) ≤
      mass V w (fun _ => (t+1)) := by
    apply mass_le
    intro B b
    by_cases h : x ∈ B
    · rw [a.stick x hx B b h,show pin x B = 1 by simp [pin,h],mul_one]
      omega
    · rw [show pin x B = 0 by simp [pin,h],mul_zero,add_zero]
      exact a.every x b
  rw [mass_const,mass_add,mass_scale,last] at dn
  rw [mass_const,mass_add,mass_scale,last] at up
  change _ ≤ (t+1) * cover V w x + 2 * cover V w x at dn
  change (t+1) * cover V w x + t * cover V w x ≤ _ at up
  constructor <;> linarith

public theorem OrbitS.in_joint (a : OrbitS t V K U L M m)
    (w : Finset α → ℕ) (hx : x ∈ K) :
    shared V w M x = cover V w x := by
  apply mass_congr
  intro B b
  by_cases h : x ∈ B
  · have eq : (fun C : Finset α => pin x (B ∩ C)) = pin x := by
      ext C; simp [pin,h]
    change mass V (M B) (fun C => pin x (B ∩ C)) = _
    rw [eq,a.stick x hx B b h]
    simp [pin,h]
  · simp [mass,pin,h]

public theorem OrbitS.out_entry (a : OrbitS t V K U L M m)
    (bal : balance t V w M) (hx : x ∈ U) :
    (t+2) * cover V w x ≤ (∑ B ∈ V, w B) + shared V w M x := by
  have e : mass V w (fun B => mass V (M B) (pin x) + pin x B) ≤
      mass V w (fun B => 1 + mass V (M B) (fun C => pin x (B ∩ C))) := by
    apply mass_le
    intro B b
    by_cases h : x ∈ B
    · have eq : (fun C : Finset α => pin x (B ∩ C)) = pin x := by
        ext C; simp [pin,h]
      rw [eq,show pin x B = 1 by simp [pin,h],add_comm]
    · rw [show pin x B = 0 by simp [pin,h],add_zero]
      exact le_trans (a.rare x hx B b h) (Nat.le_add_right _ _)
  have last : mass V w (fun B => mass V (M B) (pin x)) = (t+1) * cover V w x :=
    step_last bal (pin x)
  rw [mass_add,mass_add,last,mass_const,mul_one] at e
  change (t+1) * cover V w x + cover V w x ≤ _ + shared V w M x at e
  linarith only [e]

public theorem OrbitS.count_low (a : OrbitS t V K U L M m) (w : Finset α → ℕ) (x : α) :
    counted V w L x ≤ cover V w x := by
  apply mass_le
  intro B b
  by_cases h : x ∈ L B
  · simp [pin,h,a.sub B b h]
  · simp [pin,h]

public theorem OrbitS.count_eq (a : OrbitS t V K U L M m)
    (w : Finset α → ℕ) (hx : x ∈ K) :
    counted V w L x = cover V w x := by
  apply mass_congr
  intro B b
  have iff : x ∈ L B ↔ x ∈ B := ⟨fun h => a.sub B b h,
    fun h => a.keep B b (mem_inter.mpr ⟨hx,h⟩)⟩
  simp only [pin,iff]

#print axioms pin_small
#print axioms OrbitS.every
#print axioms OrbitS.in_bounds
#print axioms OrbitS.in_joint
#print axioms OrbitS.out_entry
#print axioms OrbitS.count_low
#print axioms OrbitS.count_eq

end Nano.Pivots
