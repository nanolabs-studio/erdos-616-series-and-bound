module

public import PivotMomentEnd
import all PivotMomentEnd
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Image

namespace Nano.Pivots
open Finset

public def mass {ι : Type} (V : Finset ι) (w f : ι → ℕ) :=
  ∑ i ∈ V, w i * f i

public def step {ι : Type} (V : Finset ι) (w : ι → ℕ) (M f : ι → ι → ℕ) :=
  mass V w fun B => mass V (M B) (f B)

public def pin {α : Type} [DecidableEq α] (x : α) (B : Finset α) : ℕ :=
  if x ∈ B then 1 else 0
public def value {α : Type} (q : α → ℕ) (B : Finset α) := ∑ x ∈ B, q x
public def cover {α : Type} [DecidableEq α] (V : Finset (Finset α))
    (w : Finset α → ℕ) (x : α) := mass V w (pin x)
public def shared {α : Type} [DecidableEq α] (V : Finset (Finset α))
    (w : Finset α → ℕ) (M : Finset α → Finset α → ℕ) (x : α) :=
  step V w M fun B C => pin x (B ∩ C)
public def counted {α : Type} [DecidableEq α] (V : Finset (Finset α))
    (w : Finset α → ℕ) (L : Finset α → Finset α) (x : α) :=
  mass V w fun B => pin x (L B)

variable {ι : Type} {S : Finset ι} {u : ι → ℕ} {f g : ι → ℕ} {c n : ℕ}

public theorem mass_le (h : ∀ i ∈ S, f i ≤ g i) :
    mass S u f ≤ mass S u g := sum_le_sum fun i hi => Nat.mul_le_mul_left _ (h i hi)

public theorem mass_congr (h : ∀ i ∈ S, f i = g i) :
    mass S u f = mass S u g := sum_congr rfl fun i hi => by rw [h i hi]

public theorem mass_const : mass S u (fun _ => c) = (∑ i ∈ S, u i)*c := by
  rw [mass,sum_mul]

public theorem mass_add :
    mass S u (fun i => f i + g i) = mass S u f + mass S u g := by
  simp only [mass,mul_add,sum_add_distrib]

public theorem mass_scale :
    mass S u (fun i => c * f i) = c * mass S u f := by
  simp only [mass,mul_sum]
  exact sum_congr rfl fun i _ => by ring

public theorem mass_cauchy :
    mass S u f * mass S u f ≤ (∑ i ∈ S, u i) * mass S u (fun i => f i * f i) := by
  have two : mass S u f * mass S u f + mass S u f * mass S u f ≤
      (∑ i ∈ S, u i) * mass S u (fun i => f i * f i) +
      mass S u (fun i => f i * f i) * (∑ i ∈ S, u i) := by
    unfold mass
    rw [sum_mul,sum_mul,sum_mul,←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro j _
    have z : 2 * f i * f j ≤ f i * f i + f j * f j := by
      have g : (2:ℤ)*f i*f j ≤ (f i:ℤ)*f i+(f j:ℤ)*f j := by
        nlinarith only [sq_nonneg ((f i:ℤ)-f j)]
      exact_mod_cast g
    linarith only [Nat.mul_le_mul_left (u i*u j) z]
  linarith only [two]

public theorem step_le {M f g : ι → ι → ℕ}
    (h : ∀ i ∈ S, ∀ j ∈ S, 0 < M i j → f i j ≤ g i j) :
    step S u M f ≤ step S u M g := by
  apply mass_le
  intro i hi
  apply sum_le_sum
  intro j hj
  by_cases z : 0 < M i j
  · exact Nat.mul_le_mul_left _ (h i hi j hj z)
  simp [show M i j = 0 by omega]

public theorem step_add {M f g : ι → ι → ℕ} :
    step S u M (fun i j => f i j + g i j) = step S u M f + step S u M g := by
  simp only [step,mass_add]

public theorem step_scale {M f : ι → ι → ℕ} :
    step S u M (fun i j => c * f i j) = c * step S u M f := by
  simp only [step,mass_scale]

public theorem step_first {M : ι → ι → ℕ}
    (rows : ∀ i ∈ S, ∑ j ∈ S, M i j = n) (g : ι → ℕ) :
    step S u M (fun i _ => g i) = n * mass S u g := by
  rw [step,←mass_scale]
  apply mass_congr
  intro i hi
  rw [mass_const,rows i hi]

public theorem step_last {M : ι → ι → ℕ}
    (bal : ∀ j ∈ S, ∑ i ∈ S, u i * M i j = n * u j) (g : ι → ℕ) :
    step S u M (fun _ j => g j) = n * mass S u g := by
  simp only [step,mass,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  simp_rw [←mul_assoc]
  rw [←sum_mul,bal j hj]


variable {α : Type} [DecidableEq α]
    {V : Finset (Finset α)} {K U A B C D : Finset α}
    {L : Finset α → Finset α} {M : Finset α → Finset α → ℕ}
    {w : Finset α → ℕ} {m : ℕ} {x : α}

public theorem value_inside (q : α → ℕ) (h : B ⊆ U) :
    value q B = ∑ x ∈ U, pin x B * q x := by
  simp only [pin,ite_mul,one_mul,zero_mul,←sum_filter]
  rw [show U.filter (· ∈ B) = B from by
    ext x; simp only [mem_filter,and_iff_right_iff_imp]; exact fun b => h b]
  rfl

public theorem value_count (V : Finset (Finset α)) (w : Finset α → ℕ) (B : Finset α) :
    value (cover V w) B = mass V w (fun R => (B ∩ R).card) := by
  simp only [value,cover,mass,pin]
  rw [sum_comm]
  apply sum_congr rfl
  intro R _
  rw [←mul_sum,←sum_filter,show B.filter (· ∈ R) = B ∩ R by ext; simp]
  simp

public theorem value_mass (q : α → ℕ)
    (sub : ∀ B ∈ V, L B ⊆ U) :
    mass V w (fun B => value q (L B)) = ∑ x ∈ U, counted V w L x * q x := by
  unfold mass
  calc
    _ = ∑ B ∈ V, ∑ x ∈ U, w B * pin x (L B) * q x := by
      apply sum_congr rfl
      intro B hb
      change w B * value q (L B) = _
      rw [value_inside q (sub B hb),mul_sum]
      exact sum_congr rfl fun x _ => by ring
    _ = _ := by rw [sum_comm];simp only [counted,mass,sum_mul]

public theorem value_step (q : α → ℕ) (sub : ∀ B ∈ V, B ⊆ U) :
    step V w M (fun B C => value q (B ∩ C)) = ∑ x ∈ U, shared V w M x * q x := by
  unfold step mass
  calc
    _ = ∑ B ∈ V, ∑ C ∈ V, ∑ x ∈ U,
        (w B * (M B C * pin x (B ∩ C))) * q x := by
      simp only [mul_sum]
      refine sum_congr rfl fun B hb => sum_congr rfl fun C _ => ?_
      rw [value_inside q (Subset.trans inter_subset_left (sub B hb))]
      simp only [mul_sum,mul_assoc]
    _ = _ := by
      simp only [shared,step,mass,sum_mul,mul_sum]
      calc
        _ = ∑ B ∈ V, ∑ x ∈ U, ∑ C ∈ V,
            (w B * (M B C * pin x (B ∩ C))) * q x :=
              sum_congr rfl fun _ _ => sum_comm
        _ = _ := sum_comm

#print axioms mass_le
#print axioms mass_congr
#print axioms mass_const
#print axioms mass_add
#print axioms mass_scale
#print axioms mass_cauchy
#print axioms step_le
#print axioms step_add
#print axioms step_scale
#print axioms step_first
#print axioms step_last
#print axioms value_inside
#print axioms value_count
#print axioms value_mass
#print axioms value_step

end Nano.Pivots
