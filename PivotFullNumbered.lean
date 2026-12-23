module

public import PivotFullCore
import all PivotFullCore

public import PivotStatement
import all PivotStatement
public import PivotFloorNumbered
import all PivotFloorNumbered
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Image

import Mathlib.Data.Fintype.EquivFin

namespace Nano.Pivots.Full
open Finset

variable {α β : Type} [DecidableEq α] [DecidableEq β] {r k : ℕ}

public theorem relabel_full (F : Finset (Finset α)) (e : α → β) (d : β → α)
    (inv : ∀ A ∈ F, ∀ x ∈ A, d (e x) = x)
    (rule : Rule r (↑F : Set (Finset α))) :
    Rule r (↑(F.image (fun A => A.image e)) : Set (Finset β)) ∧
    ∀ b : ℕ, Covers (↑(F.image (fun A => A.image e)) : Set (Finset β)) b →
        Covers (↑F : Set (Finset α)) b := by
  have lift (A : Finset α) (a : A ∈ F) (S : Finset β) (sub : A.image e ⊆ S) :
      A ⊆ S.image d := by
    intro x h
    exact mem_image.mpr ⟨e x,sub (mem_image_of_mem _ h),inv A a x h⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro U u
    obtain ⟨A,a,rfl⟩ := mem_image.mp u
    have inj : Set.InjOn e (↑A : Set α) := by
      intro x hx y hy eq
      exact (inv A a x hx).symm.trans ((congrArg d eq).trans (inv A a y hy))
    exact (card_image_of_injOn inj).trans (rule.1 A a)
  · intro S sz U u sub
    obtain ⟨A,a,rfl⟩ := mem_image.mp u
    obtain ⟨x,hx,p⟩ := rule.2 (S.image d) (le_trans card_image_le sz) A a (lift A a S sub)
    refine ⟨e x,mem_image_of_mem _ hx,?_⟩
    intro V v small
    obtain ⟨B,b,rfl⟩ := mem_image.mp v
    exact mem_image_of_mem _ (p B b (lift B b S small))
  rintro b ⟨T,sz,p⟩
  refine ⟨T.image d,le_trans card_image_le sz,?_⟩
  intro A a
  obtain ⟨z,hz⟩ := p (A.image e) (mem_image_of_mem (fun B => B.image e) a)
  obtain ⟨h,r⟩ := mem_inter.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact ⟨x,mem_inter.mpr ⟨hx,mem_image.mpr ⟨e x,r,inv A a x hx⟩⟩⟩

public theorem general_numbered (hpos : 3 ≤ r) (h : ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    FC.Finset.IsUniform H (r) →
    (∀ S : Finset (Fin n), S.card ≤ 3*r-3 →
      FC.Set.HasFiniteTransversal (FC.Finset.hypergraphInduce H S : Set (Finset (Fin n))) 1) →
    FC.Set.HasFiniteTransversal (H : Set (Finset (Fin n))) k) :
    ∀ (T : Type) [DecidableEq T] (H : Set (Finset T)), Rule r H → Covers H k := by
  intro T _ H u
  by_contra fail
  obtain ⟨F,sub,bad⟩ := finite_failure fail
  have rule : Rule r (↑F : Set (Finset T)) := by
    refine ⟨fun A a => u.1 A (sub a),?_⟩
    intro S sz A a small
    obtain ⟨x,hx,p⟩ := u.2 S sz A (sub a) small
    exact ⟨x,hx,fun B b => p B (sub b)⟩
  obtain ⟨A,a,_⟩ := avoid_of_failure bad ∅ (by simp)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < A.card by rw [rule.1 A a];omega)
  let V := F.biUnion id
  have inside (B : Finset T) (b : B ∈ F) : B ⊆ V := subset_biUnion_of_mem id b
  let v : V := ⟨z,inside A a hz⟩
  let f := Fintype.equivFin V
  let e := fun x : T => f (if p : x ∈ V then ⟨x,p⟩ else v)
  let d := fun y => (f.symm y).val
  have inv : ∀ B ∈ F, ∀ x ∈ B, d (e x) = x := by
    intro B b x hx
    simp [e,d,inside B b hx]
  obtain ⟨rr,g⟩ := relabel_full F e d inv rule
  apply bad
  apply g k
  apply (meets_iff_covers_s _).mp
  exact h _ _ rr.1 fun S s => (local_one_iff_s _ S).mpr (rr.2 S (by omega))

public theorem lower_all_ranks (r : ℕ) (ht : 3 ≤ r) :
    (((3*r+16)/16 : ℕ) : ℕ∞) ≤
      FC.Hypergraph.localTransversalBound r (3*r-3) 1 := by
  refine le_iInf₂ fun k b => ?_
  have mk := general_numbered (r:=r) (by omega) b Ground (denseExample r ((3*r)/16))
    (model_local (by omega) (by omega))
  have g : (3*r+16)/16 ≤ k := by
    by_contra ng
    obtain ⟨W,hw,sw⟩ := mk
    exact dense_insufficient r ((3*r)/16) ⟨W,by omega,sw⟩
  exact_mod_cast g

#print axioms relabel_full
#print axioms general_numbered
#print axioms lower_all_ranks

end Nano.Pivots.Full
