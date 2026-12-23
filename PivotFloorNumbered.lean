module

public import PivotStatement
import all PivotStatement
public import PivotFloor
import all PivotFloor
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Image

import Mathlib.Data.Fintype.EquivFin

namespace Nano.Pivots
open Finset

variable {α β : Type} [DecidableEq α] [DecidableEq β] {t k : ℕ}

public theorem meets_iff_covers_s (H : Set (Finset α)) : FC.Set.HasFiniteTransversal H k ↔ Covers H k := by
  constructor
  · rintro ⟨D,s,h⟩
    refine ⟨D,s,?_⟩
    intro A a
    obtain ⟨z,d,p⟩ := h A a
    exact ⟨z,mem_inter.mpr ⟨p,d⟩⟩
  rintro ⟨D,s,h⟩
  refine ⟨D,s,?_⟩
  intro A a
  obtain ⟨z,p⟩ := h A a
  exact ⟨z,(mem_inter.mp p).2,(mem_inter.mp p).1⟩

public theorem local_one_iff_s (H : Finset (Finset α)) (S : Finset α) :
    FC.Set.HasFiniteTransversal (↑(H.filter (· ⊆ S)) : Set (Finset α)) 1 ↔
    (∀ A ∈ H, A ⊆ S → ∃ z ∈ A, ∀ B ∈ H, B ⊆ S → z ∈ B) := by
  constructor
  · rintro ⟨D,c,g⟩ A a sub
    obtain ⟨z,d,p⟩ := g A (mem_filter.mpr ⟨a,sub⟩)
    refine ⟨z,p,?_⟩
    intro B b u
    obtain ⟨w,e,q⟩ := g B (mem_filter.mpr ⟨b,u⟩)
    have eq := card_le_one.mp c w e z d
    exact eq ▸ q
  intro h
  by_cases ne : (H.filter (· ⊆ S)).Nonempty
  · obtain ⟨A,a⟩ := ne
    obtain ⟨z,_,p⟩ := h A (mem_filter.mp a).1 (mem_filter.mp a).2
    refine ⟨{z},by simp,?_⟩
    intro B b
    exact ⟨z,mem_singleton_self _,p B (mem_filter.mp b).1 (mem_filter.mp b).2⟩
  exact ⟨∅,by simp,fun A a => (ne ⟨A,a⟩).elim⟩

public theorem relabel_series (F : Finset (Finset α)) (e : α → β) (d : β → α)
    (inv : ∀ A ∈ F, ∀ x ∈ A, d (e x) = x)
    (rule : SeriesRule t (↑F : Set (Finset α))) :
    SeriesRule t (↑(F.image (fun A => A.image e)) : Set (Finset β)) ∧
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
  obtain ⟨h,t⟩ := mem_inter.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact ⟨x,mem_inter.mpr ⟨hx,mem_image.mpr ⟨e x,t,inv A a x hx⟩⟩⟩

public theorem all_of_numbered (h : ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    FC.Finset.IsUniform H (5*t+1) →
    (∀ S : Finset (Fin n), S.card ≤ 3*(5*t+1)-3 →
      FC.Set.HasFiniteTransversal (FC.Finset.hypergraphInduce H S : Set (Finset (Fin n))) 1) →
    FC.Set.HasFiniteTransversal (H : Set (Finset (Fin n))) k) :
    ∀ (T : Type) [DecidableEq T] (H : Set (Finset T)), SeriesRule t H → Covers H k := by
  intro T _ H u
  by_contra fail
  obtain ⟨F,sub,bad⟩ := finite_failure fail
  have rule : SeriesRule t (↑F : Set (Finset T)) := by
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
    intro B b x t
    simp [e,d,inside B b t]
  obtain ⟨r,g⟩ := relabel_series F e d inv rule
  apply bad
  apply g k
  apply (meets_iff_covers_s _).mp
  exact h _ _ r.1 fun S s => (local_one_iff_s _ S).mpr (r.2 S (by omega))

public theorem lower_erdos_616 (t : ℕ) (ht : 1 ≤ t) :
    (((15*t+17)/16 : ℕ) : ℕ∞) ≤
      FC.Hypergraph.localTransversalBound (5*t+1) (3*(5*t+1)-3) 1 := by
  refine le_iInf₂ fun k b => ?_
  have mk := all_of_numbered (t:=t) b Ground (denseExample t ((15*t+1)/16))
    (model_local (by omega) (by omega))
  have g : (15*t+17)/16 ≤ k := by
    by_contra ng
    obtain ⟨W,hw,sw⟩ := mk
    exact dense_insufficient t ((15*t+1)/16) ⟨W,by omega,sw⟩
  exact_mod_cast g

#print axioms meets_iff_covers_s
#print axioms local_one_iff_s
#print axioms relabel_series
#print axioms all_of_numbered
#print axioms lower_erdos_616

end Nano.Pivots
