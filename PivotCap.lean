module

public import PivotFour
import all PivotFour
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Image

/-! Critical transversals, short intersections and the universal upper bound of 2τ. -/
namespace Nano.Pivots
open Finset
variable {τ : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {i j p q x z : α} {E L : α → Finset α}

public def Critical {α : Type} [DecidableEq α] (τ : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ D ∈ F, ∃ T : Finset α, T.card ≤ τ ∧ Disjoint T D ∧
    ∀ G ∈ F, G ≠ D → (T ∩ G).Nonempty

public theorem Start.small_trace (s : Start τ F) (ha : A ∈ F) (hb : B ∈ F)
    (sm : (A ∩ B).card ≤ (2*τ)) (hc : C ∈ F) :
    (A ∩ B).card ≤ τ + (A ∩ B ∩ C).card := by
  by_cases t : (A ∩ B ∩ C).card ≤ τ
  · exact s.trace_small ha hb hc t
  omega

public theorem Start.exact_center (s : Start τ F) (ha : A ∈ F) (hb : B ∈ F)
    (sm : (A ∩ B).card ≤ (2*τ)) (hc : C ∈ F)
    (t : (A ∩ B).card=τ+(A ∩ B ∩ C).card) : Center τ F A C := by
  have eq : B ∩ C ∩ A = A ∩ B ∩ C := by rw [inter_comm _ A,← inter_assoc]
  have z := s.triangle hb hc ha (by rw [eq]; omega)
  rw [inter_comm C A,inter_comm B A,eq] at z
  have := s.low ha hc
  exact ⟨ha,hc,by omega⟩

public theorem Start.prescribe (s : Start τ F) (ha : A ∈ F) (hb : B ∈ F)
    (sm : (A ∩ B).card ≤ (2*τ)) (hx : x ∈ A ∩ B) :
    ∃ C, Center τ F A C ∧ x ∈ C := by
  have low := s.low ha hb
  obtain ⟨T,ts,tc⟩ := exists_subset_card_eq
    (show τ ≤ ((A ∩ B).erase x).card by rw [card_erase_of_mem hx]; omega)
  obtain ⟨C,hc,d⟩ := s.free T tc.le
  have t := s.small_trace ha hb sm hc
  have inc : T ⊆ A ∩ B := Subset.trans ts (erase_subset _ _)
  have bd := card_avoids inc d
  rw [tc] at bd
  refine ⟨C,s.exact_center ha hb sm hc (by omega),?_⟩
  by_contra xout
  have miss : Disjoint (insert x T) C := disjoint_insert_left.mpr ⟨xout,d⟩
  have e := card_avoids (insert_subset hx inc) miss
  rw [card_insert_of_notMem (fun a => (mem_erase.mp (ts a)).1 rfl),tc] at e
  omega

public theorem Start.omitted_small (s : Start τ F) (c : Center τ F A B)
    (hd : D ∈ F) (hx : x ∈ A ∩ B) (out : x ∉ D) : (A ∩ D).card ≤ (2*τ) := by
  have sub : A ∩ B ∩ D ⊆ (A ∩ B).erase x := by
    intro z hz
    obtain ⟨zab,zd⟩ := mem_inter.mp hz
    exact mem_erase.mpr ⟨fun eq => out (eq ▸ zd),zab⟩
  have bound := card_le_card sub
  rw [card_erase_of_mem hx,c.card] at bound
  have t := s.triangle c.left c.right hd (by omega)
  have := s.low c.right hd
  omega

public theorem Start.near_cap (s : Start τ F) (crit : Critical τ F) (c : Center τ F A B)
    (hd : D ∈ F) (ne : A ≠ D) : (A ∩ D).card ≤ (2*τ) := by
  by_contra bad
  obtain ⟨T,tc,miss,cover⟩ := crit D hd
  obtain ⟨z,hz⟩ := cover A c.left ne
  obtain ⟨zt,za⟩ := mem_inter.mp hz
  have zd := disjoint_left.mp miss zt
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(A ∩ B).card by rw [c.card]; omega)
  have xd : x ∈ D := by
    by_contra out
    exact bad (s.omitted_small c hd hx out)
  have sz : (insert x (T.erase z)).card ≤ τ := by
    have e := card_insert_le x (T.erase z)
    rw [card_erase_of_mem zt] at e
    have := card_pos.mpr ⟨z,zt⟩
    omega
  obtain ⟨G,hg,hout⟩ := s.free (insert x (T.erase z)) sz
  have xg := disjoint_left.mp hout (mem_insert_self _ _)
  have sm := s.omitted_small c hg hx xg
  have gne : G ≠ D := fun eq => xg (eq.symm ▸ xd)
  obtain ⟨y,hy⟩ := cover G hg gne
  obtain ⟨yt,yg⟩ := mem_inter.mp hy
  have e : y=z := by
    by_contra fail
    exact disjoint_left.mp hout (mem_insert_of_mem (mem_erase.mpr ⟨fail,yt⟩)) yg
  obtain ⟨C,hc,zc⟩ := s.prescribe c.left hg sm (mem_inter.mpr ⟨za,e ▸ yg⟩)
  exact bad (s.omitted_small hc hd (mem_inter.mpr ⟨za,zc⟩) zd)

public theorem Start.all_centers (s : Start τ F) (crit : Critical τ F) (hr : R ∈ F) :
    ∃ G, Center τ F R G := by
  obtain ⟨A,B,c⟩ := s.center
  by_cases e : A=R
  · exact ⟨B,e ▸ c⟩
  have sm := s.near_cap crit c hr e
  rw [inter_comm A R] at sm
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (R ∩ A).card by have := s.low hr c.left; omega)
  obtain ⟨G,hg,_⟩ := s.prescribe hr c.left sm hx
  exact ⟨G,hg⟩

public theorem Start.cap (s : Start τ F) (crit : Critical τ F)
    (ha : A ∈ F) (hb : B ∈ F) (ne : A ≠ B) : (A ∩ B).card ≤ (2*τ) := by
  obtain ⟨C,c⟩ := s.all_centers crit ha
  exact s.near_cap crit c hb ne

public theorem Start.geometry (s : Start τ F) (crit : Critical τ F) : Geometry τ F where
  large := s.large
  size := s.size
  low := fun _ ha _ hb => s.low ha hb
  free := s.free
  trace := fun _ ha _ hb ne _ hc => s.small_trace ha hb (s.cap crit ha hb ne) hc
  tight := fun c a => s.tight c a
  split := fun c a b e => s.split c a b e

#print axioms Start.small_trace
#print axioms Start.exact_center
#print axioms Start.prescribe
#print axioms Start.omitted_small
#print axioms Start.near_cap
#print axioms Start.all_centers
#print axioms Start.cap
#print axioms Start.geometry

end Nano.Pivots
