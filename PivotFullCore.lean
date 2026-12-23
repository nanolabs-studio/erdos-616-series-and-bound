module

public import PivotFinite
import all PivotFinite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union

/-! The classical dense core and private tails for all ranks at least three, with the integer threshold used in the public report on problem 616. -/
namespace Nano.Pivots.Full
open Finset

public def Rule (r : ℕ) {α : Type} [DecidableEq α] (H : Set (Finset α)) : Prop :=
  (∀ A ∈ H, A.card=r) ∧ ∀ U : Finset α, U.card ≤ 3*r-3 → ∀ A ∈ H, A ⊆ U →
    ∃ z ∈ A, ∀ B ∈ H, B ⊆ U → z ∈ B

public abbrev Ground := ℕ ⊕ (Finset ℕ × ℕ)

public def coreBlock (B : Finset ℕ) : Finset Ground := B.image Sum.inl
public def tailBlock (r s : ℕ) (B : Finset ℕ) : Finset Ground :=
  (range (r-1-2*s)).image (fun j => Sum.inr (B,j))
public def modelBlock (r s : ℕ) (B : Finset ℕ) := coreBlock B ∪ (tailBlock r s) B
public def candidateBlocks (s : ℕ) := (range (3*s+1)).powersetCard (2*s+1)
public def denseExample (r s : ℕ) : Set (Finset Ground) :=
  {A | ∃ B ∈ (candidateBlocks s), (modelBlock r s) B=A}

variable {r s : ℕ} {B C : Finset ℕ} {S : Finset (Finset ℕ)} {U : Finset Ground}

public theorem core_number (B : Finset ℕ) : (coreBlock B).card=B.card :=
  card_image_of_injective B (fun _ _ h => Sum.inl.inj h)

public theorem tail_number (r s : ℕ) (B : Finset ℕ) : ((tailBlock r s) B).card=(r-1-2*s) := by
  unfold tailBlock
  rw [card_image_of_injective _ (fun j k h => by simpa using h),card_range]

public theorem core_tail (r s : ℕ) (B C : Finset ℕ) : Disjoint (coreBlock B) ((tailBlock r s) C) := by
  apply disjoint_left.mpr
  intro z hz h'
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  simp [tailBlock] at h'

public theorem tail_separation (h : B ≠ C) : Disjoint ((tailBlock r s) B) ((tailBlock r s) C) := by
  apply disjoint_left.mpr
  intro z hz h'
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  obtain ⟨j,_,e⟩ := mem_image.mp h'
  exact h (congrArg Prod.fst (Sum.inr.inj e.symm))

public theorem model_size (hs : 3 ≤ r) (hi : 16*s ≤ 3*r) (b : B ∈ (candidateBlocks s)) : ((modelBlock r s) B).card=r := by
  rw [modelBlock,card_union_of_disjoint (core_tail r s B B),core_number,tail_number,
      (mem_powersetCard.mp b).2]
  omega

public theorem core_hit {z : ℕ} (h : z ∈ B) :
    (Sum.inl z : Ground) ∈ (modelBlock r s) B :=
  mem_union_left _ (mem_image_of_mem Sum.inl h)

public theorem private_cost (S : Finset (Finset ℕ))
    (small : ∀ B ∈ S, (modelBlock r s) B ⊆ U) :
    (S.biUnion id).card + S.card*(r-1-2*s) ≤ U.card := by
  have inside : coreBlock (S.biUnion id) ∪ S.biUnion (tailBlock r s) ⊆ U := by
    intro z hz
    rcases mem_union.mp hz with core|tail
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp core
      obtain ⟨C,hC,cv⟩ := mem_biUnion.mp hv
      exact small C hC (core_hit cv)
    obtain ⟨C,hC,w⟩ := mem_biUnion.mp tail
    exact small C hC (mem_union_right _ w)
  have ds : Disjoint (coreBlock (S.biUnion id)) (S.biUnion (tailBlock r s)) := by
    apply disjoint_left.mpr
    intro z hz h'
    obtain ⟨C,_,w⟩ := mem_biUnion.mp h'
    exact disjoint_left.mp (core_tail r s _ C) hz w
  have h := card_le_card inside
  rw [card_union_of_disjoint ds,core_number,card_biUnion
    (show (↑S : Set (Finset ℕ)).PairwiseDisjoint (tailBlock r s) from
      fun _ _ _ _ ne => tail_separation ne),sum_const_nat (fun C _ => tail_number r s C)] at h
  exact h

public theorem small_union_common (hs : 3 ≤ r) (hi : 16*s ≤ 3*r) (hu : U.card ≤ 3*r-3)
    (present : B ∈ S) (eligible : ∀ C ∈ S, C ∈ (candidateBlocks s))
    (small : ∀ C ∈ S, (modelBlock r s) C ⊆ U) : ∃ z, ∀ C ∈ S, z ∈ C := by
  let V := S.biUnion id
  have sub : ∀ C ∈ S, C ⊆ V := fun _ h => subset_biUnion_of_mem id h
  have size : ∀ C ∈ S, C.card=(2*s+1) :=
    fun C h => (mem_powersetCard.mp (eligible C h)).2
  have cap : V.card ≤ (3*s+1) := by
    have sb : V ⊆ range (3*s+1) := by
      intro z hz
      obtain ⟨C,hC,cv⟩ := mem_biUnion.mp hz
      exact (mem_powersetCard.mp (eligible C hC)).1 cv
    simpa only [card_range] using card_le_card sb
  have low : (2*s+1) ≤ V.card := (size B present).ge.trans (card_le_card (sub B present))
  have cost : V.card + S.card*(r-1-2*s) ≤ U.card := private_cost S small
  by_contra ng
  have miss : V ⊆ S.biUnion (fun C => V \ C) := by
    intro z hz
    by_contra bad
    exact ng ⟨z,fun C hC => by
      by_contra zc
      exact bad (mem_biUnion.mpr ⟨C,hC,mem_sdiff.mpr ⟨hz,zc⟩⟩)⟩
  have est : V.card ≤ S.card*(V.card-(2*s+1)) := (card_le_card miss).trans
    (card_biUnion_le_card_mul S (fun C => V \ C) _ fun C hC => by
      rw [card_sdiff_of_subset (sub C hC), size C hC])
  have five : S.card < 5 := by
    by_contra ng
    have := Nat.mul_le_mul_right (r-1-2*s) (show 5 ≤ S.card by omega)
    omega
  have : S.card=0 ∨ S.card=1 ∨ S.card=2 ∨ S.card=3 ∨ S.card=4 := by omega
  rcases this with e|e|e|e|e <;> rw [e] at est cost <;> omega

public theorem model_local (hs : 3 ≤ r) (hi : 16*s ≤ 3*r) : Rule r (denseExample r s) := by
  constructor
  · rintro A ⟨B,hB,rfl⟩
    exact model_size hs hi hB
  rintro U hu A ⟨B,hB,rfl⟩ sub
  let S := (candidateBlocks s).filter (fun C => (modelBlock r s) C ⊆ U)
  have pres : B ∈ S := mem_filter.mpr ⟨hB,sub⟩
  obtain ⟨z,hz⟩ := small_union_common hs hi hu pres (fun _ h => (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)
  refine ⟨Sum.inl z,core_hit (hz B pres),?_⟩
  rintro D ⟨C,hC,rfl⟩ v
  exact core_hit (hz C (mem_filter.mpr ⟨hC,v⟩))

public noncomputable def returnCore : Ground → ℕ
  | .inl x => x
  | .inr (B,_) => if h : B.Nonempty then Classical.choose h else 0

public theorem return_mem (b : B ∈ (candidateBlocks s)) {z : Ground} (hz : z ∈ (modelBlock r s) B) :
    returnCore z ∈ B := by
  rcases mem_union.mp hz with core|tail
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp core
    exact hi
  obtain ⟨i,_,rfl⟩ := mem_image.mp tail
  have nz : B.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp b).2];omega)
  simpa only [returnCore,dite_eq_left nz] using Classical.choose_spec nz

public theorem dense_insufficient (r s : ℕ) : ¬ Covers (denseExample r s) s := by
  rintro ⟨T,sz,cover⟩
  have rem : (2*s+1) ≤ (range (3*s+1) \ T.image returnCore).card := by
    have := card_image_le (s:=T) (f:=returnCore)
    apply le_trans _ (le_card_sdiff _ _)
    rw [card_range]
    omega
  obtain ⟨B,sub,num⟩ := exists_subset_card_eq rem
  have ok : B ∈ (candidateBlocks s) := mem_powersetCard.mpr
    ⟨fun _ h => (mem_sdiff.mp (sub h)).1,num⟩
  obtain ⟨z,hz⟩ := cover ((modelBlock r s) B) ⟨B,ok,rfl⟩
  obtain ⟨zb,zt⟩ := mem_inter.mp hz
  exact (mem_sdiff.mp (sub (return_mem ok zb))).2 (mem_image_of_mem _ zt)

#print axioms core_number
#print axioms tail_number
#print axioms core_tail
#print axioms tail_separation
#print axioms model_size
#print axioms core_hit
#print axioms private_cost
#print axioms small_union_common
#print axioms model_local
#print axioms return_mem
#print axioms dense_insufficient

end Nano.Pivots.Full
