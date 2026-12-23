module

public import PivotMove
import all PivotMove
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Image

/-! A contradiction on the fixed core. Only two anchor neighborhoods are needed. -/
namespace Nano.Pivots
open Finset
variable {τ : ℕ} {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B C D R G U V : Finset α} {i j p q x z : α} {E L : α → Finset α}
variable {K S T : Finset α}

public theorem double_choice (hx : x ∈ S) (size : τ+1 ≤ S.card ∧ S.card+1 ≤ 2*τ) :
    ∃ U V : Finset α, U ⊆ S ∧ V ⊆ S ∧ U.card=τ ∧ V.card=τ ∧
      x ∈ U ∧ x ∈ V ∧ S ⊆ U ∪ V := by
  obtain ⟨U,hx',u,s⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.mpr hx) (show ({x} : Finset α).card ≤ τ by simp;omega)
    (show τ ≤ S.card by omega)
  have l : (insert x (S \ U)).card ≤ τ := by
    have := card_insert_le x (S \ U)
    rw [card_sdiff_of_subset u] at this
    omega
  obtain ⟨V,hv,v,k⟩ := exists_subsuperset_card_eq
    (insert_subset hx (show S \ U ⊆ S from sdiff_subset)) l (show τ ≤ S.card by omega)
  refine ⟨U,V,u,v,s,k,singleton_subset_iff.mp hx',hv (mem_insert_self _ _),?_⟩
  intro z hz
  by_cases e : z ∈ U
  · exact mem_union_left _ e
  exact mem_union_right _ (hv (mem_insert_of_mem (mem_sdiff.mpr ⟨hz,e⟩)))

public theorem Block.not_outside (t : Block τ F K A C) (r : Block τ F K A D)
    (s : Start τ F) (size : τ+1 ≤ S.card ∧ S.card+1 ≤ 2*τ) (sub : S ⊆ A ∩ K)
    (away : Disjoint S (C ∩ D)) : C ∩ D ⊆ K := by
  have sm : C ∩ D ∩ A ⊆ (A ∩ K) \ S := by
    intro z hz
    obtain ⟨cd,za⟩ := mem_inter.mp hz
    have zk := t.measures.1 (mem_inter.mpr ⟨za,(mem_inter.mp cd).1⟩)
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨za,zk⟩,fun e => disjoint_left.mp away e cd⟩
  have lim := card_le_card sm
  rw [card_sdiff_of_subset sub,t.left] at lim
  have l := s.trace_small t.center.right r.center.right t.center.left (by omega)
  have inc : K \ A ⊆ C ∩ D := by
    intro z hz
    obtain ⟨zk,za⟩ := mem_sdiff.mp hz
    exact mem_inter.mpr ⟨(mem_union.mp (t.measures.2 zk)).resolve_left za,
      (mem_union.mp (r.measures.2 zk)).resolve_left za⟩
  have e : C ∩ D ∩ A ∪ (K \ A) = C ∩ D := by
    apply eq_of_subset_of_card_le (union_subset inter_subset_left inc)
    have dis : Disjoint (C ∩ D ∩ A) (K \ A) :=
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2
    rw [card_union_of_disjoint dis]
    have b := card_sdiff_add_card_inter K A
    rw [inter_comm K A,t.left,t.count] at b
    omega
  have first : C ∩ D ∩ A ⊆ K :=
    Subset.trans sm (Subset.trans sdiff_subset inter_subset_right)
  exact e ▸ union_subset first (sdiff_subset : K \ A ⊆ K)

public theorem Live.cover_half (t : Live τ F K A B) (s : Start τ F) (h : Geometry τ F) (w : SmallOrMax τ F)
    (hx : x ∈ S) (sub : S ⊆ A ∩ K) (size : τ+1 ≤ S.card ∧ S.card+1 ≤ 2*τ) :
    ∃ C ∈ F, ∃ D ∈ F, (C ∩ K).card=(2*τ+1) ∧ (D ∩ K).card=(2*τ+1) ∧
      x ∉ C ∧ x ∉ D ∧ C ∩ D ⊆ K \ S := by
  obtain ⟨U,V,us,vs,uc,vc,xu,xv,cover⟩ := double_choice hx size
  obtain ⟨C,c,cu⟩ := t.realize s h w (Subset.trans us sub) uc
  obtain ⟨D,d,dv⟩ := t.realize s h w (Subset.trans vs sub) vc
  have miss : Disjoint S (C ∩ D) := by
    apply disjoint_left.mpr
    intro z zs cd
    rcases mem_union.mp (cover zs) with zu|zv
    · rw [← cu] at zu
      exact (mem_sdiff.mp zu).2 (mem_inter.mp cd).1
    rw [← dv] at zv
    exact (mem_sdiff.mp zv).2 (mem_inter.mp cd).2
  rw [← cu] at xu
  rw [← dv] at xv
  have inK := c.block.not_outside d.block s size sub miss
  exact ⟨C,c.block.center.right,D,d.block.center.right,c.block.right,d.block.right,
    (mem_sdiff.mp xu).2,(mem_sdiff.mp xv).2,
    fun _ e => mem_sdiff.mpr ⟨inK e,fun zs => disjoint_left.mp miss zs e⟩⟩

public theorem Block.partition (t : Block τ F K A B) (large : 4 ≤ τ) :
    ∃ S T : Finset α, ∃ x ∈ S, x ∈ T ∧ S ⊆ A ∩ K ∧ T ⊆ B ∩ K ∧
      S.card+1 = 2*τ ∧ T.card=τ+3 ∧ K ⊆ S ∪ T := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(A ∩ B).card by rw [t.center.card];omega)
  obtain ⟨U,hu,uc⟩ := exists_subset_card_eq
    (show 2 ≤ ((A ∩ B).erase x).card by rw [card_erase_of_mem hx,t.center.card];omega)
  let V := (A ∩ B).erase x \ U
  have vc : V.card+2=τ := by
    rw [show V = _ from rfl,card_sdiff_of_subset hu,card_erase_of_mem hx,t.center.card,uc]
    omega
  have subA : U ⊆ A ∩ K := by
    intro z hz
    have m := (mem_erase.mp (hu hz)).2
    exact mem_inter.mpr ⟨(mem_inter.mp m).1,t.measures.1 m⟩
  have subB : V ⊆ B ∩ K := by
    intro z hz
    have m := (mem_erase.mp (mem_sdiff.mp hz).1).2
    exact mem_inter.mpr ⟨(mem_inter.mp m).2,t.measures.1 m⟩
  refine ⟨(A ∩ K) \ U,(B ∩ K) \ V,x,?_,?_,sdiff_subset,sdiff_subset,?_,?_,?_⟩
  · exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hx).1,t.measures.1 hx⟩,
      fun h => (mem_erase.mp (hu h)).1 rfl⟩
  · exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hx).2,t.measures.1 hx⟩,
      fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl⟩
  · rw [card_sdiff_of_subset subA,t.left,uc]
    omega
  · rw [card_sdiff_of_subset subB,t.right]
    omega
  intro z hz
  by_cases u : z ∈ U
  · exact mem_union_right _ (mem_sdiff.mpr
      ⟨mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp (hu u)).2).2,hz⟩,fun e => (mem_sdiff.mp e).2 u⟩)
  rcases mem_union.mp (t.measures.2 hz) with za|zb
  · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨za,hz⟩,u⟩)
  by_cases v : z ∈ V
  · have a := (mem_inter.mp (mem_erase.mp (mem_sdiff.mp v).1).2).1
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨a,hz⟩,u⟩)
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨zb,hz⟩,v⟩)

public theorem add_outside (K U : Finset α) (full : K.erase x ⊆ U)
    (out : x ∉ A) (ha : A.card=(5*τ+1)) (used : (A ∩ K).card=(2*τ+1)) :
    (U ∪ A).card ≤ U.card + (3*τ) := by
  have small := card_sdiff_add_card_inter A K
  have inc : U ∪ A ⊆ U ∪ (A \ K) := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact mem_union_left _ h
    by_cases zk : z ∈ K
    · exact mem_union_left _ (full (mem_erase.mpr ⟨fun eq => out (eq ▸ h),zk⟩))
    exact mem_union_right _ (mem_sdiff.mpr ⟨h,zk⟩)
  have := (card_le_card inc).trans (card_union_le _ _)
  omega

public theorem no_live (t : Live τ F K A B) (s : Start τ F) (h : Geometry τ F) (w : SmallOrMax τ F) :
    False := by
  obtain ⟨S,T,x,xs,xt,sa,tb,sc,tc,cover⟩ := t.block.partition s.large
  have := s.large
  obtain ⟨C,hc,D,hd,ck,dk,xc,xd,cd⟩ := t.cover_half s h w xs sa (by omega)
  obtain ⟨R,hr,G,hg,rk,gk,xr,xg,rg⟩ := t.flip.cover_half s h w xt tb (by omega)
  let U := K.erase x
  have base : U.card=(3*τ) := by
    have xk := (mem_inter.mp (sa xs)).2
    rw [show U = _ from rfl,card_erase_of_mem xk,t.block.count]
    omega
  have first := add_outside K U (fun _ q => q) xc (s.size C hc) ck
  have next := add_outside K (U ∪ C) subset_union_left xd (s.size D hd) dk
  have third := add_outside K (U ∪ C ∪ D)
    (Subset.trans subset_union_left subset_union_left) xr (s.size R hr) rk
  have last := add_outside K (U ∪ C ∪ D ∪ R)
    (Subset.trans (Subset.trans subset_union_left subset_union_left) subset_union_left)
    xg (s.size G hg) gk
  obtain ⟨z,zc,all⟩ := s.rule (U ∪ C ∪ D ∪ R ∪ G) (by omega) C hc
    (Subset.trans (Subset.trans (Subset.trans subset_union_right subset_union_left)
        subset_union_left) subset_union_left)
  have zd := all D hd (Subset.trans (Subset.trans subset_union_right subset_union_left)
    subset_union_left)
  have zr := all R hr (Subset.trans subset_union_right subset_union_left)
  have zg := all G hg subset_union_right
  have q := mem_sdiff.mp (cd (mem_inter.mpr ⟨zc,zd⟩))
  have p := mem_sdiff.mp (rg (mem_inter.mpr ⟨zr,zg⟩))
  exact (mem_union.mp (cover q.1)).elim q.2 p.2

public theorem no_top (s : Start τ F) (h : Geometry τ F) (w : SmallOrMax τ F) :
    Bound τ F := by
  intro A B C D i j c a b ne
  rcases w c a b ne with size | size
  · exact size
  obtain ⟨K,t⟩ := live_of_top s h w c a b ne size
  exact (no_live t s h w).elim

#print axioms double_choice
#print axioms Block.not_outside
#print axioms Live.cover_half
#print axioms Block.partition
#print axioms add_outside
#print axioms no_live
#print axioms no_top

end Nano.Pivots
