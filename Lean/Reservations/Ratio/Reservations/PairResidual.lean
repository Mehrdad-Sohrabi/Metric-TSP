/-
Adapted from [GST26a] (`GSTmetric`), Mehrdad-Sohrabi/Metric-TSP, commit 70eaf8c0, Apache-2.0.
Final-component counting and the bridge inequality. The cluster proofs
adapt Contraction and GridBridges. The deletion identity uses the current
schedule and includes all remaining children.
-/
import Reservations.PairPositive

noncomputable section
set_option maxHeartbeats 1300000

namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
namespace Residual
open RecursiveTSP.Price.Exposure
variable {V : Type*} {G : SimpleGraph V} {A B : Finset V} {u w : V}

def connectedOn (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, (remaining G A).Reachable a b

def cluster (G : SimpleGraph V) (A : Finset V) (u : V) : Finset V :=
  A.filter fun v => (remaining G A).Reachable u v

def clusters [DecidableEq V] (G : SimpleGraph V) (A : Finset V) : Finset (Finset V) :=
  A.image (cluster G A)

theorem cluster_self (G : SimpleGraph V) (hu : u ∈ A) : u ∈ cluster G A u :=
  mem_filter.mpr ⟨hu,SimpleGraph.Reachable.refl _⟩

theorem mem_cluster : w ∈ cluster G A u ↔
    w ∈ A ∧ (remaining G A).Reachable u w := mem_filter

theorem cluster_eq (hu : u ∈ cluster G A w) : cluster G A w = cluster G A u := by
  have h := (mem_filter.mp hu).2
  ext b
  simp only [cluster,mem_filter]
  exact and_congr_right fun _ => ⟨fun hb => h.symm.trans hb,fun hb => h.trans hb⟩


end Residual
open Residual
namespace Region
variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Bands c x} (R : Region d)
  {A B U : Piece n} {a b : Fin n}

theorem graph_connected : connectedOn R.graph R.children := by
  intro A hA B hB
  obtain ⟨ha,hap⟩ := R.mem_children.mp hA
  obtain ⟨hb,hbp⟩ := R.mem_children.mp hB
  obtain ⟨a,hua⟩ := ha.nonempty
  obtain ⟨b,hvb⟩ := hb.nonempty
  let M := Exposure.remaining R.graph R.children
  have hr := R.upper.reach (hap hua) (hbp hvb)
  have hit : ∃ C ∈ R.children, b ∈ C ∧ M.Reachable A C := by
    refine propagate_reachable hr
      (fun v => ∃ C ∈ R.children, v ∈ C ∧ M.Reachable A C)
      ⟨A,hA,hua,SimpleGraph.Reachable.refl _⟩ ?_
    rintro u v ⟨C,hC,hu,hr⟩ huv
    obtain ⟨D,hD,hv⟩ := R.children_cover
      (R.upper.absorb ((R.mem_children.mp hC).2 hu) huv.reachable)
    refine ⟨D,hD,hv,?_⟩
    by_cases he : C = D
    · exact he ▸ hr
    have h : M.Adj C D :=
      ⟨⟨he,s(u,v),mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,u,hu,v,hv,rfl⟩,(edgeGraph_adj.mp huv).1⟩⟩,hC,hD⟩
    exact hr.trans h.reachable
  obtain ⟨C,hC,hb',hr⟩ := hit
  have he : C = B := by
    by_contra hn
    exact disjoint_left.mp (R.children_disjoint hC hB hn) hb' hvb
  exact he ▸ hr


theorem one_cluster : (clusters R.graph R.children).card = 1 := by
  have hn : R.children.Nonempty := card_pos.mp ((by decide : 0 < 2).trans_le R.two_children)
  have he : clusters R.graph R.children = {R.children} := by
    have hc (A) (ha : A ∈ R.children) : cluster R.graph R.children A = R.children :=
      by
        ext B
        exact mem_cluster.trans (and_iff_left_of_imp (R.graph_connected A ha B))
    ext P
    rw [clusters,mem_image,mem_singleton]
    refine ⟨fun ⟨A,ha,h⟩ => h.symm.trans (hc A ha),fun h => ?_⟩
    obtain ⟨A,ha⟩ := hn
    exact ⟨A,ha,(hc A ha).trans h.symm⟩
  rw [he,card_singleton]

namespace Step
variable {R : Region d} {s : Step n}

def increase (s : Step n) (R : Region d) :=
  (clusters R.graph s.rest).card - (clusters R.graph s.live).card

theorem Available.touched (h : s.Available R) (ha : A ∈ s.live) :
    ∃ B ∈ s.rest, cluster R.graph s.live B = cluster R.graph s.live A := by
  by_cases hh : A ∈ s.ends
  · have aux (D : Piece n) (hD : D ∈ s.live) (h' : ∃ B ∈ s.C, R.graph.Adj D B) :
        ∃ B ∈ s.rest, cluster R.graph s.live B = cluster R.graph s.live D := by
      obtain ⟨B,hB,hDB⟩ := h'
      have hr := h.C_sub hB
      have he : (Exposure.remaining R.graph s.live).Adj D B := ⟨hDB,hD,s.rest_sub hr⟩
      exact ⟨B,hr,(cluster_eq (mem_cluster.mpr ⟨s.rest_sub hr,he.reachable⟩)).symm⟩
    rcases mem_insert.mp hh with rfl|hh
    · exact aux _ h.left h.touchU
    · rw [mem_singleton.mp hh]; exact aux _ h.right h.touchV
  exact ⟨A,rest_iff.mpr ⟨ha,hh⟩,rfl⟩

def previous (R : Region d) (s : Step n) (D : Finset (Piece n)) :=
  if h : D.Nonempty then cluster R.graph s.live h.choose else ∅

theorem previous_eq (h : A ∈ s.rest) :
    previous R s (cluster R.graph s.rest A) = cluster R.graph s.live A := by
  have hn : (cluster R.graph s.rest A).Nonempty := ⟨A,cluster_self _ h⟩
  rw [previous,dite_eq_left hn]
  obtain ⟨hv,hr⟩ := mem_cluster.mp hn.choose_spec
  exact (cluster_eq (mem_cluster.mpr ⟨s.rest_sub hv,hr.mono (Exposure.remaining_mono _ s.rest_sub)⟩)).symm

theorem Available.previous_image (h : s.Available R) :
    (clusters R.graph s.rest).image (previous R s) = clusters R.graph s.live := by
  rw [clusters,image_image]
  ext D
  rw [clusters,mem_image,mem_image]
  constructor
  · rintro ⟨A,ha,rfl⟩
    exact ⟨A,s.rest_sub ha,(previous_eq ha).symm⟩
  · rintro ⟨A,ha,rfl⟩
    obtain ⟨B,hb,he⟩ := h.touched ha
    exact ⟨B,hb,(previous_eq hb).trans he⟩

theorem Available.count (h : s.Available R) :
    (clusters R.graph s.rest).card = (clusters R.graph s.live).card + s.increase R := by
  have hh : (clusters R.graph s.live).card ≤ (clusters R.graph s.rest).card := by
    rw [← h.previous_image]
    exact card_image_le
  unfold increase
  omega

theorem Available.single (h : s.Available R) (hz : s.increase R = 0) (ha : A ∈ s.rest)
    (ht : B ∈ s.ends) (hadj : R.graph.Adj A B) : A ∈ s.C := by
  have hi : Set.InjOn (previous R s) (clusters R.graph s.rest) := by
    apply card_image_iff.mp
    rw [h.previous_image,h.count,hz,add_zero]
  obtain ⟨C,_,he⟩ := h.comp
  have hb : ∃ V ∈ s.C, R.graph.Adj B V := by
    rcases mem_insert.mp ht with rfl|hh
    · exact h.touchU
    · rw [mem_singleton.mp hh]; exact h.touchV
  obtain ⟨V,hv,hb⟩ := hb
  have hl := s.rest_sub (h.C_sub hv)
  have hr : (Exposure.remaining R.graph s.live).Adj B V :=
    ⟨hb,ends_sub h ht,hl⟩
  have ht' : (Exposure.remaining R.graph s.live).Adj A B :=
    ⟨hadj,s.rest_sub ha,ends_sub h ht⟩
  have heq : cluster R.graph s.rest A = cluster R.graph s.rest V := by
    refine hi (mem_image_of_mem _ ha) (mem_image_of_mem _ (h.C_sub hv)) ?_
    rw [previous_eq ha,previous_eq (h.C_sub hv)]
    exact cluster_eq (mem_cluster.mpr ⟨hl,ht'.reachable.trans hr.reachable⟩)
  have hVC : s.C = cluster R.graph s.rest V := by
    rw [he] at hv ⊢
    exact cluster_eq (show V ∈ cluster R.graph s.rest C from hv)
  rw [hVC,← heq]
  exact cluster_self _ ha

end Step
namespace Schedule
variable {R : Region d} {W : Finset (Piece n)} (q : Schedule R W)

theorem first (hne : q.steps.Nonempty) :
    ∃ s ∈ q.steps, s.live = W ∧ ∃ tail : Schedule R s.rest,
      tail.final = q.final ∧ tail.steps = q.steps.erase s := by
  obtain ⟨s,hs,hmax⟩ := q.steps.exists_max_image (fun s => s.live.card) hne
  have hrest (t) (ht : t ∈ q.steps.erase s) : t.live ⊆ s.rest := by
    obtain ⟨hne,ht⟩ := mem_erase.mp ht
    rcases q.order s hs t ht hne.symm with h|h
    · exact h
    · exact (((card_le_card h).trans_lt (card_lt_card
        (Step.rest_strict (q.selected t ht).toAvailable))).not_ge (hmax t ht)).elim
  have hW : s.live = W := by
    refine Subset.antisymm (q.initial s hs) fun U hU => ?_
    rcases q.cover U hU with hf|⟨t,ht,hu⟩
    · exact s.rest_sub (q.after s hs hf)
    by_cases hh : t = s
    · subst t; exact Step.ends_sub (q.selected s hs).toAvailable hu
    exact s.rest_sub (hrest t (mem_erase.mpr ⟨hh,ht⟩)
      (Step.ends_sub (q.selected t ht).toAvailable hu))
  refine ⟨s,hs,hW,⟨q.steps.erase s,q.final,fun t ht => q.selected _ (mem_erase.mp ht).2,
    hrest,q.after s hs,fun t ht => q.after _ (mem_erase.mp ht).2,
    fun t ht u hu => q.order t (mem_erase.mp ht).2 u (mem_erase.mp hu).2,?_⟩,rfl,rfl⟩
  intro U hU
  rcases q.cover U (hW ▸ s.rest_sub hU) with hf|⟨t,ht,hu⟩
  · exact .inl hf
  exact .inr ⟨t,mem_erase.mpr ⟨fun h => (Step.rest_iff.mp hU).2 (h ▸ hu),ht⟩,hu⟩

theorem telescope (f : Finset (Piece n) → ℝ) :
    (∑ s ∈ q.steps, (f s.rest - f s.live)) = f q.final - f W := by
  suffices aux : ∀ S : Finset (Step n), ∀ {W} (p : Schedule R W), p.steps = S →
      (∑ s ∈ S, (f s.rest - f s.live)) = f p.final - f W by exact aux q.steps q rfl
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro W p he
    by_cases hn : p.steps.Nonempty
    · obtain ⟨s,hs,hW,t,hf,ht⟩ := p.first hn
      subst S
      have hh := ih _ (erase_ssubset hs) t ht
      rw [← add_sum_erase _ _ hs,hh,hW,hf]
      ring
    · have h : p.final = W := Subset.antisymm p.final_sub
        fun U hu => (p.cover U hu).resolve_right fun ⟨s,hs,_⟩ => hn ⟨s,hs⟩
      rw [← he,not_nonempty_iff_eq_empty.mp hn,h,sum_empty,sub_self]

variable (q : Schedule R R.children)

def pieces := clusters R.graph q.final

theorem piece_count : (q.pieces.card : ℝ) = 1 + ∑ s ∈ q.steps, (s.increase R : ℝ) := by
  have h := q.telescope (fun A => (clusters R.graph A).card)
  rw [R.one_cluster,Nat.cast_one] at h
  have hh : (∑ s ∈ q.steps, ((clusters R.graph s.rest).card -
      ((clusters R.graph s.live).card : ℝ))) = ∑ s ∈ q.steps, (s.increase R : ℝ) := by
    refine sum_congr rfl fun s hs => ?_
    rw [(q.selected s hs).toAvailable.count,Nat.cast_add]
    ring
  unfold pieces
  linarith only [hh,h]

theorem final_nonempty : q.final.Nonempty := by
  by_contra hn
  have h : q.pieces = ∅ := by simp [pieces,clusters,not_nonempty_iff_eq_empty.mp hn]
  have he := q.piece_count
  rw [h,card_empty,Nat.cast_zero] at he
  have h' : 0 ≤ ∑ s ∈ q.steps, (s.increase R : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith

end Schedule
end Region
end Reservations.Bands
