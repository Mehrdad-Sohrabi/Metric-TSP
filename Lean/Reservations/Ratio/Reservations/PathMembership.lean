import Reservations.PathCycleLedger

/-! # Counting the blocks at a surviving child -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Exposure
variable {A B C D : Finset (Piece n)} {s t : Step n}

def memberOf (U : Piece n) := q.blocks.blocks.filter fun J => U ∈ J
def frequency (U : Piece n) := (q.memberOf U).card
def joints := q.final.filter fun U => 2 ≤ q.frequency U

theorem member_iff : J ∈ q.memberOf U ↔ J ∈ q.blocks.blocks ∧ U ∈ J := mem_filter

theorem only_private (hj : J ∈ q.blocks.blocks) (hu : U ∈ J \ q.joints) :
    q.memberOf U = {J} := by
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
  have h : (q.memberOf U).card ≤ 1 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun hh => hn (mem_filter.mpr ⟨q.blocks.sub _ hj hu,hh⟩)))
  have hm : J ∈ q.memberOf U := q.member_iff.mpr ⟨hj,hu⟩
  exact Subset.antisymm (fun B hb => mem_singleton.mpr
    (card_le_one.mp h _ hb _ hm)) (singleton_subset_iff.mpr hm)

theorem frequency_pos (hj : J ∈ q.blocks.blocks) (hu : U ∈ J) : 0 < q.frequency U :=
  card_pos.mpr ⟨J,q.member_iff.mpr ⟨hj,hu⟩⟩

theorem frequency_one (hj : J ∈ q.blocks.blocks) (hu : U ∈ J \ q.joints) :
    q.frequency U = 1 := by rw [frequency,q.only_private hj hu,card_singleton]

theorem private_neighbors (hj : J ∈ q.blocks.blocks) (hu : U ∈ J \ q.joints) :
    q.neighbors U ⊆ J := by
  intro V hv
  obtain ⟨hv,ha⟩ := q.neighbors_mem hv
  obtain ⟨B,hb,hu',hv'⟩ := q.blocks.cover _ (q.blocks.sub _ hj (mem_sdiff.mp hu).1) _ hv ha
  have hh := q.member_iff.mpr ⟨hb,hu'⟩
  rw [q.only_private hj hu,mem_singleton] at hh
  exact hh ▸ hv'

theorem ordinary_private (hj : J ∈ q.blocks.blocks) (hu : U ∈ J) (ho : U ∈ q.ordinary) :
    U ∈ J \ q.joints := by
  refine mem_sdiff.mpr ⟨hu,fun hh => ?_⟩
  have hs : q.memberOf U ⊆ {J} := by
    intro B hb
    obtain ⟨hb,hu'⟩ := q.member_iff.mp hb
    exact mem_singleton.mpr (q.ordinary_unique hb hj hu' hu ho)
  have ht := card_le_card hs
  rw [card_singleton] at ht
  exact (by decide : ¬2 ≤ 1) ((mem_filter.mp hh).2.trans ht)

theorem neighbors_absent (hz : q.frequency U = 0) (hu : U ∈ q.final) :
    q.neighbors U = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun V hv => ?_
  obtain ⟨hv,ha⟩ := q.neighbors_mem hv
  obtain ⟨B,hb,hu',_⟩ := q.blocks.cover _ hu _ hv ha
  exact (q.frequency_pos hb hu').ne' hz

theorem full_block (hj : J ∈ q.blocks.blocks) (hf : q.final ⊆ J) (hb : B ∈ q.blocks.blocks) :
    B = J := by
  by_contra hne
  have h := q.blocks.meet _ hb _ hj hne
  rw [inter_eq_left.mpr ((q.blocks.sub _ hb).trans hf)] at h
  exact (by decide : ¬2 ≤ 1) ((q.blocks.size_two hb).trans h)

theorem no_others (hj : J ∈ q.blocks.blocks) (hf : q.final ⊆ J) : J ∩ q.joints = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun U hu => ?_
  have hs : q.memberOf U ⊆ {J} := fun _ hb =>
    mem_singleton.mpr (q.full_block hj hf (q.member_iff.mp hb).1)
  have ht := card_le_card hs
  rw [card_singleton] at ht
  exact (by decide : ¬2 ≤ 1) ((mem_filter.mp (mem_inter.mp hu).2).2.trans ht)

theorem private_connected (hj : J ∈ q.cyclic) (hu : U ∈ J \ q.joints) :
    connectedOn R.graph ((cluster R.graph q.final U).erase U) := by
  obtain ⟨h,hb⟩ := mem_filter.mp hj
  have hm := (mem_sdiff.mp hu).1
  have hf := q.blocks.sub _ h hm
  have hs : J ⊆ cluster R.graph q.final U := fun V hv =>
    mem_cluster.mpr ⟨q.blocks.sub _ h hv,(hb.connected _ hm _ hv).mono
      (remaining_mono _ (q.blocks.sub _ h))⟩
  let C := cluster R.graph q.final U
  have hc : connectedOn R.graph C := cluster_connected R.graph hf
  have toN (V) (hv : V ∈ C.erase U) : ∃ W ∈ J.erase U,
      (remaining R.graph (C.erase U)).Reachable V W := by
    obtain ⟨W,hw,ha,hr⟩ := neighbor_of_reachable R.graph C hv
      (hc _ (mem_erase.mp hv).2 _ (cluster_self _ hf))
    have hw' : W ∈ q.final := (mem_cluster.mp (mem_erase.mp hw).2).1
    exact ⟨W,mem_erase.mpr ⟨(mem_erase.mp hw).1,
      q.private_neighbors h hu (mem_filter.mpr ⟨hw',ha⟩)⟩,hr⟩
  intro V hv W hw
  obtain ⟨A,ha,hv⟩ := toN V hv
  obtain ⟨B,hb',hw⟩ := toN W hw
  exact hv.trans (((hb.erase _ hm _ ha _ hb').mono
    (remaining_mono _ (erase_subset_erase _ hs))).trans hw.symm)

end Reservations.Bands.Region.Schedule
