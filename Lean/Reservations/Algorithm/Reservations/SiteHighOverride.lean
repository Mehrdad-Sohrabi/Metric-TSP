import Reservations.SitePaper

/-! # The sole small member at a high site (pair:inc, pair:high)
The priority rule rules out every competing pair of small children
of rate at least κ₀. For a specified small endpoint we allow the
other endpoint to disappear from the competing principal component.
Its interval mass is charged to the effective prior incidence.
-/
noncomputable section
namespace Reservations.Incidence
open Finset Classical
set_option maxHeartbeats 1100000

theorem high_competitor {k : Policy} {pool : Finset Trial} {a j : Trial}
    (hs : Selected k pool a) (hh : k.fH ≤ a.z) (hl : k.y < a.large)
    (hj : j ∈ pool) (hu : j.left ≤ k.y) (hv : j.right ≤ k.y) (hb : j.b ≤ k.θ) :
    1-k.κ₀ < j.x+j.b := by
  by_contra! bad
  have hz : k.κ₀ ≤ j.z := by unfold Trial.z; linarith only [bad]
  have hj' : j.large ≤ k.y := max_le hu hv
  have he : j.eligible k := by
    refine ⟨.inl hu,hb,?_⟩
    rw [Policy.threshold,ite_eq_left (hj'.trans k.small)]
    exact k.ordered.trans hz
  have ht : (∃ i ∈ pool, i.eligible k ∧ k.fH ≤ i.z) ∧
      (∃ i ∈ pool, i.eligible k ∧ i.preferred k) :=
    ⟨⟨a,hs.1,hs.2.1,hh⟩,⟨j,hj,he,hj',hz⟩⟩
  have h := hs.2.2
  rw [ite_eq_left ht] at h
  exact hl.not_ge h.1.1

end Reservations.Incidence

namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Price.Exposure Incidence
set_option maxHeartbeats 1650000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {s : Step n} {U V v a : Piece n}

theorem Safe.specified (h : q.Safe v a) (hs : s ∈ q.steps) (hu : U ∈ s.ends)
    (hadj : R.graph.Adj v U) :
    ∃ D, (Step.mk s.live v U D).Available R ∧
      ∀ B ∈ s.rest, R.graph.Adj v B → B ∈ D := by
  have ha : a ∈ s.live.erase v :=
    mem_erase.mpr ⟨h.edge.ne.symm,s.rest_sub (q.after s hs h.anchor)⟩
  have hn : a ≠ U := fun he => q.end_not_final hs hu (he ▸ h.anchor)
  have ha' := mem_erase.mpr ⟨hn,ha⟩
  obtain ⟨b,hb,hab,hr⟩ := neighbor_of_reachable R.graph (s.live.erase v) ha'
    (h.lost _ hs _ hu hadj)
  let D := component R.graph (s.live.erase v) U a
  have hm : a ∈ D := mem_component.mpr ⟨ha',SimpleGraph.Reachable.refl _⟩
  refine ⟨D,⟨q.initial s hs,s.rest_sub (q.after s hs h.final),
    Step.ends_sub (q.selected s hs).toAvailable hu,hadj,⟨a,ha',rfl⟩,⟨a,hm,h.edge⟩,
    ⟨b,mem_component.mpr ⟨hb,hr⟩,hab⟩⟩,?_⟩
  intro B hB hVB
  have hsub : s.rest.erase v ⊆ (s.live.erase v).erase U := by
    intro W hW
    obtain ⟨hne,hw⟩ := mem_erase.mp hW
    exact mem_erase.mpr ⟨fun he => (Step.rest_iff.mp hw).2 (he.symm ▸ hu),
      mem_erase.mpr ⟨hne,s.rest_sub hw⟩⟩
  exact mem_component.mpr ⟨hsub (mem_erase.mpr ⟨hVB.ne.symm,hB⟩),
    (h.other hs hB hVB).mono (remaining_mono _ hsub)⟩

theorem Safe.small_total (h : q.Safe v a) (hx : x ∈ subtourLP n)
    (hq : q.Full) (hs : s ∈ q.steps) (hu : U ∈ s.ends)
    (hh : paperPolicy.fH ≤ (s.trial x).z) (hl : paperPolicy.y < (s.trial x).large)
    (hv : cutSum x v-2 ≤ paperPolicy.y) (hU : cutSum x U-2 ≤ paperPolicy.y)
    (hadj : R.graph.Adj v U)
    (ht : q.time v s.live + R.load s v - R.link U v ≤ thresholdQ) :
    1-paperPolicy.κ₀ < q.time v s.live + R.load s v := by
  obtain ⟨D,hg,hd⟩ := h.specified hs hu hadj
  let j := Incidence.attempt x v U (D.biUnion id)
  have hmem : j ∈ Step.pool R s.live :=
    (Step.mem_pool R s.live _).mpr ⟨⟨s.live,v,U,D⟩,rfl,hg,rfl⟩
  have sub : D ⊆ R.children := hg.C_sub.trans ((Step.mk s.live v U D).rest_sub.trans hg.sub)
  have hEq : (∑ B ∈ s.rest ∩ D, q.visible v B) = ∑ B ∈ s.rest, q.visible v B := by
    refine sum_subset inter_subset_left fun B hb hn => q.visible_zero ?_
    exact fun e => hn (mem_inter.mpr ⟨hb,hd B hb e⟩)
  have hle : (∑ B ∈ s.rest, q.visible v B) ≤ pairSum x v (D.biUnion id) := by
    rw [← hEq,← R.union_mass v sub]
    exact (sum_le_sum (fun B hb => q.visible_le hx h.final (sub (mem_inter.mp hb).2))).trans
      (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => pairSum_nonneg hx.1 _ _))
  have hxj : R.link U v ≤ j.x := by
    have hh := q.visible_le hx h.final ((q.selected s hs).sub
      (Step.ends_sub (q.selected s hs).toAvailable hu))
    rw [q.at_end v hs hu] at hh
    exact hh
  have hj : j.x+j.b ≤ q.time v s.live + R.load s v := by
    rw [← q.time_step v hs]
    unfold j attempt outsideMass time
    linarith only [hle]
  have hb : j.b ≤ paperPolicy.θ := by linarith only [ht,hj,hxj]
  exact (high_competitor (hq.1 _ hs).2 hh hl hmem hv hU hb).trans_le hj

/-- Below the large-rate jump the single contact supplied by the
nonexposure lemma suffices. If that contact is small, use κ₀. -/
theorem Safe.high_choice (h : q.Safe v a) (hx : x ∈ subtourLP n)
    (hq : q.Full) (hs : s ∈ q.steps) (he : s.ends = {U,V})
    (hh : paperPolicy.fH ≤ (s.trial x).z) (hl : paperPolicy.y < (s.trial x).large)
    (hv : cutSum x v-2 ≤ paperPolicy.y) (hU : cutSum x U-2 ≤ paperPolicy.y)
    (ht : q.time v s.live ≤ thresholdQ) {B} (hb : B ∈ s.ends) (hadj : R.graph.Adj v B) :
    (R.graph.Adj v U ∧ 1-paperPolicy.κ₀ ≤ q.time v s.live + R.link U v) ∨
    (R.graph.Adj v V ∧ 1-(s.trial x).z ≤ q.time v s.live + R.link V v) := by
  obtain ⟨w,hw,hadj,D,hg,hD⟩ := h.partner hs hb hadj
  have hmem : attempt x v w (D.biUnion id) ∈ Step.pool R s.live :=
    (Step.mem_pool R s.live _).mpr ⟨⟨s.live,v,w,D⟩,rfl,hg,rfl⟩
  obtain ⟨h₁,h₂⟩ := alternative_cost hx h.final hg hD
  rw [q.at_end v hs hw] at h₂
  have hw' : cutSum x w - 2 ≤ (s.trial x).large := by
    rcases mem_insert.mp hw with rfl|hw
    · exact le_max_left _ _
    · rw [mem_singleton.mp hw]; exact le_max_right _ _
  rw [he] at hw
  rcases mem_insert.mp hw with rfl|hw
  · exact .inl ⟨hadj,(high_competitor (hq.1 _ hs).2 hh hl hmem hv hU
      (h₁.trans ht)).le.trans h₂⟩
  rw [mem_singleton.mp hw] at hadj h₂ hmem h₁ hw'
  exact .inr ⟨hadj,contact_bound (hq.1 _ hs).2 hmem hv hw' ht h₁ h₂⟩

end Reservations.Bands.Region.Schedule
