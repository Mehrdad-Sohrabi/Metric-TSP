import Reservations.PairIncrements

/-!
# Contacts of an unexposed final nonarticulation
An anchor is one final neighbor. Nonexposure says every lost neighbor
could still reach that anchor just before deletion, avoiding the tested
vertex. Final neighbors reach it in the final graph without that vertex.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Price.Exposure
set_option maxHeartbeats 1300000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {s t : Step n} {A B v a : Piece n} {q : Schedule R R.children}

structure Safe (q : Schedule R R.children) (v a : Piece n) : Prop where
  final : v ∈ q.final
  anchor : a ∈ q.final
  edge : R.graph.Adj v a
  stable : ∀ B ∈ q.final, R.graph.Adj v B →
    (remaining R.graph (q.final.erase v)).Reachable a B
  lost : ∀ t ∈ q.steps, ∀ B ∈ t.ends, R.graph.Adj v B →
    (remaining R.graph (t.live.erase v)).Reachable a B

namespace Safe

theorem other (h : q.Safe v a) (hs : s ∈ q.steps) (hb : B ∈ s.rest) (hadj : R.graph.Adj v B) :
    (remaining R.graph (s.rest.erase v)).Reachable a B := by
  rcases q.cover B (q.initial s hs (s.rest_sub hb)) with hf|⟨t,ht,hb'⟩
  · exact (h.stable B hf hadj).mono (remaining_mono _ (erase_subset_erase _ (q.after _ hs)))
  have hst : s ≠ t := fun he => (Step.rest_iff.mp hb).2 (he.symm ▸ hb')
  rcases q.order s hs t ht hst with h'|h'
  · exact (h.lost t ht B hb' hadj).mono (remaining_mono _ (erase_subset_erase _ h'))
  exact ((Step.rest_iff.mp (h' (s.rest_sub hb))).2 hb').elim

theorem partner (h : q.Safe v a) (hs : s ∈ q.steps) (ha : A ∈ s.ends)
    (hadj : R.graph.Adj v A) :
    ∃ w ∈ s.ends, R.graph.Adj v w ∧
    ∃ D : Finset (Piece n), (Step.mk s.live v w D).Available R ∧
      ∀ B ∈ s.live, B ≠ w → R.graph.Adj v B → B ∈ D := by
  have hA : ∃ B ∈ s.ends, A ≠ B ∧ R.graph.Adj A B ∧ ∀ U ∈ s.ends, U = A ∨ U = B := by
    have he := (q.selected s hs).adj
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨s.V,mem_insert_of_mem (mem_singleton_self _),he.ne,he,fun U hu => by
        simpa only [Step.ends,mem_insert,mem_singleton] using hu⟩
    · rw [mem_singleton.mp ha]
      exact ⟨s.U,mem_insert_self _ _,he.ne.symm,he.symm,fun U hu => by
        simpa only [Step.ends,mem_insert,mem_singleton,or_comm] using hu⟩
  obtain ⟨B,hB,_,hAB,hen⟩ := hA
  have ha' : a ∈ s.live.erase v :=
    mem_erase.mpr ⟨h.edge.ne.symm,s.rest_sub (q.after s hs h.anchor)⟩
  have hn (U) (hu : U ∈ s.ends) : a ≠ U := fun he =>
    q.end_not_final hs hu (he ▸ h.anchor)
  obtain ⟨w,hw,hvw,hwa,hwt,hot,hvt⟩ := Incidence.contact_component R.graph
    (s.live.erase v) ha' (hn _ ha) (hn _ hB) hadj h.edge hAB (h.lost _ hs _ ha hadj)
  have we : w ∈ s.ends := hw.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hB)
  let D := component R.graph (s.live.erase v) w a
  have hg : (Step.mk s.live v w D).Available R :=
    ⟨q.initial s hs,s.rest_sub (q.after s hs h.final),
      Step.ends_sub (q.selected s hs).toAvailable we,hvw,
      ⟨a,(mem_component.mp hwa).1,rfl⟩,hvt,hwt⟩
  refine ⟨w,we,hvw,D,hg,?_⟩
  intro U hu hU h'
  by_cases hE : U ∈ s.ends
  · exact hot U (hen _ hE) hU h'
  have hr := h.other hs (Step.rest_iff.mpr ⟨hu,hE⟩) h'
  have hsub : s.rest.erase v ⊆ (s.live.erase v).erase w := by
    intro X hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨fun he => (Step.rest_iff.mp hx).2 (he.symm ▸ we),
      mem_erase.mpr ⟨hne,s.rest_sub hx⟩⟩
  exact mem_component.mpr ⟨mem_erase.mpr ⟨hU,mem_erase.mpr ⟨h'.ne.symm,hu⟩⟩,
    hr.mono (remaining_mono _ hsub)⟩

end Safe

theorem alternative_cost (hx : x ∈ subtourLP n) (hv : v ∈ q.final)
    {L D : Finset (Piece n)} {w : Piece n} (hg : (Step.mk L v w D).Available R)
    (hD : ∀ B ∈ L, B ≠ w → R.graph.Adj v B → B ∈ D) :
    (Incidence.attempt x v w (D.biUnion id)).b ≤ q.time v L ∧
    (Incidence.attempt x v w (D.biUnion id)).x + (Incidence.attempt x v w (D.biUnion id)).b ≤
      q.time v L + q.visible v w := by
  have hd : D ⊆ L.erase w := by
    intro B hb
    obtain ⟨hn,hb⟩ := mem_erase.mp (hg.C_sub hb)
    exact mem_erase.mpr ⟨hn,(mem_erase.mp hb).2⟩
  have hs : (∑ B ∈ L.erase w, q.visible v B) ≤ pairSum x v (D.biUnion id) := by
    have h₁ : (∑ B ∈ D, q.visible v B) = ∑ B ∈ L.erase w, q.visible v B := by
      refine sum_subset hd fun B hb hn => q.visible_zero ?_
      exact fun h => hn (hD B (mem_erase.mp hb).2 (mem_erase.mp hb).1 h)
    have hd' : D ⊆ R.children := hd.trans ((erase_subset _ _).trans hg.sub)
    rw [← h₁,← R.union_mass v hd']
    exact sum_le_sum fun _ ha => q.visible_le hx hv (hd' ha)
  have he := add_sum_erase L (q.visible v) hg.right
  have h₁ := q.visible_le hx hv (hg.sub hg.right)
  simp only [time,Incidence.attempt,Incidence.outsideMass]
  constructor <;> linarith only [hs,he,h₁]

theorem link_to_end (hx : x ∈ subtourLP n) (v : Piece n) (ha : A ∈ s.ends) :
    R.link A v ≤ R.load s v := by
  rw [load]
  rcases mem_insert.mp ha with rfl|ha
  · exact le_add_of_nonneg_right (R.link_nn hx _ _)
  · rw [mem_singleton.mp ha]
    exact le_add_of_nonneg_left (R.link_nn hx _ _)

theorem time_le_loss (q : Schedule R R.children) (hx : x ∈ subtourLP n)
    (v : Piece n) {L : Finset (Piece n)} (hl : q.final ⊆ L) :
    q.time v L ≤ q.loss v := by
  rw [← q.time_final]
  unfold time
  refine sub_le_sub_left (sum_le_sum_of_subset_of_nonneg hl ?_) _
  intro B _ _
  unfold visible
  split
  · exact pairSum_nonneg hx.1 _ _
  · exact R.link_nn hx _ _

theorem Safe.contact (h : q.Safe v a) (hx : x ∈ subtourLP n) (hq : q.Full)
    (hv : cutSum x v - 2 ≤ Incidence.paperPolicy.y) (hs : s ∈ q.steps)
    (ht : q.time v s.live ≤ Incidence.paperPolicy.θ)
    (ha : A ∈ s.ends) (hadj : R.graph.Adj v A) :
    ∃ w ∈ s.ends, R.graph.Adj v w ∧
      1-(s.trial x).z ≤ q.time v s.live + R.link w v ∧ R.link w v ≤ R.load s v := by
  obtain ⟨w,hw,hadj,D,hg,hD⟩ := h.partner hs ha hadj
  have hmem : Incidence.attempt x v w (D.biUnion id) ∈ Step.pool R s.live :=
    (Step.mem_pool R s.live _).mpr ⟨⟨s.live,v,w,D⟩,rfl,hg,rfl⟩
  have hl : cutSum x w - 2 ≤ (s.trial x).large := by
    rcases mem_insert.mp hw with rfl|hw
    · exact le_max_left _ _
    · rw [mem_singleton.mp hw]; exact le_max_right _ _
  obtain ⟨hb,hm⟩ := alternative_cost hx h.final hg hD
  rw [q.at_end v hs hw] at hm
  exact ⟨w,hw,hadj,Incidence.contact_bound (hq.1 _ hs).2 hmem hv hl ht hb hm,
    link_to_end hx v hw⟩


theorem Safe.increase_contact (h : q.Safe v a) (hx : x ∈ subtourLP n) (hq : q.Full)
    (hv : cutSum x v - 2 ≤ Incidence.paperPolicy.y) (hs : s ∈ q.steps)
    (hr : 0 < q.rise Incidence.paperPolicy.θ v s) :
    ∃ w ∈ s.ends, R.graph.Adj v w ∧
      1-(s.trial x).z ≤ q.time v s.live + R.link w v ∧ R.link w v ≤ R.load s v ∧
      ((s.trial x).z < 1-Incidence.paperPolicy.θ →
      q.rise Incidence.paperPolicy.θ v s ≤
        Incidence.odds Incidence.paperPolicy.θ*(s.trial x).z - q.time v s.live ∧
      Incidence.odds Incidence.paperPolicy.θ*(s.trial x).z - q.time v s.live ≤
        Incidence.alpha Incidence.paperPolicy.θ (s.trial x).z*R.link w v -
        (1-Incidence.alpha Incidence.paperPolicy.θ (s.trial x).z)*q.time v s.live) := by
  have hn := Incidence.paperPolicy.theta_nn
  have hl := Incidence.paperPolicy.theta_lt
  have hm := R.load_nn hx s v
  have ht := Incidence.positive_increase hn hl hm hr
  have he : ∃ A ∈ s.ends, R.graph.Adj v A := by
    by_contra bad
    have hu : ¬R.graph.Adj s.U v := fun hh => bad ⟨s.U,mem_insert_self _ _,hh.symm⟩
    have hw : ¬R.graph.Adj s.V v := fun hh => bad ⟨s.V,mem_insert_of_mem
      (mem_singleton_self _),hh.symm⟩
    simp [rise,load,R.link_zero hu,R.link_zero hw,Incidence.increase] at hr
  obtain ⟨A,ha,hA⟩ := he
  obtain ⟨w,hw,hw',hc,hc'⟩ := h.contact hx hq hv hs ht.le ha hA
  have hz : 0 ≤ (s.trial x).z := Incidence.paperPolicy.nonneg.trans
    ((Incidence.paperPolicy.threshold_min _).trans (q.selected s hs).eligible.2.2)
  exact ⟨w,hw,hw',hc,hc',fun hh => Incidence.increase_bound hn hl hm hr hz hh hc hc'⟩

/-- In particular any attachment to an ordinary child forces a large
rate even if the connecting label has zero LP mass. -/
theorem Safe.ordinary_contact (h : q.Safe v a) (hx : x ∈ subtourLP n) (hq : q.Full)
    (hv : cutSum x v - 2 ≤ Incidence.paperPolicy.y) (hs : s ∈ q.steps)
    (hl : q.loss v ≤ Incidence.paperPolicy.θ)
    (ha : A ∈ s.ends) (hadj : R.graph.Adj v A) :
    1-Incidence.paperPolicy.θ ≤ (s.trial x).z := by
  have ht := (q.time_le_loss hx v ((q.after _ hs).trans s.rest_sub)).trans hl
  obtain ⟨w,_,_,hc,hc'⟩ := h.contact hx hq hv hs ht ha hadj
  linarith only [hc,hc',q.time_step v hs,q.time_le_loss hx v (q.after _ hs),hl]

end Reservations.Bands.Region.Schedule
