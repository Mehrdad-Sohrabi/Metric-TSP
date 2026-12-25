import Reservations.PathPrivateTerminal

/-!
# Lemma 6.2, singleton witnesses

The last removal touching each former side at an isolated final child
gives a witness. Different former sides give different removal steps.
Thus an isolated original articulation obtains two independent units.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Exposure
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n} {U V S T : Piece n} {J : Finset (Piece n)}

def allWitnesses : SiteWitnesses q where
  chosen s := (q.witnesses s).filter fun U => ¬ ∃ a, q.Safe U a
  valid _ _ _ hu := q.witnesses_mem.mp (mem_filter.mp hu).1
  unprotected _ _ _ hu := (mem_filter.mp hu).2

def chosenAt (U : Piece n) := q.steps.filter fun s => U ∈ q.allWitnesses.chosen s
def witnessPay (U : Piece n) := ∑ s ∈ q.chosenAt U, SiteWitnesses.supplement R s U

theorem witnessPay_nn (U) : 0 ≤ q.witnessPay U :=
  sum_nonneg fun _ _ => le_max_left _ _

theorem witnessed_unit (hx : x ∈ subtourLP n) (hu : U ∈ q.final) (h : (q.chosenAt U).Nonempty) :
    1 + R.outer U ≤ q.loss U + q.witnessPay U := by
  have ha : (1:ℝ) ≤ (q.chosenAt U).card := by exact_mod_cast card_pos.mpr h
  exact (add_le_add ha le_rfl).trans (q.allWitnesses.child_payment hx hu)

theorem witnessPay_bound (hx : x ∈ subtourLP n) (hu : U ∈ q.final) :
    q.retainedSupplement U ≤ q.witnessPay U := by
  rw [retainedSupplement]
  split
  next h =>
    obtain ⟨s,hs,hw⟩ := q.witness_found h
    have hm : (q.chosenAt U).Nonempty :=
      ⟨s,mem_filter.mpr ⟨hs,mem_filter.mpr ⟨q.witnesses_mem.mpr hw,h.2⟩⟩⟩
    exact max_le (q.witnessPay_nn _) (by linarith only [q.witnessed_unit hx hu hm])
  exact q.witnessPay_nn _

def originalSide (R : Region d) (U S T : Piece n) :=
  (remaining R.graph (R.children.erase U)).Reachable S T

def hitsSide (R : Region d) (U S : Piece n) (s : Step n) :=
  ∃ V ∈ s.ends, R.graph.Adj U V ∧ originalSide R U S V

theorem hits_side (hu : U ∈ q.final) (hz : q.frequency U = 0) (hs : S ∈ R.children.erase U) :
    (q.steps.filter (hitsSide R U S)).Nonempty := by
  obtain ⟨V,hv,he,hr⟩ := neighbor_of_reachable R.graph R.children hs
    (R.graph_connected S (mem_erase.mp hs).2 U (q.final_sub hu))
  rcases q.cover V (mem_erase.mp hv).2 with hf|⟨s,ht,hw⟩
  · exact (notMem_empty _ ((q.neighbors_absent hz hu) ▸
      (show V ∈ q.neighbors U from mem_filter.mpr ⟨hf,he⟩))).elim
  exact ⟨s,mem_filter.mpr ⟨ht,V,hw,he,hr⟩⟩

theorem absent_unprotected (hu : U ∈ q.final) (hz : q.frequency U = 0) :
    ¬∃ a, q.Safe U a := by
  rintro ⟨a,ha⟩
  exact notMem_empty _ ((q.neighbors_absent hz hu) ▸
    (show a ∈ q.neighbors U from mem_filter.mpr ⟨ha.anchor,ha.edge⟩))

theorem last_on_side (hu : U ∈ q.final) (hz : q.frequency U = 0) (hs : S ∈ R.children.erase U) :
    ∃ s ∈ q.chosenAt U, hitsSide R U S s := by
  obtain ⟨s,ht,hmin⟩ := exists_min_image _ (fun t => t.live.card) (q.hits_side hu hz hs)
  obtain ⟨ht,hk⟩ := mem_filter.mp ht
  obtain ⟨A,ha,he,hr⟩ := hk
  refine ⟨s,mem_filter.mpr ⟨ht,mem_filter.mpr ⟨q.witnesses_mem.mpr ?_,q.absent_unprotected hu hz⟩⟩,
    A,ha,he,hr⟩
  refine ⟨hu,⟨A,ha,he.symm⟩,?_⟩
  intro W hw V hv ha'
  by_contra hn
  obtain ⟨hw,hw'⟩ := mem_cluster.mp hw
  obtain ⟨B,hb,hB,hr'⟩ := neighbor_of_reachable R.graph s.rest (mem_erase.mpr ⟨hn,hw⟩) hw'.symm
  have hv' : V ∈ s.live.erase U := mem_erase.mpr ⟨fun h =>
    q.end_not_final ht hv (h.symm ▸ hu),Step.ends_sub (q.selected _ ht).toAvailable hv⟩
  have hadj : (remaining R.graph (s.live.erase U)).Adj V W :=
    ⟨ha',hv',mem_erase.mpr ⟨hn,s.rest_sub hw⟩⟩
  have hreach := ((q.ends_reach hu ht ha hv).trans hadj.reachable).trans
    (hr'.mono (remaining_mono _ (erase_subset_erase _ s.rest_sub)))
  have hSB : originalSide R U S B := hr.trans (hreach.mono
    (remaining_mono _ (erase_subset_erase _ (q.initial s ht))))
  have hb' := (mem_erase.mp hb).2
  rcases q.cover B (q.initial s ht (s.rest_sub hb')) with hf|⟨t,ht',htB⟩
  · exact notMem_empty _ ((q.neighbors_absent hz hu) ▸
      (show B ∈ q.neighbors U from mem_filter.mpr ⟨hf,hB⟩))
  have hst : s ≠ t := fun eq => (Step.rest_iff.mp hb').2 (eq.symm ▸ htB)
  have sub := (q.order _ ht _ ht' hst).resolve_right fun h =>
    (Step.rest_iff.mp (h (s.rest_sub hb'))).2 htB
  have hc := hmin t (mem_filter.mpr ⟨ht',B,htB,hB,hSB⟩)
  exact (card_lt_card (Step.rest_strict (q.selected _ ht).toAvailable)).not_ge
    (hc.trans (card_le_card sub))

theorem singleton_one (hu : U ∈ q.final) (hz : q.frequency U = 0) :
    (q.chosenAt U).Nonempty := by
  have h := R.two_children
  have hp : (R.children.erase U).Nonempty := card_pos.mp (by
    rw [card_erase_of_mem (q.final_sub hu)]; omega)
  obtain ⟨V,hv⟩ := hp
  obtain ⟨s,hs,_⟩ := q.last_on_side hu hz hv
  exact ⟨s,hs⟩

theorem singleton_two (hu : U ∈ q.final) (hz : q.frequency U = 0) (ha : articulation R U) :
    2 ≤ (q.chosenAt U).card := by
  unfold articulation connectedOn at ha
  push Not at ha
  obtain ⟨A,hA,B,hB,hn⟩ := ha
  obtain ⟨s,hs,S,hS,_,hr⟩ := q.last_on_side hu hz hA
  obtain ⟨t,ht,T,hT,_,hr'⟩ := q.last_on_side hu hz hB
  have hne : s ≠ t := by
    rintro rfl
    have he := (q.ends_reach hu (mem_filter.mp hs).1 hS hT).mono
      (remaining_mono _ (erase_subset_erase _ (q.initial s (mem_filter.mp hs).1)))
    exact hn ((hr.trans he).trans hr'.symm)
  exact one_lt_card.mpr ⟨s,hs,t,ht,hne⟩

end Reservations.Bands.Region.Schedule
