import Reservations.SpokeAdvanceWitnessPoint
import Reservations.SpokeAdvanceIncidence
import Reservations.SiteSideMiss
import Reservations.SiteOtherTrial
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Comparing both possible orders of a low secondary pair (§12)

When both ends can reach the unique secondary witness, the first trial
forces its member to be large. The other member must be small. If its
outside mass is not already large enough for the incidence payment, the
reverse trial forces at least θ unallocated deficit.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Incidence
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n}
open SimpleGraph Residual RecursiveTSP.Price.Exposure

theorem low_double_large (hx : x ∈ subtourLP n) (full : q.Full) (hs : s ∈ q.steps)
    (h1 : s.increase R = 1) (hz : (s.trial x).z < (Column.k0:ℝ))
    (hm : ¬MissesSide R s) :
    (Column.y:ℝ) < cutSum x s.U - 2 := by
  have hc := (q.selected s hs).toAvailable
  have hmax := (full.1 s hs).maximal_of_not_preferred (fun h => hz.not_ge h.2)
  have hz' := hz.le.trans (by norm_num [Column.k0] : (Column.k0:ℝ) ≤ 0.260)
  unfold MissesSide at hm
  push Not at hm
  obtain ⟨A,ha,he,hna⟩ := hm s.U (mem_insert_self ..)
  obtain ⟨F,hf,hf',hnf⟩ := hm s.V (mem_insert_of_mem (mem_singleton_self _))
  exact (hc.off_lower hx hmax (q.selected s hs).eligible.2.1 hz' h1 ha hna he hf hnf hf').1

theorem low_double_deficit (hx : x ∈ subtourLP n) (full : q.Full) (hs : s ∈ q.steps)
    (h1 : s.increase R = 1) (hz : (s.trial x).z < (Column.k0:ℝ))
    (hw : q.sideCredit s < 1) (hm : ¬MissesSide R s) (hd : mateDifference x s ≤ 0.34) :
    (s.trial x).b ≤ q.deficit s - q.allocated s := by
  have hc := (q.selected s hs).toAvailable
  have hmax := (full.1 s hs).maximal_of_not_preferred (fun h => hz.not_ge h.2)
  have hU := q.low_double_large hx full hs h1 hz hm
  have hV : cutSum x s.V - 2 ≤ (Column.y:ℝ) :=
    (q.selected s hs).eligible.1.resolve_left hU.not_ge
  unfold MissesSide at hm
  push Not at hm
  obtain ⟨A,ha,he,hna⟩ := hm s.U (mem_insert_self ..)
  obtain ⟨F,hf,hf',hnf⟩ := hm s.V (mem_insert_of_mem (mem_singleton_self _))
  have heq := q.weak_contact_unique hs h1 hw ha hna (mem_insert_self ..) he hf hnf
    (mem_insert_of_mem (mem_singleton_self _)) hf'
  subst A
  have hr : F ∈ s.swapEnds.rest := by
    change F ∈ (s.live.erase s.V).erase s.U
    rw [erase_right_comm]
    exact hf
  have ht : (remaining R.graph (s.swapEnds.live.erase s.swapEnds.U)).Adj s.swapEnds.V F :=
    ⟨he,mem_erase.mpr ⟨hc.adj.ne,hc.left⟩,mem_of_mem_erase hr⟩
  let t := s.swapEnds.contactStep R F
  have hav : t.Available R := hc.swapEnds.alternate_avail hr hf' ht.reachable
  have hp : (t.trial x).x + (t.trial x).b ≤ (s.trial x).b + mateDifference x s := by
    have a := hc.swapEnds.alternate_price hx hr hnf hav
    have h : (s.swapEnds.trial x).b = (s.trial x).b + mateDifference x s := by
      change cutSum x s.V - pairSum x s.V s.U - pairSum x s.V (s.C.biUnion id) = _
      rw [pairSum_comm x s.V s.U,mateDifference]
      ring
    exact a.trans_eq h
  have hb : (s.trial x).b ≤ (Column.theta:ℝ) := (q.selected s hs).eligible.2.1
  have hfH : (Column.fH:ℝ) ≤ (t.trial x).z := by
    rw [Trial.z]
    linarith only [hb,hd,hp,show (Column.fH:ℝ)+Column.theta+0.34 ≤ 1 by
      norm_num [Column.fH,Column.theta]]
  have hcost : (Column.theta:ℝ) < (t.trial x).b := by
    by_contra! ht'
    have hel : (t.trial x).eligible paperPolicy :=
      ⟨.inl hV,ht',(paperPolicy.threshold_le_fH _).trans hfH⟩
    exact hz.not_ge (paperPolicy.ordered'.trans (hfH.trans (hmax t rfl hav hel)))
  have hlink : R.link s.V F ≤ (t.trial x).x := by
    have h := R.link_le hx (hc.sub hc.right) (hc.sub (s.rest_sub hf))
    rw [mass,ite_eq_right hf'.ne] at h
    exact h
  linarith only [q.weak_second_deficit hx hs h1 hw hf hnf hf',hlink,hcost,hp,hb]

theorem low_weak_payment (hx : x ∈ subtourLP n) (full : q.Full) (hs : s ∈ q.steps)
    (h1 : s.increase R = 1) (hz : (s.trial x).z < (Column.k0:ℝ))
    (hw : q.sideCredit s < 1) :
    0.8025 + 2.6 * high R s + min 0.129 (1.16 * mateDifference x s) +
      0.524 * q.allocated s ≤ q.incidencePay hx s := by
  by_cases hd : mateDifference x s ≤ 0.34
  · have hD : (s.trial x).b ≤ q.deficit s - q.allocated s := by
      by_cases hm : MissesSide R s
      · exact q.missing_deficit hx hs (by omega) hm
      exact q.low_double_deficit hx full hs h1 hz hw hm hd
    exact (add_le_add_left (add_le_add_right (min_le_right _ _) _) _).trans
      (q.weak_b_payment hx hs h1 hw hD)
  have hh := q.weak_one_payment hx hs h1 hw (le_refl (0:ℝ)) (sub_nonneg.mpr (q.bounded hx hs).2)
  have hb : (s.trial x).b ≤ paperRates.θ := (q.selected s hs).eligible.2.1
  linarith only [hh,hb,hd,min_le_left (0.129:ℝ) (1.16 * mateDifference x s)]

end Reservations.Bands.Region.Schedule
