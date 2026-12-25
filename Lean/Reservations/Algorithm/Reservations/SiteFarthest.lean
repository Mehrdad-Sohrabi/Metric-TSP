import Reservations.SiteImprovement
import Reservations.FarthestContact
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Farthest contacts of one-small high pairs (§12)

The actual selected orientation and its reversal may differ by D′.
Accounting for this loss and both above-interval masses gives a
uniform sufficient condition to find a contact at the small end.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Grid Laminar
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n}

def farLoss (R : Region d) (s : Step n) :=
  (s.trial x).b + mateDifference x s + high R s

theorem xw_loss (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) :
    s.xw R ≤ farLoss R s ∧ s.swapEnds.xw R ≤ farLoss R s := by
  have h := (q.selected s hs).toAvailable
  have hf := Step.xw_le_up hx h
  have hr := Step.xw_le_up hx h.swapEnds
  have hu := q.high_le hx hs (show s.U ∈ s.ends from mem_insert_self _ _)
  have hv := q.high_le hx hs (show s.V ∈ s.ends from mem_insert_of_mem (mem_singleton_self _))
  have hb : (s.swapEnds.trial x).b = (s.trial x).b + mateDifference x s := by
    change cutSum x s.V - pairSum x s.V s.U - pairSum x s.V (s.C.biUnion id) = _
    rw [pairSum_comm,mateDifference]
    ring
  rw [hb] at hr
  change s.swapEnds.xw R ≤ _ + _ + R.up s.V at hr
  unfold farLoss high
  exact ⟨by linarith only [hf,hv,q.mateDifference_nn hs], by linarith only [hu,hr]⟩

theorem later_mate_gap (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hp : s.increase R = 0) {U V : Piece n} (hu : U ∈ s.ends) (hv : V ∈ s.C)
    (hn : V ∉ q.final) : R.link U V ≤ q.deficit s - mateDifference x s := by
  have hc := (q.selected s hs).toAvailable.C_sub
  have hi : insert V q.final ⊆ s.rest := insert_subset (hc hv) (q.after _ hs)
  have hb := sum_le_sum_of_subset_of_nonneg (f := R.load s) hi (fun a _ _ => R.load_nn hx s a)
  rw [sum_insert hn,← sum_sdiff hc] at hb
  have hw := q.weak_mass hx hs ((q.sideCredit_primary hx hs hp).trans_lt zero_lt_one)
  rw [q.sideCredit_primary hx hs hp] at hw
  rw [deficit,finalMass,ite_eq_left hp,mul_zero]
  linarith only [hw,hb,q.principal_capacities hx hs,link_to_end (R := R) hx V hu]

end Reservations.Bands.Region.Schedule

namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Bands.Region.Schedule
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx)

theorem one_small_farthest (i : Fin L.m) (hi : highSingle L i)
    (hq : (L.localPlan (L.site i)).Full)
    (ht : farLoss (L.site i) (L.step i) ≤ (theta:ℝ)) :
    ∃ v ∈ (L.step i).C, (L.site i).graph.Adj (smallerEnd L i) v ∧
      1 - (L.trial i).z - farLoss (L.site i) (L.step i) ≤
        (L.site i).link (smallerEnd L i) v := by
  have hm := (L.step_chosen hq).maximal_of_not_preferred (fun h => hi.2.not_ge h.1)
  have hz : max ((L.step i).trial x).z Incidence.paperPolicy.fH = (L.trial i).z :=
    max_eq_left hi.1
  obtain ⟨hu,hv⟩ := (L.localPlan (L.site i)).xw_loss hx (L.in_plan i)
  have hh : cutSum x (smallerEnd L i) - 2 ≤ Incidence.paperPolicy.y :=
    (smallerEnd_spec L i).2.trans_le (high_small_bound L i)
  rw [smallerEnd] at hh ⊢
  by_cases h : (L.trial i).left ≤ (L.trial i).right <;> simp only [h,ite_true,ite_false] at hh ⊢
  · obtain ⟨v,hm,ha,he⟩ := Bands.Region.Step.exists_heavy_contact hx (L.avail i)
      rfl hm hh (hu.trans ht)
    rw [hz] at he
    exact ⟨v,hm,ha,by linarith only [hu,he]⟩
  obtain ⟨v,hm,ha,he⟩ := Bands.Region.Step.exists_heavy_contact_partner hx (L.avail i)
    hm hh (hv.trans ht)
  rw [hz] at he
  exact ⟨v,hm,ha,by linarith only [hv,he]⟩

def shortLoss (i : Fin L.m) := (L.trial i).b + high (L.site i) (L.step i)

theorem one_small_first (i : Fin L.m) (hi : highSingle L i)
    (hq : (L.localPlan (L.site i)).Full)
    (hu : smallerEnd L i = (L.step i).U)
    (ht : shortLoss L i ≤ (theta:ℝ)) :
    ∃ v ∈ (L.step i).C, (L.site i).graph.Adj (smallerEnd L i) v ∧
      1 - (L.trial i).z - shortLoss L i ≤ (L.site i).link (smallerEnd L i) v := by
  have hm := (L.step_chosen hq).maximal_of_not_preferred (fun h => hi.2.not_ge h.1)
  have hz : max ((L.step i).trial x).z Incidence.paperPolicy.fH = (L.trial i).z :=
    max_eq_left hi.1
  have hv := (L.localPlan (L.site i)).high_le hx (L.in_plan i)
    (show (L.step i).V ∈ (L.step i).ends from mem_insert_of_mem (mem_singleton_self _))
  have hs : (L.step i).xw (L.site i) ≤ shortLoss L i := by
    unfold shortLoss high
    change _ ≤ ((L.step i).trial x).b + _
    linarith only [Bands.Region.Step.xw_le_up hx (L.avail i),hv]
  have hh : cutSum x (smallerEnd L i) - 2 ≤ Incidence.paperPolicy.y :=
    (smallerEnd_spec L i).2.trans_le (high_small_bound L i)
  rw [hu] at hh ⊢
  obtain ⟨v,hm,ha,he⟩ := Bands.Region.Step.exists_heavy_contact hx (L.avail i)
    rfl hm hh (hs.trans ht)
  rw [hz] at he
  exact ⟨v,hm,ha,by linarith only [hs,he]⟩

end Reservations.Assembly
