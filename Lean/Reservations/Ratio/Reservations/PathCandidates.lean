import Reservations.PathMarks

/-!
# From the final blocks to the original candidate set
Exposure and nonarticulation are tested by reachability in the corresponding
live sets. Every contributing vertex is a candidate at its parent.
-/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Price.Exposure Residual
set_option maxHeartbeats 1300000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}

namespace Region.Schedule
variable {q : Schedule R R.children} {v a : Piece n}

theorem Safe.initial (h : q.Safe v a) : connectedOn R.graph (R.children.erase v) := by
  have toAnchor (B) (hB : B ∈ R.children.erase v) :
      (remaining R.graph (R.children.erase v)).Reachable a B := by
    obtain ⟨W,hW,hv,hr⟩ := neighbor_of_reachable R.graph _ hB
      (R.graph_connected B (mem_erase.mp hB).2 v (q.final_sub h.final))
    apply SimpleGraph.Reachable.trans _ hr.symm
    rcases q.cover W (mem_erase.mp hW).2 with hf|⟨t,ht,he⟩
    · exact (h.stable W hf hv).mono (remaining_mono _ (erase_subset_erase _ q.final_sub))
    · exact (h.lost t ht W he hv).mono (remaining_mono _ (erase_subset_erase _ (q.initial t ht)))
  exact fun A hA B hB => (toAnchor A hA).symm.trans (toAnchor B hB)

variable (q)

theorem exterior_le_loss (hx : x ∈ subtourLP n) (hv : v ∈ q.final) : R.outer v ≤ q.loss v := by
  rw [q.loss_eq v hv]
  exact le_trans (le_add_of_nonneg_right (q.bounds_unpriced hx hv).1)
    (le_add_of_nonneg_right (sum_nonneg (fun _ _ => R.load_nn hx _ _)))

def candidates := q.final.filter fun v =>
  connectedOn R.graph (R.children.erase v) ∧ cutSum x v - 2 ≤ Incidence.paperPolicy.y ∧ R.outer v < 1

def blocks := (Residual.decompose R.graph q.final).some

def contributes := q.final.filter fun v =>
  (∃ J ∈ q.blocks.blocks, Biconnected R.graph J ∧ v ∈ J) ∧
  connectedOn R.graph ((cluster R.graph q.final v).erase v) ∧
  (∃ a, q.Safe v a) ∧ cutSum x v - 2 ≤ Incidence.paperPolicy.y ∧ q.loss v < 1

def ordinary := q.contributes.filter fun v =>
  q.loss v ≤ Incidence.paperPolicy.θ ∧
  ∃ J ∈ q.blocks.blocks, Biconnected R.graph J ∧ v ∈ J ∧ (usable R.graph J v).card = 2

def other := q.contributes \ q.ordinary

theorem partition : q.ordinary ∪ q.other = q.contributes := by
  rw [other,union_sdiff_self_eq_union,union_eq_right.mpr (show q.ordinary ⊆ q.contributes from filter_subset _ _)]

theorem candidate_subset (hx : x ∈ subtourLP n) : q.contributes ⊆ q.candidates := by
  intro v hv
  obtain ⟨hv,_,_,⟨a,ha⟩,he,hl⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hv,ha.initial,he,(q.exterior_le_loss hx hv).trans_lt hl⟩

def componentFee := ∑ v ∈ q.candidates, Incidence.tau Incidence.paperPolicy.θ (R.outer v)
def QO := ∑ v ∈ q.ordinary, q.loss v
def QX := ∑ v ∈ q.other, Incidence.tau Incidence.paperPolicy.θ (q.loss v)
def increments := ∑ s ∈ q.steps, ∑ v ∈ q.contributes, q.rise Incidence.paperPolicy.θ v s

theorem intervals (hx : x ∈ subtourLP n) :
    q.QO + q.QX ≤ q.componentFee + q.finalHigh + q.increments := by
  have hf : q.ordinary ∪ q.other ⊆ q.final := by rw [q.partition]; exact filter_subset _ _
  have hc : q.ordinary ∪ q.other ⊆ q.candidates := by rw [q.partition]; exact q.candidate_subset hx
  have hd : Disjoint q.ordinary q.other := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have h := q.tau_sum hx Incidence.paperPolicy.theta_nn Incidence.paperPolicy.theta_lt
    q.ordinary q.other q.candidates hd hf hc (fun _ h => (mem_filter.mp h).2.2.2.le)
  have ho : (∑ v ∈ q.ordinary, Incidence.tau Incidence.paperPolicy.θ (q.loss v)) = q.QO :=
    sum_congr rfl fun _ hv => Incidence.tau_small Incidence.paperPolicy.theta_lt (mem_filter.mp hv).2.1
  rw [ho,q.partition] at h
  exact h

end Region.Schedule

namespace Schedules
variable {hx : x ∈ subtourLP n} (P : Schedules d hx)

def QO := ∑ R, R.price * (P.localPlan R).QO
def QX := ∑ R, R.price * (P.localPlan R).QX
def candidateFee := ∑ R, R.price * (P.localPlan R).componentFee
def tauBill := ∑ R, R.price * (P.localPlan R).increments

theorem intervals : P.QO + P.QX ≤ P.candidateFee + P.unpriced + P.tauBill := by
  unfold QO QX candidateFee unpriced tauBill
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  rw [← mul_add,← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left ((P.localPlan R).intervals hx) (d.positive R.level).le

end Schedules
end Reservations.Bands
