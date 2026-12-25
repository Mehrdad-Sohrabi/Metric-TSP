import Reservations.PathSecondaryCredit
import Reservations.PathFrontier
import Reservations.PairIncidence

/-!
# Section 6.1, witness payments in Lemma 6.2

Each selected witness obtains a unit in addition to its outer mass.
The principal payments use at most half the regional above-interval
incidence. Secondary payments leave both forms of credit.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {s : Step n} {U V : Piece n}

namespace SiteWitnesses
variable (W : SiteWitnesses q)

theorem principal_single (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hu : U ∈ W.chosen s ∩ s.C) : supplement R s U ≤ frontier R s := by
  obtain ⟨hw,hc⟩ := mem_inter.mp hu
  have h := q.selected s hs
  have bound := q.first_to_principal hs
  rw [q.principal_member hs hc (W.valid s hs U hw)] at bound
  have hz : 0 ≤ (s.trial x).z := Incidence.paperPolicy.nonneg.trans
    ((Incidence.paperPolicy.threshold_min _).trans h.eligible.2.2)
  refine max_le (q.frontier_nn hx hs) ?_
  rw [load]
  linarith only [bound,hz,R.link_nn hx s.V U,R.child_excess hx (h.sub h.left)]

theorem principal_charge (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) :
    (∑ U ∈ W.chosen s ∩ s.C, supplement R s U) ≤ frontier R s := by
  rcases (W.chosen s ∩ s.C).eq_empty_or_nonempty with h|⟨U,hu⟩
  · rw [h,sum_empty]
    exact q.frontier_nn hx hs
  rw [sum_eq_single_of_mem U hu]
  · exact W.principal_single hx hs hu
  intro V hv hn
  obtain ⟨hw,hc⟩ := mem_inter.mp hu
  obtain ⟨hw',hc'⟩ := mem_inter.mp hv
  have hp := (q.selected s hs).toAvailable.principal
  exact (hn (q.witnesses_injective hs (q.witnesses_mem.mpr (W.valid s hs V hw'))
    (q.witnesses_mem.mpr (W.valid s hs U hw))
    ((Step.cluster_at hp hc').symm.trans (Step.cluster_at hp hc)))).elim

def cost (s : Step n) := ∑ U ∈ W.chosen s, supplement R s U

theorem step_payment (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    {u : ℕ} (hu : u ≤ (ordinarySides q s).card) :
    W.cost s + W.credit s + max ((u:ℝ)-1) 0 ≤ frontier R s + s.increase R := by
  have h := W.secondary_extra hx hs hu
  rw [cost,← sum_inter_add_sum_sdiff _ s.C]
  linarith only [W.principal_charge hx hs,h]

theorem region_payment (hx : x ∈ subtourLP n) (r : Fin n) {u : Step n → ℕ}
    (hu : ∀ s ∈ q.steps, u s ≤ (ordinarySides q s).card) :
    (∑ s ∈ q.steps, W.cost s) + (q.ledger hx r W.credit).count +
      (∑ s ∈ q.steps, max ((u s:ℝ)-1) 0) ≤ R.twice/2 + 2*q.creation := by
  have h := sum_le_sum (s := q.steps) fun s hs => W.step_payment hx hs (hu s hs)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib] at h
  have eq (s) : (if s.increase R = 0 then 0 else W.credit s) = W.credit s := by
    by_cases h : s.increase R = 0
    · rw [ite_eq_left h,credit,ite_eq_left h]
    rw [ite_eq_right h]
  rw [q.ledger_count,q.piece_count,sum_congr rfl (fun s _ => eq s)]
  unfold creation
  have hf := q.frontier_twice hx
  unfold frontierCost at hf
  linarith only [h,hf]

/-- The missing incidence at the child pays all its chosen steps at once.
A repeated witness, e.g. at a singleton articulation, retains the outer
mass once, with a separate unit at each selected step. -/
theorem child_payment (hx : x ∈ subtourLP n) (hu : U ∈ q.final) :
    ((q.steps.filter (fun s => U ∈ W.chosen s)).card:ℝ) + R.outer U ≤
      q.loss U + ∑ s ∈ q.steps.filter (fun s => U ∈ W.chosen s), supplement R s U := by
  let S := q.steps.filter (fun s => U ∈ W.chosen s)
  have a : (S.card:ℝ) ≤ ∑ s ∈ S, (R.load s U + supplement R s U) := by
    rw [← mul_one (S.card:ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun s _ => ?_
    rw [supplement]
    linarith only [le_max_right 0 (1 - R.load s U)]
  rw [sum_add_distrib] at a
  have b : (∑ s ∈ S, R.load s U) ≤ ∑ s ∈ q.steps, R.load s U :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => R.load_nn hx _ _
  rw [q.loss_eq U hu]
  linarith only [a,b,(q.bounds_unpriced hx hu).1]

theorem cost_children :
    (∑ s ∈ q.steps, W.cost s) =
      ∑ U ∈ q.final, ∑ s ∈ q.steps.filter (fun s => U ∈ W.chosen s), supplement R s U := by
  simp only [sum_filter]
  rw [sum_comm (s := q.final)]
  refine sum_congr rfl fun s hs => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
    (show W.chosen s ⊆ q.final from fun U hu => (W.valid s hs U hu).inFinal)]
  rfl

end SiteWitnesses

variable (q)
def retainedSupplement (U : Piece n) :=
  if q.isolatedByRemoval U then max 0 (1 + R.outer U - q.loss U) else 0

theorem exposed_retained (hx : x ∈ subtourLP n) (U : Piece n) :
    q.exposedFee U ≤ q.retainedSupplement U := by
  rw [exposedFee,retainedSupplement]
  split
  · exact max_le_max le_rfl (by linarith only [R.outer_nn hx U])
  exact le_rfl

theorem retained_cost (hx : x ∈ subtourLP n) :
    (∑ U ∈ q.final, q.retainedSupplement U) ≤ ∑ s ∈ q.steps, q.cyclicWitnesses.cost s := by
  rw [q.cyclicWitnesses.cost_children]
  refine sum_le_sum fun U hu => ?_
  have nn : 0 ≤ ∑ s ∈ q.steps.filter (fun s => U ∈ q.cyclicWitnesses.chosen s),
      SiteWitnesses.supplement R s U := sum_nonneg fun _ _ => le_max_left _ _
  rw [retainedSupplement]
  split
  next h =>
    obtain ⟨s,hs,hw⟩ := q.cyclicWitnesses_cover h
    have pos : (1:ℝ) ≤ (q.steps.filter (fun s => U ∈ q.cyclicWitnesses.chosen s)).card :=
      by exact_mod_cast card_pos.mpr (show (q.steps.filter (fun s =>
        U ∈ q.cyclicWitnesses.chosen s)).Nonempty from ⟨s,mem_filter.mpr ⟨hs,hw⟩⟩)
    exact max_le nn (by linarith only [pos,q.cyclicWitnesses.child_payment hx hu])
  exact nn

theorem terminal_with_credit (hx : x ∈ subtourLP n) (hq : q.Full) (r : Fin n)
    {u : Step n → ℕ} (hu : ∀ s ∈ q.steps, u s ≤ (SiteWitnesses.ordinarySides q s).card) :
    q.terminalRank + q.QC + (q.ledger hx r q.cyclicWitnesses.credit).count +
      (∑ s ∈ q.steps, max ((u s:ℝ)-1) 0) ≤ q.D + R.twice/2 + q.incidental := by
  have h : q.exposedTotal ≤ ∑ U ∈ q.final, q.retainedSupplement U :=
    sum_le_sum fun U _ => q.exposed_retained hx U
  linarith only [q.rank_incidence hx hq,h,q.retained_cost hx,q.cyclicWitnesses.region_payment hx r hu]

end Reservations.Bands.Region.Schedule
