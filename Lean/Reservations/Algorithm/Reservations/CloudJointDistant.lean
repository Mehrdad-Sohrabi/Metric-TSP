import Reservations.CloudJointFocused
import Reservations.CloudAcyclicBudget
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A single timed portfolio suffices for every positive, unfocused
pair whose two anchors join in the top band. The unpriced sites are
therefore all genuinely separated, including in nested regions. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Discount.Cutoff Spokes
set_option maxHeartbeats 370000
set_option maxRecDepth 10800

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)}
  {W : Realized L T} {pay : Fin L.m → ℝ} {i : Fin L.m}
  {rx : RationalData x} {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
  {t l w : Fin L.m → ℝ} {far : Fin L.m → ℝ}
  {H : (fundedRequests L p q t l w).Selection}


open Route Bands.Residual

def distant (L : d.Schedules hx) (pay : Fin L.m → ℝ) (A : Finset (Fin L.m)) :=
  (fragmented L pay A).filter (Separated L)

theorem lifted_of_pair (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (P : Prices W pay)
    (pos : 0 < pay i) (no : ¬Focused L i)
    (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i))
    (eq : part L (top L i) X.A = part L (top L i) Y.A) :
    Nonempty (Marker.Lifted.Trace L i 0.025) := by
  obtain ⟨_,_,far,split,_,_⟩ := P.pending i pos
  have apart := Bypass.anchors_separate X Y far (full _) split
  have third : Bypass.Third L i (Early.base L i) X.A Y.A := by
    by_contra ht
    apply no
    rcases Bypass.two_pieces X Y far (full _) (Early.base_band L i) ht with left|right
    · exact focus_of_own hc hT P pos (mem_insert_self ..) X left
    exact focus_of_own hc hT P pos (mem_insert_of_mem (mem_singleton_self _)) Y right
  have ready : Marker.Lifted.Scene L i 0.025 (part L (top L i) X.A) :=
    ⟨X,Y,rfl,eq.symm,apart⟩
  obtain ⟨A,_,ex,_⟩ := (Marker.Lifted.at_chamber (L:=L) (i:=i) (h:=0.025) ⟨_,ready⟩).pieces
  have same : X.A = A.A := (anchor_exists far (full _) (mem_insert_self ..)).unique
    ⟨X.final,X.heavy⟩ ⟨A.final,A.heavy⟩
  rw [← same] at ex
  obtain ⟨z,hz,a,b⟩ := third
  obtain ⟨p,hp⟩ := (final_cell (mem_filter.mp X.final).2).1.nonempty
  obtain ⟨q,hq⟩ := (final_cell (mem_filter.mp Y.final).2).1.nonempty
  exact ⟨⟨by constructor <;> norm_num,far,X,Y,ex,eq.symm.trans ex,apart,
    p,q,hp,hq,z,hz,a,b⟩⟩

theorem lifted_of_not_distant (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (P : Prices W pay)
    (pos : 0 < pay i) (no : ¬Focused L i)
    (either : plainSplit L i ∨ ¬Separated L i) :
    Nonempty (Marker.Lifted.Trace L i 0.025) := by
  rcases either with plain|sep
  · rcases plain with own|mark
    · exact (no (focus_of_orientation hc hT P pos own.2)).elim
    obtain ⟨Z⟩ := mark
    exact lifted_of_pair hc hT full P pos no Z.X Z.Y (Z.ex.trans Z.ey.symm)
  have far := (P.pending i pos).2.2.1
  let X : L.Anchor i (L.U i) (anchorMass L i) := chooseAnchor far (full _) (mem_insert_self ..)
  let Y : L.Anchor i (L.V i) (anchorMass L i) :=
    chooseAnchor far (full _) (mem_insert_of_mem (mem_singleton_self _))
  apply lifted_of_pair hc hT full P pos no X Y
  by_contra apart
  obtain ⟨p,hX⟩ := mem_filter.mp X.final
  obtain ⟨q,hY⟩ := mem_filter.mp Y.final
  have same : cluster (L.site i).graph (L.step i).rest X.A =
      cluster (L.site i).graph (L.step i).rest Y.A := by
    rw [← Bands.Region.Step.cluster_at (L.avail i).principal (mem_filter.mp p).1,
      ← Bands.Region.Step.cluster_at (L.avail i).principal (mem_filter.mp q).1]
  exact sep ⟨X,Y,apart,(L.localPlan _).later_separation (L.in_plan i) hX hY same
    (fun eq => apart (top_joined hT hX hY eq))⟩

set_option maxHeartbeats 1600000 in
theorem remaining_distant (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (P : Prices W pay) (A : Finset (Fin L.m)) :
    (∑ i ∈ A.filter (pendingSite W), max 0 (pay i)) ≤
      (∑ i ∈ A, paidAt L pay i) + (∑ i ∈ distant L pay A, pay i) + 5.70 * tourRoom W := by
  let B := A.filter fun i => 0 < pay i ∧ ¬Focused L i
  let M := B.filter fun i => plainSplit L i ∨ ¬Separated L i
  have dis (i) (hi : i ∈ M) : 0 < pay i ∧ ¬Focused L i :=
    (mem_filter.mp (mem_filter.mp hi).1).2
  have obs : ∀ i ∈ M, Marker.Lifted.Trace L i 0.025 := fun i hi =>
    Classical.choice (lifted_of_not_distant hc hT full P (dis _ hi).1 (dis _ hi).2
      (mem_filter.mp hi).2)
  have off : ∀ i, ∀ hi : i ∈ M, ¬Bypass.Own L i (splitAt L i 0.025) (L.V i) (obs i hi).Y.A :=
    fun i hi own => (dis i hi).2 (focus_of_own hc hT P (dis i hi).1
      (mem_insert_of_mem (mem_singleton_self _)) (obs i hi).Y own)
  have late := Marker.Lifted.exclusive_budget hc hT full hn unit
    (fun i hi => P.tight i (dis _ hi).1) obs off (fun i hi => (dis _ hi).1.le)
  have eq : (∑ i ∈ A.filter (pendingSite W), max 0 (pay i)) =
      (∑ i ∈ A, paidAt L pay i) + ∑ i ∈ B, pay i := by
    unfold B
    rw [sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases pos : 0 < pay i
    · by_cases focus : Focused L i <;>
        simp [paidAt,pos,P.pending i pos,focus,max_eq_right pos.le]
    simp [paidAt,pos,max_eq_left (not_lt.mp pos)]
  have split : (∑ i ∈ M, pay i) + (∑ i ∈ distant L pay A, pay i) = ∑ i ∈ B, pay i := by
    have eq : distant L pay A = B.filter (fun i => ¬(plainSplit L i ∨ ¬Separated L i)) := by
      ext i
      simp only [distant,fragmented,B,mem_filter,not_or,not_not,and_assoc]
    rw [eq]
    exact sum_filter_add_sum_filter_not B (fun i => plainSplit L i ∨ ¬Separated L i) pay
  linarith only [split,eq,late]

def DistantShortage (W : Realized L T) (hc : IsMetric c) (rx : RationalData x)
    (full : ∀ R, (L.localPlan R).Full)
    (H : (fundedRequests L p q t l w).Selection) (far : Fin L.m → ℝ)
    (extra : ℝ) (pay : Fin L.m → ℝ) (regional : ℝ) : Prop :=
  ∀ S r, Packed W rx H far full S r →
    extra + postSpokeRoom W hc + (16.15*tourRoom W - r*offerGain W) +
      (∑ i ∈ S, 18.55 * Early.funds L i) + (∑ i ∈ S, paidAt L pay i) +
      (∑ i ∈ S, sideReceipt L i) +
      firstReturns hc d (HeadSite.childReturn L) + (poleCost:ℝ)*precision +
      (∑ i ∈ Sᶜ, max 0 (-pay i)) <
    (∑ i ∈ distant L pay Sᶜ, pay i) + regional

set_option maxHeartbeats 1700000 in
theorem distant_shortage (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    {extra regional : ℝ} (P : Prices W pay)
    (bad : UnfundedSites W hc rx full H far extra pay regional) :
    DistantShortage W hc rx full H far
      (extra + 18.55 * (Early.Concentration.credit L - Shore.credit L pay)) pay regional := by
  intro S r pack
  have h := bad S r pack
  rw [remainingSites] at h
  have hi := h.trans_le (add_le_add (min_le_left ..) le_rfl)
  linarith only [hi,credit_eq L pay,sum_add_sum_compl S (paidAt L pay),
    remaining_distant hc hT full hn unit P Sᶜ]

theorem distant_uncovered {hc : IsMetric c} {full : ∀ R, (L.localPlan R).Full}
    {extra regional : ℝ} (bad : DistantShortage W hc rx full H far extra pay regional) :
    extra + postSpokeRoom W hc + 16.15*tourRoom W +
      firstReturns hc d (HeadSite.childReturn L) + (poleCost:ℝ)*precision +
      (∑ i, max 0 (-pay i)) <
    (∑ i ∈ distant L pay univ, pay i) + regional := by
  simpa only [zero_mul,sub_zero,sum_empty,add_zero,compl_empty] using bad ∅ 0 .empty


theorem DistantShortage.toShortage {hc : IsMetric c} {full : ∀ R, (L.localPlan R).Full}
    {extra regional : ℝ} (bad : DistantShortage W hc rx full H far extra pay regional) :
    Shortage W hc rx full H far extra pay regional := by
  intro S r packed
  refine (bad S r packed).trans_le (add_le_add ?_ le_rfl)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ =>
    (mem_filter.mp (mem_filter.mp hi).1).2.1.le

end Reservations.Manuscript.Sparse.Shore
