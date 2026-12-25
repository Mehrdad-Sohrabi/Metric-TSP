import Reservations.SpokeAdvanceMarkerScale
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! Six positive layers cover every third-contact site outside the
oriented estimate at the early cutoff. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Marker
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Route
set_option maxHeartbeats 1550000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i j : Fin L.m}
  {S : Finset (Fin L.m)} {h : ℝ} {e : Label (n+1)} {u v : Fin (n+1)}
  {a b : Fin L.m → Fin (n+1)} {A K : Piece (n+1)}
open Bypass
open Matching Spokes.PieceBudget RecursiveTSP.Price.Exposure
open Pivot (costly)
variable {E F : Labels (n+1)} {Z : Piece (n+1)}

variable {pay : Fin L.m → ℝ}

theorem upper_bound (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (pr : Charge W pay i) : pay i ≤ 0.062563 * L.price i := by
  have up : farRemainder L i ≤ 0.062563 := by
    rw [farRemainder]
    linarith only [fund_nn pr.far,(L.valid i).2.1,(L.valid i).2.2.2,
      ((L.localPlan _).high_bounds hx (L.in_plan i)).1,
      savingPair_nonneg L i,Paths.Global.improvement_nn L i]
  linarith only [pr.due,mul_le_mul_of_nonneg_left up (sitePrice_nonneg L i),
    W.balance_nonneg hc hT i]


theorem six (p w : ℝ) (nonneg : 0 ≤ w) (up : p ≤ 0.062563*w) :
    max 0 p ≤ 0.0025*w +
      0.0043*(if 0.0025*w ≤ p then w else 0) +
      0.0079*(if 0.0068*w ≤ p then w else 0) +
      0.0133*(if 0.0147*w ≤ p then w else 0) +
      0.0157*(if 0.028*w ≤ p then w else 0) +
      0.018863*(if 0.0437*w ≤ p then w else 0) := by
  have pos (x : ℝ) : 0 ≤ (if x*w ≤ p then w else 0) := by
    split
    · exact nonneg
    exact le_rfl
  apply max_le
  · linarith only [nonneg,pos 0.0025,pos 0.0068,pos 0.0147,pos 0.028,pos 0.0437]
  by_cases h0 : p < 0.0025*w
  · linarith only [h0,pos 0.0025,pos 0.0068,pos 0.0147,pos 0.028,pos 0.0437]
  rw [if_pos (le_of_not_gt h0)]
  by_cases h1 : p < 0.0068*w
  · linarith only [h1,pos 0.0068,pos 0.0147,pos 0.028,pos 0.0437]
  rw [if_pos (le_of_not_gt h1)]
  by_cases h2 : p < 0.0147*w
  · linarith only [h2,pos 0.0147,pos 0.028,pos 0.0437]
  rw [if_pos (le_of_not_gt h2)]
  by_cases h3 : p < 0.028*w
  · linarith only [h3,pos 0.028,pos 0.0437]
  rw [if_pos (le_of_not_gt h3)]
  by_cases h4 : p < 0.0437*w
  · linarith only [h4,pos 0.0437]
  rw [if_pos (le_of_not_gt h4)]
  linarith only [up]

theorem budget (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (pay : Fin L.m → ℝ) (pr : ∀ i ∈ S, Mate.Tight W pay i) (obs : ∀ i ∈ S, Trace L i 0.025)
    (off : ∀ i ∈ S, ¬Orient.possible L i) :
    (∑ i ∈ S, max 0 (pay i)) ≤ 10.62 * tourRoom W := by
  let A := S.filter fun i => 0 ≤ pay i
  have sub : A ⊆ S := filter_subset _ _
  have eq : (∑ i ∈ S, max 0 (pay i)) = ∑ i ∈ A, max 0 (pay i) := by
    refine (sum_subset sub ?_).symm
    intro i hi no
    exact max_eq_left (le_of_not_ge (fun h => no (mem_filter.mpr ⟨hi,h⟩)))
  have base := scaled hc hT full hn unit (S:=A) (pay:=pay) (fun i hi => pr _ (sub hi))
    (fun i hi => obs _ (sub hi)) (fun i hi => off _ (sub hi)) 0 610
    (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => by rw [zero_mul]; exact (mem_filter.mp hi).2)
  have split (s b : ℝ) (ok : 0 ≤ b ∧ 8.94 ≤ b*(s+0.0491) ∧ 2.68 ≤ b*(s+0.0044)) :
      (∑ i ∈ A, if s * L.price i ≤ pay i then L.price i else 0) ≤ b * tourRoom W := by
    rw [←sum_filter]
    exact scaled hc hT full hn unit (pay:=pay)
      (fun i hi => pr i (sub (mem_filter.mp hi).1)) (fun i hi => obs i (sub (mem_filter.mp hi).1))
      (fun i hi => off i (sub (mem_filter.mp hi).1)) s b ok.1 ok.2.1 ok.2.2
      (fun _ hi => (mem_filter.mp hi).2)
  have bound := sum_le_sum (s:=A) fun i hi =>
    six (pay i) (L.price i) (sitePrice_nonneg L i) (upper_bound hc hT (pr i (sub hi)).1)
  simp only [sum_add_distrib,←mul_sum] at bound
  rw [eq]
  linarith only [base,bound,split 0.0025 389 (by norm_num),split 0.0068 240 (by norm_num),
    split 0.0147 141 (by norm_num),split 0.028 116 (by norm_num),
    split 0.0437 97 (by norm_num),(offer_nn W).trans (offer_le_tourRoom W hc hn unit)]

end Reservations.Assembly.Discount.Cutoff.Marker
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.budget
