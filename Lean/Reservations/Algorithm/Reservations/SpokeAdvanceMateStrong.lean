import Reservations.SpokeAdvanceMatePrice
import Reservations.SpokeAdvanceMatchedStrong
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! A row owned by the second member has one heavily used terminal.
The loss in its available mass is paid by the incidence deficit. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Matching
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Route
set_option maxHeartbeats 850000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i j : Fin L.m}
  {S : Finset (Fin L.m)} {h : ℝ} {e : Label (n+1)} {u v : Fin (n+1)}
  {a b : Fin L.m → Fin (n+1)} {A K : Piece (n+1)}
open Bypass
variable {pay : Fin L.m → ℝ}
local notation "amt" => Early.Concentration.amount
local notation "raw" => Early.Concentration.totalAt
local notation "levy" => Early.Concentration.levy

open Bands.Region.Schedule

theorem strong_reversed (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (pr : Mate.Tight W pay i)
    (split : Early.Split L i) (pos : boost L i < pay i)
    (ready : ∃ Z, Rotation.RightReady L i 0.025 Z) :
    Strong L i := by
  obtain ⟨_,r⟩ := ready
  obtain ⟨X,Y,ex,ey,_,all⟩ := r.pieces
  have cost := (top_costs pr.1.far (full _) X Y (ex.trans ey.symm)).2
  have hv : L.V i ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  have m := Rotation.shortfall_eq L i
  rw [rate_trial,Rotation.shortfall] at m
  have exV : 0 ≤ cutSum x (L.V i) - 2 :=
    (L.site i).child_excess hx ((L.avail i).sub (L.avail i).right)
  have mass : 1.166 - Bands.Region.Schedule.high (L.site i) (L.step i) -
      mateDifference x (L.step i) ≤ ∑ e ∈ L.finalLabels i (L.V i), x e := by
    linarith only [cost,exV,m,(L.valid i).2.2.2,show (0.166:ℝ) ≤ Column.f by norm_num [Column.f]]
  have hp := (direct_off L pr.1.far.1.2.1).1
  have unit : 0 < L.price i := d.positive _
  have cap := Early.pool_credit W hc hT hp hv (by linarith only [pr.1.high])
    (by linarith only [pr.1.small,unit])
  have sum : (∑ V ∈ Early.neighbors L i, (L.site i).link (L.V i) V) +
      ∑ V ∈ Early.outside L i, (L.site i).link (L.V i) V =
      ∑ V ∈ (L.localPlan (L.site i)).final, (L.site i).link (L.V i) V :=
    sum_filter_add_sum_filter_not _ _ _
  rw [primary_labels _ _ hv hp,← sum] at mass
  let K := part L (Early.base L i) Y.A
  have hn : 0 ≤ L.price i * 0.025 := mul_nonneg unit.le (by norm_num)
  have lower : L.price i * 0.025 * (1.166 - Bands.Region.Schedule.high (L.site i) (L.step i) -
      mateDifference x (L.step i)) ≤ L.price i * 0.025 * (amt) L i K + W.balance i := by
    have sub : ∀ V ∈ L.finalContactsAt i (L.V i), part L (Early.base L i) V = K := all
    linarith only [mul_le_mul_of_nonneg_left mass hn,
      mul_le_mul_of_nonneg_left (captured hp hv sub) hn,cap]
  have up : farRemainder L i ≤ 0.062563 - 2.6 * Bands.Region.Schedule.high (L.site i) (L.step i) -
      1.15 * mateDifference x (L.step i) := by
    rw [farRemainder]
    linarith only [connector_lower L i hp,(L.localPlan _).primary_deficit hx (L.in_plan i) hp,
      ((L.localPlan _).bounded hx (L.in_plan i)).1,(L.valid i).2.1,(L.valid i).2.2.2,
      savingPair_nonneg L i,Paths.Global.improvement_nn L i]
  rw [boost,Early.funds,ite_eq_right (Early.apart split),sub_zero] at pos
  have fl : L.price i * 0.0105 * (levy) L i ≤ Early.Concentration.funds L i :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Windows.floor_ge _ _) (by norm_num))
      (Early.Concentration.levy_nn L i)
  have budget : L.price i * 0.194775 * (levy) L i + 19.66 * W.balance i +
      L.price i * 2.6 * Bands.Region.Schedule.high (L.site i) (L.step i) +
      L.price i * 1.15 * mateDifference x (L.step i) < L.price i * 0.062563 := by
    linarith only [pr.2,fl,pos,mul_le_mul_of_nonneg_left up unit.le]
  have hb := W.balance_nonneg hc hT i
  have hl := mul_nonneg unit.le (Early.Concentration.levy_nn L i)
  have hh := mul_nonneg unit.le ((L.localPlan _).high_bounds hx (L.in_plan i)).1
  have hm := mul_nonneg unit.le ((L.localPlan _).mateDifference_nn (L.in_plan i))
  refine ⟨K,mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨Y.final,Y.heavy⟩)),?_,?_⟩
  · apply le_of_mul_le_mul_left _ unit
    linarith only [budget,lower,hb,hl,hh,hm,unit]
  intro big
  apply le_of_mul_le_mul_left _ unit
  linarith only [budget,lower,mul_le_mul_of_nonneg_left big unit.le,hh,hm,hb,unit]

end Reservations.Assembly.Discount.Cutoff.Matching
#print axioms Reservations.Assembly.Discount.Cutoff.Matching.strong_reversed
