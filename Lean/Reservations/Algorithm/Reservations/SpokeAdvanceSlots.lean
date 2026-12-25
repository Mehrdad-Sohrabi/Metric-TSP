import Reservations.SpokeAdvanceMatchedPeel
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! Instead of a whole color, give a site between four and ten
positions. The part of the bill already met by the concentration
payment lowers its required number of positions. -/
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

namespace Light

def slots (L : d.Schedules hx) (i : Fin L.m) : ℕ :=
  if 0.20 ≤ (levy) L i then 4 else
  if 0.17 ≤ (levy) L i then 5 else
  if 0.13 ≤ (levy) L i then 6 else
  if 0.10 ≤ (levy) L i then 7 else 10

theorem ten (L : d.Schedules hx) (i : Fin L.m) : slots L i ≤ 10 := by
  unfold slots
  split_ifs <;> decide

theorem four_slots (h : 0.20 ≤ (levy) L i) : slots L i ≤ 4 := by rw [slots,if_pos h]
theorem five_slots (h : 0.17 ≤ (levy) L i) : slots L i ≤ 5 := by
  rw [slots]
  split_ifs <;> decide
theorem six_slots (h : 0.13 ≤ (levy) L i) : slots L i ≤ 6 := by
  rw [slots]
  split_ifs <;> decide
theorem seven_slots (h : 0.10 ≤ (levy) L i) : slots L i ≤ 7 := by
  rw [slots]
  split_ifs <;> decide

theorem debit (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (pr : Charge W pay i) (split : Early.Split L i) :
    10 * pay i ≤ (slots L i : ℝ) * pay i + 10 * boost L i := by
  have up : farRemainder L i ≤ 0.062563 := by
    rw [farRemainder]
    linarith only [fund_nn pr.far,((L.localPlan _).high_bounds hx (L.in_plan i)).1,
      (L.valid i).2.1,(L.valid i).2.2.2,savingPair_nonneg L i,Paths.Global.improvement_nn L i]
  have bound : pay i ≤ L.price i * 0.062563 := by
    linarith only [pr.due,mul_le_mul_of_nonneg_left up (sitePrice_nonneg L i),
      W.balance_nonneg hc hT i]
  have major {r : ℝ} (h : r ≤ (levy) L i) : L.price i * 0.194775 * r ≤ boost L i := by
    rw [boost,Early.funds,ite_eq_right (Early.apart split),sub_zero,Early.Concentration.funds]
    have mass := mul_le_mul_of_nonneg_right (Windows.floor_ge d (L.site i).level)
      (Early.Concentration.levy_nn L i)
    have floor : L.price i * (levy) L i ≤
        Windows.floorPrice d (L.site i).level * (levy) L i := mass
    linarith only [floor,mul_le_mul_of_nonneg_left h (sitePrice_nonneg L i)]
  unfold slots
  split
  next h => norm_num; linarith only [bound,major h,sitePrice_nonneg L i]
  split
  next h => norm_num; linarith only [bound,major h,sitePrice_nonneg L i]
  split
  next h => norm_num; linarith only [bound,major h,sitePrice_nonneg L i]
  split
  next h => norm_num; linarith only [bound,major h,sitePrice_nonneg L i]
  norm_num
  linarith only [boost_nn L i]

variable (R : Light L S)
include R

theorem point_loss (hi : i ∈ S) (hk : K ∈ sockets L 0.025 i) :
    loss L i K ≤ (levy) L i := by
  obtain ⟨A,B,ne,eq⟩ := (R.anchor i hi).two
  have h := paid_loss (R.anchor _ hi) eq ne
  rw [eq,mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact (le_add_of_nonneg_right (loss_nn ..)).trans h
  exact (le_add_of_nonneg_left (loss_nn ..)).trans h

theorem small_end (hi : i ∈ S) (hk : K ∈ sockets L 0.025 i)
    (mass : 1 ≤ (amt) L i K) : (incidentAt L S K).card ≤ 3 := by
  by_contra! many
  have n : (4:ℝ) ≤ (incidentAt L S K).card := by
    exact_mod_cast (show 4 ≤ (incidentAt L S K).card by omega)
  have h := R.strong_loss hi hk mass n (by norm_num) (t:=0.66) (by norm_num) (by norm_num)
  linarith only [h,R.point_loss hi hk,R.small _ hi]

theorem three_load (hi : i ∈ S) (hk : K ∈ sockets L 0.025 i)
    (mass : 1 ≤ (amt) L i K) (many : 3 ≤ (incidentAt L S K).card) :
    slots L i ≤ 6 ∧ ∀ j ∈ incidentAt L S K, slots L j ≤ 7 := by
  have n : (3:ℝ) ≤ (incidentAt L S K).card := by exact_mod_cast many
  constructor
  · apply six_slots
    have h := R.strong_loss hi hk mass n (by norm_num) (t:=0.848) (by norm_num) (by norm_num)
    linarith only [h,R.point_loss hi hk]
  intro j hj
  obtain ⟨hj,h⟩ := mem_filter.mp hj
  obtain ⟨x,hx⟩ := ((R.anchor i hi).inside _ hk).1
  have eq := R.active.common hj hi (((R.anchor j hj).inside _ h).2 hx)
    (((R.anchor i hi).inside _ hk).2 hx)
  have sum : 2.36 ≤ (raw) L (L.site j).level K := by
    rw [eq]
    linarith only [n,R.loaded hi hk mass]
  have p := loss_bound ((R.anchor j hj).heavy _ h) (by norm_num) sum
    (t:=0.85) (by norm_num) (by norm_num)
  apply seven_slots
  linarith only [p,R.point_loss hj h]

end Light
end Reservations.Assembly.Discount.Cutoff.Matching
#print axioms Reservations.Assembly.Discount.Cutoff.Matching.Light.debit
