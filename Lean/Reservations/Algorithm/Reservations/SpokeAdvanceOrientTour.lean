import Reservations.SpokeAdvanceOrientBranch
import Reservations.RegionalCreditQuote
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! An independently oriented comparison tour for a whole matching. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Orient
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 6400
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}


variable (B : Selection W) (full : ∀ R, (L.localPlan R).Full)
variable (F : Finset (Fin L.m))
local notation "P" => Rotation.plan W F

local notation "D" => layout B full F
local notation "κ" => Windows.clipped d
variable (cut : (B.family full).CutPass)
local notation "V" => valid B full F cut

open Manuscript

theorem clip (l : Fin B.sites.card) :
    (κ) ((D).keepOn l) = L.adjustedUnit (B.pick l) *
      (1 + anchorFee L (B.pick l) ((D).keepOn l)) ∧
    (κ) ((D).reserveOn l) = L.adjustedUnit (B.pick l) *
      (1 + anchorFee L (B.pick l) ((D).reserveOn l)) := by
  have u := Routed.clip_contact (mem_insert_self ..) (L.final_sub _ _ (B.first full l).final)
  have v := Routed.clip_contact (mem_insert_of_mem (mem_singleton_self _))
    (L.final_sub _ _ (B.second full l).final)
  by_cases h : B.pick l ∈ F
  · simp only [layout,if_pos h]
    exact ⟨u,v⟩
  simp only [layout,if_neg h]
  exact ⟨v,u⟩

theorem limits (stable : ∀ a l, a l = Action.on → (D).mixAllowed a l = (D).S l .on) (a : Fin B.sites.card → Action) (l : Fin B.sites.card) :
    ((V).orders a).Limits x (κ) (rates B full F) l := by
  have good := (B.inc _ (B.mem l)).1
  have hu := (connector_inputs L _ good).1
  obtain ⟨nonneg,small⟩ := loss_bound F good
  obtain ⟨lo,hi,hb,hr⟩ := W.limits_prices (B.pick l)
  refine ⟨hu.rate_low,hu.rate_high,(L.adjustedUnit_pos _).le,lo,min_le_left _ _,?_,?_,?_⟩
  · exact add_nonneg (add_nonneg nonneg (surcharge_nn ..)) (surcharge_nn ..)
  · intro h
    have he : a l = .on := (mem_filter.mp h).2
    obtain ⟨sub,defeq⟩ := on_eq B full F cut stable a l he
    refine ⟨sub,defeq.trans_le small,anchorFee L (B.pick l) ((D).keepOn l),
      anchorFee L (B.pick l) ((D).reserveOn l),surcharge_nn ..,?_,?_,?_⟩
    · change (κ) ((D).fixedOf l (a l)) ≤ _
      rw [he]
      exact (clip B full F l).1.le
    · change (κ) ((D).reserved l (a l)) ≤ _
      rw [he]
      exact (clip B full F l).2.le
    change ((V).tests a).deficit x l ((L.step (B.pick l)).rate x) + _ + _ ≤ _
    rw [defeq]
    exact le_rfl
  intro h
  cases he : a l with
  | on => exact (h (mem_filter.mpr ⟨mem_univ _,he⟩)).elim
  | offLeft =>
    by_cases r : B.pick l ∈ F
    · refine ⟨?_,hi,off_left_swap B full F cut a l he r⟩
      change (κ) ((D).fixedOf l (a l)) ≤ _
      rw [he]
      change (κ) ((P).b (B.pick l)) ≤ _
      rw [(Rotation.rotated W r).2.2.1]
      exact hr
    refine ⟨?_,hi,off_left_ordinary B full F cut a l he r⟩
    change (κ) ((D).fixedOf l (a l)) ≤ _
    rw [he]
    change (κ) ((P).b (B.pick l)) ≤ _
    rw [(unchanged W r).2.2.1]
    exact hb
  | offRight =>
    by_cases r : B.pick l ∈ F
    · refine ⟨?_,hi,off_right_swap B full F cut a l he r⟩
      change (κ) ((D).fixedOf l (a l)) ≤ _
      rw [he]
      change (κ) ((P).alt (B.pick l)) ≤ _
      rw [(Rotation.rotated W r).2.2.2]
      exact hb
    refine ⟨?_,hi,off_right_ordinary B full F cut a l he r⟩
    change (κ) ((D).fixedOf l (a l)) ≤ _
    rw [he]
    change (κ) ((P).alt (B.pick l)) ≤ _
    rw [(unchanged W r).2.2.2]
    exact hr

variable (sub : F ⊆ B.sites)
include cut sub in
theorem cancel (y : Vec (n+1)) (t : Terms B.sites.card) :
    (P).oldPrice x y - (∑ l, (D).surplus x y t l) =
      W.plan.oldPrice x y - (∑ l, (B.family full).surplus x y t l) := by
  have outside (j : Fin B.sitesᶜ.card) : B.keep j ∉ F := fun h =>
    (mem_compl.mp (B.sitesᶜ.orderEmbOfFin_mem rfl _)) (sub h)
  have sameB (j : Fin B.sitesᶜ.card) : (P).b ((D).ord j) = W.plan.b ((D).ord j) :=
    (Rotation.untouched W (outside j) y).1
  have sameI (j : Fin B.sitesᶜ.card) :
      (P).oldIncome x y ((D).ord j) = W.plan.oldIncome x y ((D).ord j) :=
    (Rotation.untouched W (outside j) y).2
  have sameA : (P).a = W.plan.a := rfl
  have sameG : (P).G = W.plan.G := rfl
  have sameS : (B.family full).site = (D).site := rfl
  simp only [oldPrice,Incidence.Plan.full,sameA,sameG,cost_add,cost_copies]
  rw [(V).price_split (fun i => y ((P).b i)),(V).price_split ((P).oldIncome x y),
      (V).price_split (fun i => y (W.plan.b i)),(V).price_split (W.plan.oldIncome x y)]
  simp only [SiteData.surplus,sameB,sameI,sameS,sum_sub_distrib]
  ring

include sub in
theorem benchmark (a : Fin B.sites.card → Action) :
    ((V).orders a).benchmark x (κ) (rates B full F) ≤ W.plan.oldPrice x (κ) := by
  have h := (V).benchmark_bound x (κ) (rates B full F) a
    (fun l => premiumCap_spec L (B.pick l) (B.displaced l))
  rw [cancel B full F cut sub] at h
  apply h.trans
  refine sub_le_self _ (sum_nonneg ?_)
  intro l _
  exact saved_nonneg («D» := B.family full) l


include cut sub in
theorem exact_financed (stable : ∀ a l, a l = Action.on → (D).mixAllowed a l = (D).S l .on)
    (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1) :
    (∑ l, (rates B full F).gain l) ≤ tourRoom W := by
  have h := tourOpt_le hc ((V).tour (by omega) hc hx unit (fun e => d.adjusted_ge (c e))
    (rates B full F) (limits B full F cut stable) (benchmark B full F cut sub))
  unfold tourRoom
  exact le_sub_comm.mp h

include cut sub in
theorem financed (stable : (D).StableLabels)
    (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1) :
    (∑ l, (rates B full F).gain l) ≤ tourRoom W :=
  exact_financed B full F cut sub ((D).stable_allowed stable) hn hc unit

end Reservations.Assembly.Discount.Cutoff.Orient
#print axioms Reservations.Assembly.Discount.Cutoff.Orient.financed
