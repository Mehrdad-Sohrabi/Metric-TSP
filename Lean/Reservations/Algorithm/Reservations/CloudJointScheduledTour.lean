import Reservations.CloudJointSchedule
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The clipped benchmark and the gain of the two orientations. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Orient.Timed
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 2300000
set_option maxRecDepth 6400
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}


variable (B : Selection W) (full : ∀ R, (L.localPlan R).Full)
variable (F : Finset (Fin L.m))
local notation "P" => Rotation.plan W F

local notation "D" => layout B full F
local notation "κ" => Windows.clipped d

local notation "ℓ" => bandNum L
variable (cut : (layout B full F).Staged (bandNum L) W.plan.b)
local notation "V" => valid B full F cut

theorem on_eq (stable : ∀ a l, a l = Action.on → (D).timedAllowed ((D).place (ℓ)) ((D).ticket (ℓ)) a l = (D).S l .on) (a : Fin B.sites.card → Action)
    (l : Fin B.sites.card) (hon : a l = .on) :
    ((V).tests a).S l ⊆ cutEdges (((V).tests a).U l) ∧
    ((V).tests a).deficit x l ((L.step (B.pick l)).rate x) = loss L F (B.pick l) := by
  have hU : ((V).tests a).U l = (P).U (B.pick l) := by
    change (D).tested l (a l) = _
    rw [hon]
    rfl
  have hS : ((V).tests a).S l = (D).S l .on := stable a l hon
  rw [Ranked.deficit,hU,hS]
  by_cases h : B.pick l ∈ F
  · rw [(Rotation.rotated W h).1,loss,if_pos h]
    have hs : (D).S l .on = L.finalLabels (B.pick l) (L.V (B.pick l)) := by
      simp only [layout,if_pos h] <;> rfl
    rw [hs,Rotation.shortfall_eq]
    exact ⟨(Rotation.final_subset L _).trans (between_sub_cut (L.principal_disjoint_V _)),rfl⟩
  rw [(unchanged W h).1,loss,if_neg h]
  have hs : (D).S l .on = L.finalLabels (B.pick l) (L.U (B.pick l)) := by
    simp only [layout,if_neg h] <;> rfl
  rw [hs]
  exact ⟨(L.finalLabels_sub _).trans (between_sub_cut (L.principal_disjoint_U _)),L.deficit_eq _⟩

theorem off_left_swap (a : Fin B.sites.card → Action) (l : Fin B.sites.card)
    (hl : a l = .offLeft) (h : B.pick l ∈ F) :
    ((V).tests a).forbidden x l ≤ 0.063 := by
  obtain ⟨u,v,_⟩ := Rotation.rotated W h
  have cc : (P).C = L.C := W.principal
  have hS : ∀ f ∈ (D).S l (a l), Links ((P).U (B.pick l))
      ((P).W (B.pick l) ∪ (P).C (B.pick l)) f := by
    intro f hf
    simp only [layout,hl,if_pos h] at hf
    rw [u,v,cc]
    exact (mem_filter.mp hf).2
  have heq := cut.allowed_offLeft a hl hS
  refine Ranked.forbiddenW_le ((V).tests a)
    (connector_inputs L _ (B.inc _ (B.mem l)).1).2.1 l ?_ ?_
  · change (D).tested l (a l) = _
    rw [hl]
    exact u
  · change (D).timedAllowed ((D).place (ℓ)) ((D).ticket (ℓ)) a l = _
    rw [heq,hl]
    simp only [layout,if_pos h] <;> rfl

theorem off_left_ordinary (a : Fin B.sites.card → Action) (l : Fin B.sites.card)
    (hl : a l = .offLeft) (h : B.pick l ∉ F) :
    ((V).tests a).forbidden x l ≤ 0.063 := by
  obtain ⟨u,v,_⟩ := unchanged W h
  have cc : (P).C = L.C := W.principal
  have hS : ∀ f ∈ (D).S l (a l), Links ((P).U (B.pick l))
      ((P).W (B.pick l) ∪ (P).C (B.pick l)) f := by
    intro f hf
    simp only [layout,hl,if_neg h] at hf
    rw [u,v,cc]
    exact (mem_filter.mp hf).2
  have heq := cut.allowed_offLeft a hl hS
  refine Ranked.forbidden_le ((V).tests a)
    (connector_inputs L _ (B.inc _ (B.mem l)).1).1 l ?_ ?_
  · change (D).tested l (a l) = _
    rw [hl]
    exact u
  · change (D).timedAllowed ((D).place (ℓ)) ((D).ticket (ℓ)) a l = _
    rw [heq,hl]
    simp only [layout,if_neg h] <;> rfl

theorem off_right_swap (a : Fin B.sites.card → Action) (l : Fin B.sites.card)
    (hl : a l = .offRight) (h : B.pick l ∈ F) :
    ((V).tests a).forbidden x l ≤ 0.063 := by
  obtain ⟨u,v,_⟩ := Rotation.rotated W h
  have cc : (P).C = L.C := W.principal
  have hS : ∀ f ∈ (D).S l (a l), Links ((P).W (B.pick l))
      ((P).U (B.pick l) ∪ (P).C (B.pick l)) f := by
    intro f hf
    simp only [layout,hl,if_pos h] at hf
    rw [u,v,cc]
    exact (mem_filter.mp hf).2
  have heq := cut.allowed_offRight a hl hS
  refine Ranked.forbidden_le ((V).tests a)
    (connector_inputs L _ (B.inc _ (B.mem l)).1).1 l ?_ ?_
  · change (D).tested l (a l) = _
    rw [hl]
    exact v
  · change (D).timedAllowed ((D).place (ℓ)) ((D).ticket (ℓ)) a l = _
    rw [heq,hl]
    simp only [layout,if_pos h] <;> rfl

theorem off_right_ordinary (a : Fin B.sites.card → Action) (l : Fin B.sites.card)
    (hl : a l = .offRight) (h : B.pick l ∉ F) :
    ((V).tests a).forbidden x l ≤ 0.063 := by
  obtain ⟨u,v,_⟩ := unchanged W h
  have cc : (P).C = L.C := W.principal
  have hS : ∀ f ∈ (D).S l (a l), Links ((P).W (B.pick l))
      ((P).U (B.pick l) ∪ (P).C (B.pick l)) f := by
    intro f hf
    simp only [layout,hl,if_neg h] at hf
    rw [u,v,cc]
    exact (mem_filter.mp hf).2
  have heq := cut.allowed_offRight a hl hS
  refine Ranked.forbiddenW_le ((V).tests a)
    (connector_inputs L _ (B.inc _ (B.mem l)).1).2.1 l ?_ ?_
  · change (D).tested l (a l) = _
    rw [hl]
    exact v
  · change (D).timedAllowed ((D).place (ℓ)) ((D).ticket (ℓ)) a l = _
    rw [heq,hl]
    simp only [layout,if_neg h] <;> rfl


open Manuscript
theorem limits (stable : ∀ a l, a l = Action.on → (D).timedAllowed ((D).place (ℓ)) ((D).ticket (ℓ)) a l = (D).S l .on) (a : Fin B.sites.card → Action) (l : Fin B.sites.card) :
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
theorem exact_financed (stable : ∀ a l, a l = Action.on → (D).timedAllowed ((D).place (ℓ)) ((D).ticket (ℓ)) a l = (D).S l .on)
    (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1) :
    (∑ l, (rates B full F).gain l) ≤ tourRoom W := by
  have h := tourOpt_le hc ((V).tour (by omega) hc hx unit (fun e => d.adjusted_ge (c e))
    (rates B full F) (limits B full F cut stable) (benchmark B full F cut sub))
  unfold tourRoom
  exact le_sub_comm.mp h


include cut sub in
theorem financed (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1) :
    (∑ l, (rates B full F).gain l) ≤ tourRoom W :=
  exact_financed B full F cut sub (fun _ _ h => cut.allowed_on h) hn hc unit

end Reservations.Assembly.Discount.Cutoff.Orient.Timed
