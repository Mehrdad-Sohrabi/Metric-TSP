import Reservations.AdditionalTrees

/-!
# Actual prices of the three candidate pair trees

Each family chooses its own parity outcome. Neither the connector
price nor the switch price assumes an upper bound on the remaining
ordinary list. Compare each against the available tours.
-/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing Column Bands Bands.Schedules
open Incidence Incidence.Plan Incidence.Plan.Attachments Attachments.Connectors
set_option maxHeartbeats 2200000
variable {n m k : ℕ} {c x d' : Vec n}

namespace ConnectorPlan
variable (B : ConnectorPlan x d' m k)

def commit := (B.orders.commit B.past).choose

def price :=
  let P := B.orders.plan B.commit
  let C := B.orders.orders B.commit
  cost d' C.remainder -
      (∑ i, both (P.rate x i) (d' (P.alt i)) (d' (P.a i)) (d' (P.b i))) +
        ∑ i, C.expense x d' i

theorem actual (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) (unit : lpCost c x = 1)
    (hd : ∀ e, c e ≤ d' e) : TourAt c (B.price + 1/2) := by
  let a := B.commit
  let F := B.orders
  obtain ⟨R,hs,ho⟩ := (choose_pairs (F.tests a).core (F.plan a).a (F.plan a).b (F.plan a).U
    (F.plan a).across (F.plan a).away (F.plan a).earlier univ).choose_spec
  have h := (F.orders a).tour hn hc hx d' hd (R:=R) (K:=F.K a)
    (fun i => hs i (mem_univ _)) (fun i => ho i (mem_univ _))
    (B.orders.commit B.past).choose_spec
  rw [unit] at h
  apply h.mono
  dsimp only [F,a,price]
  exact le_of_eq (by ring)

theorem bound (hx : x ∈ subtourLP n) :
    B.price + B.gain ≤ (B.orders.orders B.commit).benchmark x d' B.t := by
  have hh := sum_le_sum (s:=univ) fun i _ =>
    (B.orders.orders B.commit).save hx (B.valid B.commit i)
  rw [sum_add_distrib] at hh
  dsimp only [price,gain,benchmark]
  linear_combination hh

end ConnectorPlan

structure TreeOffers (x d' : Vec n) where
  m₁ : ℕ
  k₁ : ℕ
  m₂ : ℕ
  k₂ : ℕ
  m₃ : ℕ
  k₃ : ℕ
  split : ConnectorPlan x d' m₁ k₁
  later : ConnectorPlan x d' m₂ k₂
  spoke : SpokePlan x d' m₃ k₃

variable {D : Bands c x} {hx : x ∈ subtourLP n} {L : D.Schedules hx}
    {T K₀ : Finset (Label n)} (W : Realized L T) (F : TreeOffers x d')

def initial (hc : IsMetric c) (H D₀ : ℝ) :=
  1 + D₀ - (baseline W H).full - floorPrice L hc

def TreeOffers.raw (hc : IsMetric c) (H D₀ : ℝ) : Additional :=
  ⟨initial W hc H D₀-windowBalance L hc-F.split.price,
   initial W hc H D₀-F.later.price,initial W hc H D₀-F.spoke.net⟩

theorem TreeOffers.actual (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hd : ∀ e, c e ≤ d' e) (H D₀ : ℝ) :
    Modified W hc H D₀ (F.raw W hc H D₀) := by
  dsimp only [Modified,improvement,raw,initial]
  refine ⟨fun _ => (F.split.actual hn hc hx unit hd).mono ?_,
    fun _ => (F.later.actual hn hc hx unit hd).mono ?_,
    fun _ => (F.spoke.tour hn hc hx unit hd).mono ?_⟩ <;> exact le_of_eq (by ring)

def Additional.best (a b : Additional) : Additional :=
  ⟨max a.split b.split,max a.later b.later,max a.spokes b.spokes⟩

theorem Modified.best {hc : IsMetric c} {H D₀ : ℝ} {a b : Additional}
    (ha : Modified W hc H D₀ a) (hb : Modified W hc H D₀ b) :
    Modified W hc H D₀ (a.best b) := by
  obtain ⟨a₁,a₂,a₃⟩ := ha
  obtain ⟨b₁,b₂,b₃⟩ := hb
  dsimp only [Modified,Additional.best]
  refine ⟨?_,?_,?_⟩
  · rw [max_def]; split; exact b₁; exact a₁
  · rw [max_def]; split; exact b₂; exact a₂
  rw [max_def]; split; exact b₃; exact a₃

def TreeOffers.offers (hc : IsMetric c) (H D₀ : ℝ) :=
  (F.raw W hc H D₀).best (withBonus W hc (surplusAgainst W W hc))

theorem TreeOffers.modified (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (hT : Greedy L.priorityKey T) (hd : ∀ e, c e ≤ d' e) :
    let m := metricData hn hc hx unit ht
    Modified W hc (m.H D.u) (m.D D.u) (F.offers W hc (m.H D.u) (m.D D.u)) :=
  Modified.best W (F.actual W hn hc unit hd _ _)
    (paid_modifications W (surplus_tour W W hn hc unit ht hT))

theorem TreeOffers.pays (hc : IsMetric c) (H D₀ : ℝ)
    (split : F.split.bounded (initial W hc H D₀-windowBalance L hc))
    (later : F.later.bounded (initial W hc H D₀)) :
    allowanceTotal W (proposals W F.split F.later F.spoke hc H D₀) ≤
      allowanceTotal W (F.offers W hc H D₀) := by
  have h₁ := (F.split.bound hx).trans (split _)
  have h₂ := (F.later.bound hx).trans (later _)
  have h₃ := le_max_left (F.raw W hc H D₀).split (withBonus W hc (surplusAgainst W W hc)).split
  have h₄ := le_max_left (F.raw W hc H D₀).later (withBonus W hc (surplusAgainst W W hc)).later
  have h₅ := le_max_left (F.raw W hc H D₀).spokes (withBonus W hc (surplusAgainst W W hc)).spokes
  dsimp only [allowanceTotal,proposals,offers,Additional.best,raw,initial] at *
  linarith only [h₁,h₂,h₃,h₄,h₅]

end Reservations.Grid
