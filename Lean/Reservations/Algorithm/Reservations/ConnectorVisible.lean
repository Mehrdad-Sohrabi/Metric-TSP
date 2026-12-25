import Reservations.OptimalOffers

/-!
# Forward parity decisions that ignore the connector's own kept link

`Connectors.Family.visible` reads the parities of the two tested sides of step `i` in the
whole exterior graph, which contains the kept link `fixed i` of connector `i` itself. In
Draft §12.5 (lines 5269–5363) that kept link depends on the decision at `i`: the other
member's anchor link when the connector is on, the partner's cheapest link to `C₀` when it
is off. It crosses the side that is *not* tested in that plan, so the visible counts move
from one side to the other between the two deactivations, and `Family.Causal` fails
(`Family.not_causal_of_shift` in `SplitTree.lean`).

The paper decides from the counts of *earlier* edges. This file formalizes that rule:

* `outsideAt a i` is the exterior graph without the kept link of connector `i`;
* `CausalAt` asks that the parities visible in it at step `i` depend only on earlier choices;
* `OwnFixed` asks that the kept link of a connector never crosses its own tested side, which
  holds for all three plans of the paper's recipe.

Under these two conditions a self-consistent choice vector still exists and satisfies
`Connectors.decisions` (`commitAt`), so the tour and gain theorems go through unchanged
(`tourAt`, `gain_tourAt`). `Grid.ConnectorPlanAt` is the corresponding connector plan; its
tour enters the payment inequality through `Directed.optimal_ge_tour`
(`Directed.connectorAt_credit`). No existing definition is changed.
-/
noncomputable section
namespace Reservations.Incidence.Plan.Attachments.Connectors.Family
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 2000000
variable {n m k : ℕ} {c x : Vec n} (F : Family n m k)

/-- The exterior graph seen at step `i`: `outside` without the kept link of connector `i`. -/
def outsideAt (a : Fin k → Action) (i : Fin k) :=
  (F.orders a).start + copies (univ.erase i) (F.orders a).fixed + copies univ (F.K a)

/-- The forward decision read from the earlier edges only. -/
def visibleAt (a : Fin k → Action) (i : Fin k) :=
  choice (crossings (F.U i) (F.outsideAt a i)) (crossings (F.V i) (F.outsideAt a i))

/-- Causality for the decisions read from the earlier edges. -/
def CausalAt : Prop :=
  ∀ a b i, (∀ j, j < i → a j = b j) → F.visibleAt a i = F.visibleAt b i

/-- The kept link of a connector never crosses its own tested side. -/
def OwnFixed : Prop :=
  ∀ a i, (F.orders a).fixed i ∉ cutEdges ((F.tests a).U i)

theorem crossings_add (A : Finset (Fin n)) (M N : Edges n) :
    crossings A (M + N) = crossings A M + crossings A N := by
  simp only [crossings,Multiset.filter_add,Multiset.card_add]

theorem crossings_single {A : Finset (Fin n)} {e : Label n} (h : e ∉ cutEdges A) :
    crossings A {e} = 0 := by
  simp [crossings,h]

theorem outside_split (a : Fin k → Action) (i : Fin k) :
    F.outside a = F.outsideAt a i + {(F.orders a).fixed i} := by
  unfold outside outsideAt exterior
  have hc : copies (univ : Finset (Fin k)) (F.orders a).fixed =
      (F.orders a).fixed i ::ₘ copies (univ.erase i) (F.orders a).fixed := by
    unfold copies
    conv_lhs => rw [← insert_erase (mem_univ i)]
    rw [insert_val_of_notMem (notMem_erase i univ),Multiset.map_cons]
  rw [hc,← Multiset.singleton_add]
  abel

/-- **Self-consistent decisions from earlier edges.** -/
theorem commitAt (h : F.CausalAt) (own : F.OwnFixed) :
    ∃ a, (F.orders a).decisions (F.K a) := by
  obtain ⟨a,ha⟩ := forward F.visibleAt h
  refine ⟨a,?_⟩
  intro i
  have hh := ha i
  have ex : (F.orders a).exterior (F.K a) = F.outsideAt a i + {(F.orders a).fixed i} :=
    F.outside_split a i
  have cnt : crossings ((F.tests a).U i) ((F.orders a).exterior (F.K a)) =
      crossings ((F.tests a).U i) (F.outsideAt a i) := by
    rw [ex,crossings_add,crossings_single (own a i),add_zero]
  simp only [cnt]
  rw [F.sides a i]
  simp only [F.active]
  unfold visibleAt choice at hh
  by_cases l : Even (crossings (F.U i) (F.outsideAt a i))
  · by_cases r : Even (crossings (F.V i) (F.outsideAt a i))
    · simp [l,r] at hh
      simp [hh,l]
    simp [l,r] at hh
    simpa [hh] using Nat.not_even_iff_odd.mp r
  simp [l] at hh
  simpa [hh] using Nat.not_even_iff_odd.mp l

theorem tourAt (h : F.CausalAt) (own : F.OwnFixed) (hn : 3 ≤ n) (hc : IsMetric c)
    (hx : x ∈ subtourLP n) (d : Vec n) (hd : ∀ e, c e ≤ d e) :
    ∃ a, let P := F.plan a
      let C := F.orders a
      TourAt c (cost d C.remainder + lpCost c x / 2 -
        (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) +
        ∑ i, C.expense x d i) := by
  obtain ⟨a,ha⟩ := F.commitAt h own
  obtain ⟨R,hs,ho⟩ := (choose_pairs (F.tests a).core (F.plan a).a (F.plan a).b (F.plan a).U
    (F.plan a).across (F.plan a).away (F.plan a).earlier univ).choose_spec
  exact ⟨a,(F.orders a).tour hn hc hx d hd (R:=R)
    (fun i => hs i (mem_univ _)) (fun i => ho i (mem_univ _)) ha⟩

theorem gain_tourAt (h : F.CausalAt) (own : F.OwnFixed)
    (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, c e ≤ d e) (t : Terms k)
    (g : ∀ a i, (F.orders a).Limits x d t i) :
    ∃ a, TourAt c ((F.orders a).benchmark x d t + lpCost c x / 2 - ∑ i, t.gain i) := by
  obtain ⟨a,v,w,hw,ht⟩ := F.tourAt h own hn hc hx d hd
  refine ⟨a,v,w,hw,ht.trans ?_⟩
  have hh := sum_le_sum (s:=univ) fun i _ => (F.orders a).save hx (g a i)
  rw [sum_add_distrib] at hh
  unfold benchmark
  linarith only [hh]

/-- Deletion stability for the earlier-edge rule, isolated as in `causal_of_local`. -/
theorem causalAt_of_local
    (h : ∀ (a b : Fin k → Action) (i : Fin k), (∀ j, j < i → a j = b j) →
      crossings (F.U i) (F.outsideAt a i) = crossings (F.U i) (F.outsideAt b i) ∧
      crossings (F.V i) (F.outsideAt a i) = crossings (F.V i) (F.outsideAt b i)) :
    F.CausalAt := by
  intro a b i hab
  obtain ⟨h₁,h₂⟩ := h a b i hab
  unfold visibleAt
  rw [h₁,h₂]

end Reservations.Incidence.Plan.Attachments.Connectors.Family

namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing Column Bands Bands.Schedules
open Incidence Incidence.Plan Incidence.Plan.Attachments Attachments.Connectors
set_option maxHeartbeats 2000000
variable {n m k : ℕ} {c x d' : Vec n}

/-- A connector plan whose forward decisions read the earlier edges only. -/
structure ConnectorPlanAt (x d' : Vec n) (m k : ℕ) where
  orders : Family n m k
  past : orders.CausalAt
  own : orders.OwnFixed
  t : Terms k
  valid : ∀ a i, (orders.orders a).Limits x d' t i

namespace ConnectorPlanAt
variable (B : ConnectorPlanAt x d' m k)

def gain := ∑ i, B.t.gain i

def bounded (b : ℝ) := ∀ a, (B.orders.orders a).benchmark x d' B.t ≤ b

/-- A bound on the benchmarks of all completions gives a tour. -/
theorem tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) (unit : lpCost c x = 1)
    (hd : ∀ e, c e ≤ d' e) {b : ℝ} (h : B.bounded b) :
    TourAt c (b + 1/2 - B.gain) := by
  obtain ⟨a,ha⟩ := B.orders.gain_tourAt B.past B.own hn hc hx d' hd B.t B.valid
  rw [unit] at ha
  exact ha.mono (sub_le_sub (add_le_add (h a) le_rfl) le_rfl)

end ConnectorPlanAt

/-- The connector plan with no connector satisfies both conditions trivially. -/
def baseConnectorPlanAt (P : Plan n m) :
    ConnectorPlanAt x d' m 0 where
  orders :=
    { plan := fun _ => P
      tests := fun _ =>
        { core := P.G
          edge := Fin.elim0
          U := Fin.elim0
          A := Fin.elim0
          B := Fin.elim0
          S := Fin.elim0
          base := by simp [copies]
          joined := fun i => i.elim0
          link := fun i => i.elim0
          allow := fun i => i.elim0 }
      orders := fun _ =>
        { active := ∅
          start := P.G
          pair := Fin.elim0
          fixed := Fin.elim0
          base := by simp [copies]
          unique := fun i => i.elim0
          off := fun i => i.elim0 }
      U := Fin.elim0
      V := Fin.elim0
      active := fun _ i => i.elim0
      sides := fun _ i => i.elim0 }
  past := fun _ _ i => i.elim0
  own := fun _ i => i.elim0
  t := ⟨Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0⟩
  valid := fun _ i => i.elim0

end Reservations.Grid

namespace Reservations.Directed
open Funded Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x d' : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
variable {L : D.Schedules hx} {T K₀ : Finset (Label (n+1))}

/-- A connector plan with earlier-edge decisions (the split tree or the later-contact tree of
Draft §12.5) adds `17.25·max 0 (1 + D₀ - b + gain - totalScore)` to the guaranteed allowance,
for any bound `b` on the benchmarks of its completions. -/
theorem connectorAt_credit (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (W : Realized L T) (hd : ∀ e, c e ≤ d' e) {m k : ℕ}
    (B : ConnectorPlanAt x d' m k) {b : ℝ} (hb : B.bounded b) :
    let g := metricData hn hc hx unit ht
    allowanceTotal W (guaranteed W hc) +
        17.25*max 0 (1 + g.D D.u - b + B.gain - totalScore W hc (g.H D.u)) ≤
      allowanceTotal W (optimalOffers W hc (g.H D.u) (g.D D.u)) := by
  intro g
  have h := optimal_ge_tour hc W (g.H D.u) (g.D D.u) (B.tour hn hc hx unit hd hb)
    (by_score W hn hc unit ht)
  have e : 3/2 + g.D D.u - (b + 1/2 - B.gain) - totalScore W hc (g.H D.u) =
      1 + g.D D.u - b + B.gain - totalScore W hc (g.H D.u) := by ring
  rw [e] at h
  exact h

end Reservations.Directed
