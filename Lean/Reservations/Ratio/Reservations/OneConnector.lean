import Reservations.ConnectorVisible
import Reservations.SplitTree

/-!
# One connector of Draft §12.5 as a connector plan

The paper's recipe at one site (Draft lines 5269–5285 and 5325–5329), on top of a base plan
`P` of ordinary removals:

* **on** — displace an edge `e` of `P.G`, keep the pair label `UW` and the partner's anchor
  link, and reserve the tested member's anchor link;
* **offLeft** — keep `P.G`, reserve `UW` with the first member tested, keep the partner's
  cheapest link to `C₀`;
* **offRight** — the same with the second member tested and the first member's link kept.

`OneConnector` lists the local facts the construction uses: graph facts at the site, the
displaced edge being reconnected by the connector, the kept links not crossing the tested
side, and the site lying away from the displaced edge and the ordinary pair links. From them
the three plans form a `Grid.ConnectorPlanAt` with one connector. Its tour bound enters the
payment inequality through `Directed.connectorAt_credit`.

These facts are not derived here from `Realized` data; they are the paper's local claims at a
single site, stated precisely.
-/
noncomputable section
namespace Reservations.Incidence.Plan
open Finset TSPGap RecursiveTSP.Pricing Attachments Attachments.Connectors
set_option maxHeartbeats 2000000
variable {n m : ℕ}

theorem copies_one (f : Fin 1 → Label n) : copies (univ : Finset (Fin 1)) f = {f 0} := by
  simp [copies,Finset.univ_unique]

theorem Preserves.extend (G N : Edges n) : Preserves G (G + N) :=
  fun _ hn e he => hn e (Multiset.mem_add.mpr (.inl he))

/-- The local facts of one connector at one site, over a base plan `P`. -/
structure OneConnector (P : Plan n m) where
  /-- the displaced edge -/
  e : Label n
  /-- the pair label `UW` -/
  pair : Label n
  /-- the partner's anchor link, kept when on -/
  keepOn : Label n
  /-- the tested member's anchor link, reserved when on -/
  reserveOn : Label n
  /-- the second member's cheapest link to `C₀`, kept when off on the first side -/
  keepLeft : Label n
  /-- the first member's cheapest link to `C₀`, kept when off on the second side -/
  keepRight : Label n
  /-- the two members -/
  U : Finset (Fin n)
  V : Finset (Fin n)
  /-- endpoint sets and allowed labels of the reserved edge in each plan -/
  A : Action → Finset (Fin n)
  B : Action → Finset (Fin n)
  S : Action → Finset (Label n)
  mem : e ∈ P.G
  reach : ∀ u ∈ e, ∀ v ∈ e,
    (support (P.G.erase e + ({keepOn} + {pair} + {reserveOn}))).Reachable u v
  loopOn : ∀ f ∈ P.G.erase e + ({keepOn} + {pair} + {reserveOn}), ¬f.IsDiag
  loopLeft : ∀ f ∈ P.G + ({keepLeft} + {pair}), ¬f.IsDiag
  loopRight : ∀ f ∈ P.G + ({keepRight} + {pair}), ¬f.IsDiag
  joinedOn : Joined (P.G.erase e + {keepOn} + {pair}) (A .on) ∧
    Joined (P.G.erase e + {keepOn} + {pair}) (B .on)
  joinedLeft : Joined (P.G + {keepLeft}) (A .offLeft) ∧ Joined (P.G + {keepLeft}) (B .offLeft)
  joinedRight : Joined (P.G + {keepRight}) (A .offRight) ∧
    Joined (P.G + {keepRight}) (B .offRight)
  linkOn : Links (A .on) (B .on) reserveOn
  linkLeft : Links (A .offLeft) (B .offLeft) pair
  linkRight : Links (A .offRight) (B .offRight) pair
  allow : ∀ s f, f ∈ S s → Links (A s) (B s) f
  /-- the kept pair crosses the tested side (`Connectors.unique`) -/
  cross : pair ∈ cutEdges U
  /-- the kept links never cross the tested side (`OwnFixed`) -/
  ownOn : keepOn ∉ cutEdges U
  ownLeft : keepLeft ∉ cutEdges U
  ownRight : keepRight ∉ cutEdges V
  /-- the site lies away from the displaced edge and from the ordinary pair links -/
  farU : e ∉ cutEdges U
  farV : e ∉ cutEdges V
  ordinary : ∀ j, P.a j ∉ cutEdges U ∧ P.a j ∉ cutEdges V ∧
    P.b j ∉ cutEdges U ∧ P.b j ∉ cutEdges V

namespace OneConnector
variable {P : Plan n m} (O : OneConnector P)

/-- The graph of each plan. -/
def graph : Action → Edges n
  | .on => P.G.erase O.e + ({O.keepOn} + {O.pair} + {O.reserveOn})
  | .offLeft => P.G + ({O.keepLeft} + {O.pair})
  | .offRight => P.G + ({O.keepRight} + {O.pair})

theorem preserves : ∀ s, Preserves P.G (O.graph s)
  | .on => Preserves.displace O.mem O.reach
  | .offLeft => Preserves.extend _ _
  | .offRight => Preserves.extend _ _

theorem loopless : ∀ s, ∀ f ∈ O.graph s, ¬f.IsDiag
  | .on => O.loopOn
  | .offLeft => O.loopLeft
  | .offRight => O.loopRight

/-- The plan of each choice: the base plan rewired to that graph. -/
def plan (s : Action) : Plan n m := P.rewire (O.graph s) (O.preserves s) (O.loopless s)

/-- The core of each plan: start, kept link and active pair. -/
def core : Action → Edges n
  | .on => P.G.erase O.e + {O.keepOn} + {O.pair}
  | .offLeft => P.G + {O.keepLeft}
  | .offRight => P.G + {O.keepRight}

def reserved : Action → Label n
  | .on => O.reserveOn
  | .offLeft => O.pair
  | .offRight => O.pair

def tested : Action → Finset (Fin n)
  | .offRight => O.V
  | _ => O.U

def start : Action → Edges n
  | .on => P.G.erase O.e
  | _ => P.G

def kept : Action → Label n
  | .on => O.keepOn
  | .offLeft => O.keepLeft
  | .offRight => O.keepRight

theorem graph_eq (s : Action) : O.graph s = O.core s + {O.reserved s} := by
  cases s <;> simp only [graph,core,reserved,add_assoc]

theorem joined (s : Action) : Joined (O.core s) (O.A s) ∧ Joined (O.core s) (O.B s) := by
  cases s
  · exact O.joinedOn
  · exact O.joinedLeft
  · exact O.joinedRight

theorem link (s : Action) : Links (O.A s) (O.B s) (O.reserved s) := by
  cases s
  · exact O.linkOn
  · exact O.linkLeft
  · exact O.linkRight

/-- The attachments of each plan: one reserved edge. -/
def tests (s : Action) : Attachments (O.plan s) 1 where
  core := O.core s
  edge := fun _ => O.reserved s
  U := fun _ => O.tested s
  A := fun _ => O.A s
  B := fun _ => O.B s
  S := fun _ => O.S s
  base := by
    change O.graph s = _
    rw [copies_one,O.graph_eq]
  joined := fun i => by
    have h : (Iio i : Finset (Fin 1)) = ∅ := by
      have : i = 0 := Subsingleton.elim _ _
      subst this
      ext j
      simp only [mem_Iio,Finset.notMem_empty,iff_false]
      exact Fin.not_lt_zero j
    rw [h]
    simpa [copies] using O.joined s
  link := fun _ => O.link s
  allow := fun _ f hf => O.allow s f hf

/-- The connectors of each plan: active exactly when on. -/
def orders (s : Action) : Connectors (O.tests s) where
  active := if s = .on then univ else ∅
  start := O.start s
  pair := fun _ => O.pair
  fixed := fun _ => O.kept s
  base := by
    change O.core s = _
    cases s <;> simp [core,start,kept,copies]
  unique := fun i j hj => by
    have : j = i := Subsingleton.elim _ _
    subst this
    cases s
    · simpa [tests,tested] using O.cross
    · simp at hj
    · simp at hj
  off := fun i hi => by
    have : i = 0 := Subsingleton.elim _ _
    subst this
    cases s
    · simp at hi
    · rfl
    · rfl

/-- The family over the three choices of the single connector. -/
def family : Connectors.Family n m 1 where
  plan := fun a => O.plan (a 0)
  tests := fun a => O.tests (a 0)
  orders := fun a => O.orders (a 0)
  U := fun _ => O.U
  V := fun _ => O.V
  active := fun a i => by
    have : i = 0 := Subsingleton.elim _ _
    subst this
    cases a 0 <;> simp [orders]
  sides := fun a i => by
    have : i = 0 := Subsingleton.elim _ _
    subst this
    cases a 0 <;> simp [tests,tested]

theorem crossings_copies_zero {k : ℕ} {A : Finset (Fin n)} (K : Fin k → Label n)
    (h : ∀ j, K j ∉ cutEdges A) : crossings A (copies univ K) = 0 := by
  unfold crossings copies
  rw [Multiset.card_eq_zero,Multiset.filter_eq_nil]
  intro e he
  obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp he
  exact h j

theorem crossings_erase {A : Finset (Fin n)} {G : Edges n} {e : Label n} (he : e ∈ G)
    (h : e ∉ cutEdges A) : crossings A (G.erase e) = crossings A G := by
  conv_rhs => rw [← Multiset.cons_erase he,← Multiset.singleton_add]
  rw [Family.crossings_add,Family.crossings_single h,zero_add]

/-- At the single connector the visible counts are those of the base graph: the kept link is
excluded, the displaced edge and the ordinary pair links do not cross the members. -/
theorem visible_counts (a : Fin 1 → Action) (i : Fin 1) {A : Finset (Fin n)}
    (he : O.e ∉ cutEdges A) (hk : ∀ j, P.a j ∉ cutEdges A ∧ P.b j ∉ cutEdges A) :
    crossings A (O.family.outsideAt a i) = crossings A P.G := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have hK : ∀ j, O.family.K a j ∉ cutEdges A := by
    intro j
    obtain ⟨R,hs,_⟩ := (choose_pairs (O.family.tests a).core (O.family.plan a).a
      (O.family.plan a).b (O.family.plan a).U (O.family.plan a).across (O.family.plan a).away
      (O.family.plan a).earlier univ).choose_spec
    rcases hs j (mem_univ _) with ⟨h,_⟩|⟨h,_⟩
    · change _ = P.a j at h
      unfold Family.K
      rw [h]
      exact (hk j).1
    · change _ = P.b j at h
      unfold Family.K
      rw [h]
      exact (hk j).2
  have he0 : (univ : Finset (Fin 1)).erase 0 = ∅ := by
    ext j
    simp [Subsingleton.elim j 0]
  unfold Family.outsideAt
  rw [he0,Family.crossings_add,Family.crossings_add,crossings_copies_zero _ hK]
  simp only [copies,Finset.empty_val,Multiset.map_zero,add_zero]
  change crossings A (O.start (a 0)) + crossings A 0 = _
  simp only [crossings,Multiset.filter_zero,Multiset.card_zero,add_zero]
  cases a 0
  · exact crossings_erase O.mem he
  · rfl
  · rfl

theorem family_causalAt : O.family.CausalAt := by
  apply Family.causalAt_of_local
  intro a b i _
  have hU : ∀ j, P.a j ∉ cutEdges O.U ∧ P.b j ∉ cutEdges O.U :=
    fun j => ⟨(O.ordinary j).1,(O.ordinary j).2.2.1⟩
  have hV : ∀ j, P.a j ∉ cutEdges O.V ∧ P.b j ∉ cutEdges O.V :=
    fun j => ⟨(O.ordinary j).2.1,(O.ordinary j).2.2.2⟩
  change crossings O.U _ = crossings O.U _ ∧ crossings O.V _ = crossings O.V _
  rw [O.visible_counts a i O.farU hU,O.visible_counts b i O.farU hU,
    O.visible_counts a i O.farV hV,O.visible_counts b i O.farV hV]
  exact ⟨rfl,rfl⟩

theorem family_own : O.family.OwnFixed := by
  intro a i
  change O.kept (a 0) ∉ cutEdges (O.tested (a 0))
  cases a 0
  · exact O.ownOn
  · exact O.ownLeft
  · exact O.ownRight

/-- The connector plan of one site, for terms satisfying the limits in each of its plans. -/
def connectorPlan {x d : Vec n} (t : Terms 1) (lim : ∀ s, (O.orders s).Limits x d t 0) :
    Grid.ConnectorPlanAt x d m 1 where
  orders := O.family
  past := O.family_causalAt
  own := O.family_own
  t := t
  valid := fun a i => by
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    exact lim (a 0)

/-- **Tour bound of one connector.** With terms satisfying the limits in the three plans and a
common bound `b` on their benchmarks, there is a tour of cost at most
`b + 1/2 - u(w - loss)`. -/
theorem tour {c x d : Vec n} (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) (hd : ∀ e, c e ≤ d e) (t : Terms 1)
    (lim : ∀ s, (O.orders s).Limits x d t 0) {b : ℝ}
    (hb : ∀ s, (O.orders s).benchmark x d t ≤ b) :
    TourAt c (b + 1/2 - t.gain 0) := by
  have h := (O.connectorPlan t lim).tour hn hc hx unit hd (b := b) (fun a => hb (a 0))
  have g : (O.connectorPlan t lim).gain = t.gain 0 := by
    simp [Grid.ConnectorPlanAt.gain,connectorPlan]
  rw [g] at h
  exact h

end OneConnector
end Reservations.Incidence.Plan

namespace Reservations.Directed
open Funded Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules
open Incidence Incidence.Plan Incidence.Plan.Attachments Attachments.Connectors
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x d' : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
variable {L : D.Schedules hx} {T K₀ : Finset (Label (n+1))}

/-- One connector of Draft §12.5, given its local facts, adds
`17.25·max 0 (1 + D₀ - b + u(w - loss) - totalScore)` to the guaranteed allowance. -/
theorem oneConnector_credit (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (W : Realized L T) (hd : ∀ e, c e ≤ d' e) {m' : ℕ}
    {P : Plan (n+1) m'} (O : P.OneConnector) (t : Terms 1)
    (lim : ∀ s, (O.orders s).Limits x d' t 0) {b : ℝ}
    (hb : ∀ s, (O.orders s).benchmark x d' t ≤ b) :
    let g := metricData hn hc hx unit ht
    allowanceTotal W (guaranteed W hc) +
        17.25*max 0 (1 + g.D D.u - b + t.gain 0 - totalScore W hc (g.H D.u)) ≤
      allowanceTotal W (optimalOffers W hc (g.H D.u) (g.D D.u)) := by
  intro g
  have h := connectorAt_credit hn hc unit ht W hd (O.connectorPlan t lim) (b := b)
    (fun a => hb (a 0))
  have e : (O.connectorPlan t lim).gain = t.gain 0 := by
    simp [Grid.ConnectorPlanAt.gain,OneConnector.connectorPlan]
  rw [e] at h
  exact h

end Reservations.Directed
