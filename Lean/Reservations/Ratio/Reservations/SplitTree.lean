import Reservations.OptimalOffers

/-!
# The three additional pair trees in the payment inequality

`Directed.optimal_ge_tour` turns any tour bound into allowance. This file plugs in the three
tree families of `TreeOffers`:

* a connector plan (the split tree of Draft §12.5, multiplier 13.51, or the later-contact
  tree, multiplier 1.04) through its actual price `ConnectorPlan.price`, or through any
  bound `b` on the benchmarks of all its completions;
* a spoke plan (Draft §11, multiplier 2.70) through `SpokePlan.net`.

It also isolates, as a precisely stated sufficient condition, the deletion-stability fact
that the paper's class argument supplies for a connector family (Draft lines 5348–5363):
the parities visible at step `i` must not depend on the choices at steps `≥ i`.
Finally it checks the numerical premises of the anchor and assignment uniqueness claims
(Draft lines 5144, 5232, 5234).
-/
noncomputable section

namespace Reservations.Incidence.Plan.Attachments.Connectors.Family
open Finset TSPGap RecursiveTSP.Pricing

variable {n m k : ℕ} (F : Family n m k)

/-- **Deletion stability, isolated.** A connector family is causal as soon as the crossings
of the two tested sides of every step `i` with the exterior graph depend only on the choices
before `i`. In the paper this is the statement that deactivating a connector changes no
classes at earlier steps (Draft lines 5348–5363). -/
theorem causal_of_local
    (h : ∀ (a b : Fin k → Action) (i : Fin k), (∀ j, j < i → a j = b j) →
      crossings (F.U i) (F.outside a) = crossings (F.U i) (F.outside b) ∧
      crossings (F.V i) (F.outside a) = crossings (F.V i) (F.outside b)) :
    F.Causal := by
  intro a b i hab
  obtain ⟨h₁,h₂⟩ := h a b i hab
  unfold visible
  rw [h₁,h₂]

/-- The exterior graph of a choice never contains the pair edges of the active connectors:
it is the core with those pairs removed. So a family whose core does not depend on the
choices cannot be causal unless no active pair crosses its own tested side, which
`Connectors.unique` forbids; the plans must change with the choices, as in the paper. -/
theorem outside_add (a : Fin k → Action) :
    F.outside a + copies (F.orders a).active (F.orders a).pair =
      (F.tests a).core + copies univ (F.K a) := by
  unfold outside exterior
  rw [(F.orders a).base]
  abel

end Reservations.Incidence.Plan.Attachments.Connectors.Family

namespace Reservations.Directed
open Funded Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules
open Incidence Incidence.Plan Incidence.Plan.Attachments Attachments.Connectors
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x d' : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
variable {L : D.Schedules hx} {T K₀ : Finset (Label (n+1))}

/-- A connector plan (the split tree or the later-contact tree) adds
`17.25·max 0 (1 + D₀ - price - totalScore)` to the guaranteed allowance. -/
theorem connector_credit (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (W : Realized L T) (hd : ∀ e, c e ≤ d' e) {m k : ℕ}
    (B : ConnectorPlan x d' m k) :
    let g := metricData hn hc hx unit ht
    allowanceTotal W (guaranteed W hc) +
        17.25*max 0 (1 + g.D D.u - B.price - totalScore W hc (g.H D.u)) ≤
      allowanceTotal W (optimalOffers W hc (g.H D.u) (g.D D.u)) := by
  intro g
  have h := optimal_ge_tour hc W (g.H D.u) (g.D D.u) (B.actual hn hc hx unit hd)
    (by_score W hn hc unit ht)
  have e : 3/2 + g.D D.u - (B.price + 1/2) - totalScore W hc (g.H D.u) =
      1 + g.D D.u - B.price - totalScore W hc (g.H D.u) := by ring
  rw [e] at h
  exact h

/-- The same through a bound `b` on the benchmarks of all completions, with the guaranteed
connector gains: the price of the committed completion is at most `b - gain`. -/
theorem connector_credit_bounded (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (W : Realized L T) (hd : ∀ e, c e ≤ d' e) {m k : ℕ}
    (B : ConnectorPlan x d' m k) {b : ℝ} (hb : B.bounded b) :
    let g := metricData hn hc hx unit ht
    allowanceTotal W (guaranteed W hc) +
        17.25*max 0 (1 + g.D D.u - b + B.gain - totalScore W hc (g.H D.u)) ≤
      allowanceTotal W (optimalOffers W hc (g.H D.u) (g.D D.u)) := by
  intro g
  have h := connector_credit hn hc unit ht W hd B
  have p : B.price ≤ b - B.gain := by
    have := B.bound hx
    have := hb B.commit
    linarith
  have mono : max 0 (1 + g.D D.u - b + B.gain - totalScore W hc (g.H D.u)) ≤
      max 0 (1 + g.D D.u - B.price - totalScore W hc (g.H D.u)) :=
    max_le_max le_rfl (by linarith only [p])
  linarith only [h,mono]

/-- A spoke plan adds `17.25·max 0 (1 + D₀ - net - totalScore)` to the guaranteed allowance. -/
theorem spoke_credit (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (W : Realized L T) (hd : ∀ e, c e ≤ d' e) {m k : ℕ}
    (S : SpokePlan x d' m k) :
    let g := metricData hn hc hx unit ht
    allowanceTotal W (guaranteed W hc) +
        17.25*max 0 (1 + g.D D.u - S.net - totalScore W hc (g.H D.u)) ≤
      allowanceTotal W (optimalOffers W hc (g.H D.u) (g.D D.u)) := by
  intro g
  have h := optimal_ge_tour hc W (g.H D.u) (g.D D.u) (S.tour hn hc hx unit hd)
    (by_score W hn hc unit ht)
  have e : 3/2 + g.D D.u - (S.net + 1/2) - totalScore W hc (g.H D.u) =
      1 + g.D D.u - S.net - totalScore W hc (g.H D.u) := by ring
  rw [e] at h
  exact h

end Reservations.Directed

namespace Reservations.Column

/-- Draft line 5232: with `x_W ≤ 0.05`, twice `1 - f_H - 0.05` exceeds `1 + z₁ + 0.23`,
where `z₁ = f + 0.0044`. -/
theorem anchor_small_mass : 1 + (f + 0.0044) + 0.23 < 2*(1 - fH - 0.05) := by
  norm_num [f,fH]

/-- Draft line 5234: `1 - f_H - 0.063 ≥ 0.68` and twice `0.68` exceeds `1 + z₁ + 0.10`. -/
theorem anchor_small_excess : (0.68:ℚ) ≤ 1 - fH - 0.063 ∧ 1 + (f + 0.0044) + 0.10 < 2*0.68 := by
  norm_num [f,fH]

/-- Draft line 5144: each selected assignment is unique since
`2(1 - z₁ - q z₁) > 1 + z₁ + y`, with `q = q_* = θ/(1-θ)` (Draft line 3913). -/
theorem assignment_unique :
    1 + (f + 0.0044) + y < 2*(1 - (f + 0.0044) - theta/(1-theta)*(f + 0.0044)) := by
  norm_num [f,y,theta]

end Reservations.Column

namespace Reservations.Incidence.Plan.Preserves
open Finset TSPGap RecursiveTSP.Pricing

variable {n : ℕ}

/-- **Displacing an edge by a connector.** Removing one copy of an edge `e` of `G` and
adding new labels `N` preserves every cut test of `G` as soon as the two ends of `e` are
connected by the new graph. This is the graph step of a connector that joins two pieces
along a path through a pair and displaces an edge elsewhere (Draft §12.5). -/
theorem displace {G N : Edges n} {e : Label n} (he : e ∈ G)
    (hj : ∀ u ∈ e, ∀ v ∈ e, (support (G.erase e + N)).Reachable u v) :
    Preserves G (G.erase e + N) := by
  classical
  intro A hn f hf
  by_cases hfe : f = e
  · subst hfe
    intro cross
    obtain ⟨u,hu,v,hv,huv⟩ := mem_cutEdges_iff''.mp cross
    have hu' : u ∈ f := huv ▸ Sym2.mem_mk_left u v
    have hv' : v ∈ f := huv ▸ Sym2.mem_mk_right u v
    obtain ⟨walk⟩ := hj u hu' v hv'
    obtain ⟨dart, -, h₁, h₂⟩ := walk.exists_boundary_dart {w | w ∈ A} hu (mem_compl.mp hv)
    exact hn _ dart.adj.1 (mem_cutEdges_iff''.mpr ⟨_,h₁,_,mem_compl.mpr h₂,rfl⟩)
  · exact hn f (Multiset.mem_add.mpr (.inl ((Multiset.mem_erase_of_ne hfe).mpr hf)))

end Reservations.Incidence.Plan.Preserves

namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing Column Bands Bands.Schedules
open Incidence Incidence.Plan Incidence.Plan.Attachments Attachments.Connectors

variable {n m : ℕ} {x d' : Vec n}

/-- The attachments with no extra edge. -/
def noAttachments (P : Plan n m) : Attachments P 0 where
  core := P.G
  edge := Fin.elim0
  U := Fin.elim0
  A := Fin.elim0
  B := Fin.elim0
  S := Fin.elim0
  base := by simp [copies]
  joined := fun i => i.elim0
  link := fun i => i.elim0
  allow := fun i => i.elim0

/-- No connectors. -/
def noConnectors (P : Plan n m) : Connectors (noAttachments P) where
  active := ∅
  start := P.G
  pair := Fin.elim0
  fixed := Fin.elim0
  base := by simp [noAttachments,copies]
  unique := fun i => i.elim0
  off := fun i => i.elim0

/-- The connector family with no connector: every completion is the plan itself. -/
def noFamily (P : Plan n m) : Family n m 0 where
  plan := fun _ => P
  tests := fun _ => noAttachments P
  orders := fun _ => noConnectors P
  U := Fin.elim0
  V := Fin.elim0
  active := fun _ i => i.elim0
  sides := fun _ i => i.elim0

/-- The connector plan with no connector on a plan, for instance the realized full list
`W.plan`. It is the scaffold that a §12.5 construction extends; its price is the price of
the plan's own reservation tour, so on its own it adds nothing to the existing tours. -/
def baseConnectorPlan (P : Plan n m) : ConnectorPlan x d' m 0 where
  orders := noFamily P
  past := fun _ _ i => i.elim0
  t := ⟨Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0⟩
  valid := fun _ i => i.elim0

theorem baseConnectorPlan_price (P : Plan n m) :
    (baseConnectorPlan (x := x) (d' := d') P).price =
      cost d' P.full - ∑ i, both (P.rate x i) (d' (P.alt i)) (d' (P.a i)) (d' (P.b i)) := by
  simp [ConnectorPlan.price,baseConnectorPlan,noFamily,noConnectors,remainder,Plan.full]

theorem baseConnectorPlan_gain (P : Plan n m) :
    (baseConnectorPlan (x := x) (d' := d') P).gain = 0 := by
  simp [ConnectorPlan.gain,baseConnectorPlan]

end Reservations.Grid

namespace Reservations.Incidence.Plan.Attachments.Connectors
open Finset TSPGap RecursiveTSP.Pricing

/-- The forward decision rule distinguishes the two deactivations of a connector whenever
the visible counts move by one kept link from one side to the other. -/
theorem choice_shift_ne (L R : ℕ) : choice L (R+1) ≠ choice (L+1) R := by
  unfold choice
  rcases Nat.even_or_odd L with hL|hL <;> rcases Nat.even_or_odd R with hR|hR
  · have h₁ : ¬Even (R+1) := Nat.even_add_one.not.mpr (not_not.mpr hR)
    have h₂ : ¬Even (L+1) := Nat.even_add_one.not.mpr (not_not.mpr hL)
    simp [hL,h₁,h₂]
  · have h₁ : Even (R+1) := Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hR)
    have h₂ : ¬Even (L+1) := Nat.even_add_one.not.mpr (not_not.mpr hL)
    simp [hL,h₁,h₂]
  · have h₁ : ¬Even L := Nat.not_even_iff_odd.mpr hL
    have h₂ : Even (L+1) := Nat.even_add_one.mpr h₁
    simp [h₁,h₂,hR]
  · have h₁ : ¬Even L := Nat.not_even_iff_odd.mpr hL
    have h₂ : Even (L+1) := Nat.even_add_one.mpr h₁
    have h₃ : ¬Even R := Nat.not_even_iff_odd.mpr hR
    simp [h₁,h₂,h₃]

/-- With both counts even before the kept link, the rule has no self-consistent choice
when the kept link crosses the second side in the plans for `on` and `offLeft` and the first
side in the plan for `offRight`. -/
theorem choice_no_fixed_point (L R : ℕ) (hL : Even L) (hR : Even R) :
    choice L (R+1) ≠ .on ∧ choice L (R+1) ≠ .offLeft ∧ choice (L+1) R ≠ .offRight := by
  have h₁ : ¬Even (R+1) := Nat.even_add_one.not.mpr (not_not.mpr hR)
  have h₂ : ¬Even (L+1) := Nat.even_add_one.not.mpr (not_not.mpr hL)
  unfold choice
  simp [hL,h₁,h₂]

namespace Family
variable {n m : ℕ}

/-- **A design constraint for the §12.5 family.** Suppose that, in a family with one
connector, the plans for the two deactivations keep a link that crosses the second side
(`offLeft`) respectively the first side (`offRight`), so the visible counts are `(L, R+1)`
and `(L+1, R)`. Then the family is not causal. Taking the deactivation fallback of Draft
lines 5325–5329 literally (keep the partner's cheapest link to `C₀` as the connector's
`fixed` edge) has this shape, so a Lean construction must keep each connector's own kept
links out of the visible counts, or change which edges the rule reads. -/
theorem not_causal_of_shift (F : Family n m 1) (L R : ℕ)
    (h₁ : crossings (F.U 0) (F.outside fun _ => .offLeft) = L ∧
      crossings (F.V 0) (F.outside fun _ => .offLeft) = R+1)
    (h₂ : crossings (F.U 0) (F.outside fun _ => .offRight) = L+1 ∧
      crossings (F.V 0) (F.outside fun _ => .offRight) = R) :
    ¬F.Causal := by
  intro hc
  have e := hc (fun _ => .offLeft) (fun _ => .offRight) 0 (fun j hj => absurd hj (Fin.not_lt_zero j))
  unfold visible at e
  rw [h₁.1,h₁.2,h₂.1,h₂.2] at e
  exact choice_shift_ne L R e

end Family
end Reservations.Incidence.Plan.Attachments.Connectors
