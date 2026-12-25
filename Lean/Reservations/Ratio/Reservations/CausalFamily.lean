import Reservations.CausalPairs

/-!
# Connector families with causally kept pair links

`Family.K` keeps the ordinary pair links chosen by `Classical.choose`, with no relation
between two choice vectors. Here the kept links are `causalPairs` of the core of each plan
(`Family.KC`): every ordinary test is odd (`KC_swapped`, `KC_odd`), and the kept links follow
the paper's fixed ties. Decisions read the earlier edges as in `ConnectorVisible`, with `KC`
in place of `K`:

* `CausalC`, `commitC`, `tourC`, `gain_tourC` are the analogues of `CausalAt`, `commitAt`,
  `tourAt`, `gain_tourAt`;
* `Grid.ConnectorPlanC` and `Directed.connectorC_credit` feed a tour into the payment
  inequality;
* `stableC`: when the plans share their ordinary list, the ordinary links below a threshold
  miss a member, and the cores agree in parity at the tests from the threshold on, the
  kept links have the same counts at that member. This is the `stable` condition, proved
  from fixed ties;
* `causalC_of_product` is the class argument (`causalAt_of_product`) for `KC`.
-/
noncomputable section
namespace Reservations.Incidence.Plan.Attachments.Connectors.Family
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 2000000
variable {n m k : ℕ} {c x : Vec n} (F : Family n m k)

/-- The causally kept pair links of each plan. -/
def KC (a : Fin k → Action) : Fin m → Label n :=
  causalPairs (F.tests a).core (F.plan a).a (F.plan a).b (F.plan a).U

theorem KC_swapped (a : Fin k → Action) :
    (F.plan a).swapped (F.KC a) (causalReserved (F.tests a).core (F.plan a).a (F.plan a).b
      (F.plan a).U) :=
  causalPairs_swapped _ _ _ _ (fun i h => (F.plan a).away i (h ▸ (F.plan a).across i))

theorem KC_odd (a : Fin k → Action) (i : Fin m) :
    Odd (crossings ((F.plan a).U i) ((F.tests a).keep (F.KC a))) :=
  causalPairs_odd _ _ _ _ (F.plan a).across (F.plan a).away (F.plan a).earlier i

/-- The exterior seen at step `i`, without the connector's own kept link. -/
def outsideC (a : Fin k → Action) (i : Fin k) :=
  (F.orders a).start + copies (univ.erase i) (F.orders a).fixed + copies univ (F.KC a)

def visibleC (a : Fin k → Action) (i : Fin k) :=
  choice (crossings (F.U i) (F.outsideC a i)) (crossings (F.V i) (F.outsideC a i))

def CausalC : Prop :=
  ∀ a b i, (∀ j, j < i → a j = b j) → F.visibleC a i = F.visibleC b i

theorem outsideC_split (a : Fin k → Action) (i : Fin k) :
    (F.orders a).exterior (F.KC a) = F.outsideC a i + {(F.orders a).fixed i} := by
  unfold outsideC exterior
  have hc : copies (univ : Finset (Fin k)) (F.orders a).fixed =
      (F.orders a).fixed i ::ₘ copies (univ.erase i) (F.orders a).fixed := by
    unfold copies
    conv_lhs => rw [← insert_erase (mem_univ i)]
    rw [insert_val_of_notMem (notMem_erase i univ),Multiset.map_cons]
  rw [hc,← Multiset.singleton_add]
  abel

theorem commitC (h : F.CausalC) (own : F.OwnFixed) :
    ∃ a, (F.orders a).decisions (F.KC a) := by
  obtain ⟨a,ha⟩ := forward F.visibleC h
  refine ⟨a,?_⟩
  intro i
  have hh := ha i
  have cnt : crossings ((F.tests a).U i) ((F.orders a).exterior (F.KC a)) =
      crossings ((F.tests a).U i) (F.outsideC a i) := by
    rw [F.outsideC_split a i,crossings_add,crossings_single (own a i),add_zero]
  simp only [cnt]
  rw [F.sides a i]
  simp only [F.active]
  unfold visibleC choice at hh
  by_cases l : Even (crossings (F.U i) (F.outsideC a i))
  · by_cases r : Even (crossings (F.V i) (F.outsideC a i))
    · simp [l,r] at hh
      simp [hh,l]
    simp [l,r] at hh
    simpa [hh] using Nat.not_even_iff_odd.mp r
  simp [l] at hh
  simpa [hh] using Nat.not_even_iff_odd.mp l

theorem tourC (h : F.CausalC) (own : F.OwnFixed) (hn : 3 ≤ n) (hc : IsMetric c)
    (hx : x ∈ subtourLP n) (d : Vec n) (hd : ∀ e, c e ≤ d e) :
    ∃ a, let P := F.plan a
      let C := F.orders a
      TourAt c (cost d C.remainder + lpCost c x / 2 -
        (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) +
        ∑ i, C.expense x d i) := by
  obtain ⟨a,ha⟩ := F.commitC h own
  exact ⟨a,(F.orders a).tour hn hc hx d hd (F.KC_swapped a) (F.KC_odd a) ha⟩

theorem gain_tourC (h : F.CausalC) (own : F.OwnFixed)
    (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, c e ≤ d e) (t : Terms k)
    (g : ∀ a i, (F.orders a).Limits x d t i) :
    ∃ a, TourAt c ((F.orders a).benchmark x d t + lpCost c x / 2 - ∑ i, t.gain i) := by
  obtain ⟨a,v,w,hw,ht⟩ := F.tourC h own hn hc hx d hd
  refine ⟨a,v,w,hw,ht.trans ?_⟩
  have hh := sum_le_sum (s:=univ) fun i _ => (F.orders a).save hx (g a i)
  rw [sum_add_distrib] at hh
  unfold benchmark
  linarith only [hh]

/-- **`stable` from fixed ties.** If all plans share their ordinary list, the ordinary links
of removals below `t` miss `X`, and two choice vectors give cores with the same parities at
the tests from `t` on, then the kept links cross `X` equally often. -/
theorem stableC (a b : Fin k → Action) (X : Finset (Fin n)) (t : Fin m)
    (sa : (F.plan a).a = (F.plan b).a) (sb : (F.plan a).b = (F.plan b).b)
    (sU : (F.plan a).U = (F.plan b).U)
    (low : ∀ j : Fin m, j < t → (F.plan a).a j ∉ cutEdges X ∧ (F.plan a).b j ∉ cutEdges X)
    (par : ∀ j : Fin m, t ≤ j → crossings ((F.plan a).U j) (F.tests a).core % 2 =
      crossings ((F.plan a).U j) (F.tests b).core % 2) :
    crossings X (copies univ (F.KC a)) = crossings X (copies univ (F.KC b)) := by
  have eq : ∀ j : Fin m, t ≤ j → F.KC a j = F.KC b j := by
    intro j hj
    unfold KC
    rw [← sa,← sb,← sU]
    exact causalPairs_congr _ _ _ _ _ t par j hj
  rw [crossings_copies,crossings_copies]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : t ≤ j
  · rw [eq j hj]
  · have hlt : j < t := lt_of_not_ge hj
    have za : F.KC a j ∉ cutEdges X := by
      rcases causalPairs_mem (F.tests a).core (F.plan a).a (F.plan a).b (F.plan a).U j with h|h
      · change _ = _ at h
        unfold KC
        rw [h]
        exact (low j hlt).1
      · unfold KC
        rw [h]
        exact (low j hlt).2
    have zb : F.KC b j ∉ cutEdges X := by
      rcases causalPairs_mem (F.tests b).core (F.plan b).a (F.plan b).b (F.plan b).U j with h|h
      · unfold KC
        rw [h,← sa]
        exact (low j hlt).1
      · unfold KC
        rw [h,← sb]
        exact (low j hlt).2
    rw [if_neg za,if_neg zb]


/-- **The class argument for causally kept links.** As `causalAt_of_product`, with `KC`. -/
theorem causalC_of_product (B : Edges n) (Δ : Fin k → Action → Edges n)
    (fixedOf : Fin k → Action → Label n)
    (hform : ∀ a, (F.orders a).start + copies univ (F.orders a).fixed = B + ∑ l, Δ l (a l))
    (hfix : ∀ a i, (F.orders a).fixed i = fixedOf i (a i))
    (later : ∀ i l, i < l → ∀ s s', ∀ X, (X = F.U i ∨ X = F.V i) →
      crossings X (Δ l s) = crossings X (Δ l s'))
    (own : ∀ i s s', ∀ X, (X = F.U i ∨ X = F.V i) →
      (crossings X (Δ i s) : ℤ) - (if fixedOf i s ∈ cutEdges X then 1 else 0) =
        (crossings X (Δ i s') : ℤ) - (if fixedOf i s' ∈ cutEdges X then 1 else 0))
    (stable : ∀ (a b : Fin k → Action) i, (∀ j, j < i → a j = b j) → ∀ X,
      (X = F.U i ∨ X = F.V i) →
        crossings X (copies univ (F.KC a)) = crossings X (copies univ (F.KC b))) :
    F.CausalC := by
  intro a b i hab
  have key : ∀ (a : Fin k → Action) X, (crossings X (F.outsideC a i) : ℤ) =
      crossings X B + (∑ l, (crossings X (Δ l (a l)) : ℤ)) + crossings X (copies univ (F.KC a)) -
        (if fixedOf i (a i) ∈ cutEdges X then 1 else 0) := by
    intro a X
    have h1 := F.outsideC_split a i
    have h2 : (F.orders a).exterior (F.KC a) = B + (∑ l, Δ l (a l)) + copies univ (F.KC a) := by
      unfold exterior
      rw [hform a]
    rw [h2] at h1
    have h3 := congrArg (crossings X) h1
    simp only [crossings_add,crossings_single_ite,crossings_sum] at h3
    rw [hfix a i] at h3
    split_ifs at h3 ⊢ <;> linarith
  have comp : ∀ X, (X = F.U i ∨ X = F.V i) →
      crossings X (F.outsideC a i) = crossings X (F.outsideC b i) := by
    intro X hX
    have ka := key a X
    have kb := key b X
    have hK := stable a b i hab X hX
    have hsplit : ∀ (c : Fin k → Action), (∑ l, (crossings X (Δ l (c l)) : ℤ)) =
        (∑ l ∈ univ.filter (fun l => l < i), (crossings X (Δ l (c l)) : ℤ)) +
          ((crossings X (Δ i (c i)) : ℤ) +
            ∑ l ∈ univ.filter (fun l => i < l), (crossings X (Δ l (c l)) : ℤ)) :=
      fun c => sum_split_at i _
    have before : (∑ l ∈ univ.filter (fun l => l < i), (crossings X (Δ l (a l)) : ℤ)) =
        ∑ l ∈ univ.filter (fun l => l < i), (crossings X (Δ l (b l)) : ℤ) := by
      refine sum_congr rfl fun l hl => ?_
      rw [hab l (mem_filter.mp hl).2]
    have after : (∑ l ∈ univ.filter (fun l => i < l), (crossings X (Δ l (a l)) : ℤ)) =
        ∑ l ∈ univ.filter (fun l => i < l), (crossings X (Δ l (b l)) : ℤ) := by
      refine sum_congr rfl fun l hl => ?_
      rw [later i l (mem_filter.mp hl).2 (a l) (b l) X hX]
    have hown := own i (a i) (b i) X hX
    rw [hsplit a] at ka
    rw [hsplit b] at kb
    have : (crossings X (F.outsideC a i) : ℤ) = crossings X (F.outsideC b i) := by
      rw [ka,kb,before,after,hK]
      linarith
    exact_mod_cast this
  unfold visibleC
  rw [comp _ (.inl rfl),comp _ (.inr rfl)]

end Reservations.Incidence.Plan.Attachments.Connectors.Family

namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing Column Bands Bands.Schedules
open Incidence Incidence.Plan Incidence.Plan.Attachments Attachments.Connectors
set_option maxHeartbeats 2000000
variable {n m k : ℕ} {c x d' : Vec n}

/-- A connector plan with causally kept pair links and earlier-edge decisions. -/
structure ConnectorPlanC (x d' : Vec n) (m k : ℕ) where
  orders : Family n m k
  past : orders.CausalC
  own : orders.OwnFixed
  t : Terms k
  valid : ∀ a i, (orders.orders a).Limits x d' t i

namespace ConnectorPlanC
variable (B : ConnectorPlanC x d' m k)

def gain := ∑ i, B.t.gain i

def bounded (b : ℝ) := ∀ a, (B.orders.orders a).benchmark x d' B.t ≤ b

theorem tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) (unit : lpCost c x = 1)
    (hd : ∀ e, c e ≤ d' e) {b : ℝ} (h : B.bounded b) :
    TourAt c (b + 1/2 - B.gain) := by
  obtain ⟨a,ha⟩ := B.orders.gain_tourC B.past B.own hn hc hx d' hd B.t B.valid
  rw [unit] at ha
  exact ha.mono (sub_le_sub (add_le_add (h a) le_rfl) le_rfl)

end ConnectorPlanC
end Reservations.Grid

namespace Reservations.Directed
open Funded Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x d' : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
variable {L : D.Schedules hx} {T K₀ : Finset (Label (n+1))}

theorem connectorC_credit (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (W : Realized L T) (hd : ∀ e, c e ≤ d' e) {m k : ℕ}
    (B : ConnectorPlanC x d' m k) {b : ℝ} (hb : B.bounded b) :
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
