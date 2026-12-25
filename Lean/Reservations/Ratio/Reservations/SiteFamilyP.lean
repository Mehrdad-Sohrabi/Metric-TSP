import Reservations.RealizedSites

/-!
# Product plans from the parts of each removal

`SiteValidE` builds each product plan with `restrictTo`, which asks that every before-graph
of the realized plan be preserved (`pres`, `full`). For an active connector this is too
strong: the displaced edge is a bridge of the realized spanning tree, and at an early
removal, before the internal links of the final children exist, its two ends are not joined
in the product graph, although the paper never needs them to be. A `Plan` only needs the
three parts of each ordinary removal to be joined at its time and the full graph to be
connected.

`restrictParts` builds the plan from exactly these facts, and `SiteValidP` is `SiteValidE`
with `pres`, `full` replaced by `parts`, `conn`. Every `SiteValidE` gives one
(`SiteValidE.toP`). The family, `OwnFixed`, causality (`family_causal`), the connector plan
and its tour carry over. `Realized.ofFinalP` derives `LiveLabel`, `farU`, `farW` and `loop`
for displaced edges between final children, as in `ofFinal`.
-/
noncomputable section
namespace Reservations.Incidence.Plan
open Finset TSPGap RecursiveTSP.Pricing Attachments Attachments.Connectors
set_option maxHeartbeats 4000000
variable {n M m k : ℕ}

/-- The plan with base `N`, the ordinary removals `ord` of `P`, and the parts of each
removal joined at its time. -/
def restrictParts (P : Plan n M) (ord : Fin m → Fin M) (mono : StrictMono ord) (N : Edges n)
    (parts : ∀ i : Fin m,
      Joined (before N (fun i => P.a (ord i)) (fun i => P.b (ord i)) i) (P.U (ord i)) ∧
      Joined (before N (fun i => P.a (ord i)) (fun i => P.b (ord i)) i) (P.W (ord i)) ∧
      Joined (before N (fun i => P.a (ord i)) (fun i => P.b (ord i)) i) (P.C (ord i)))
    (conn : (support (N + copies univ (fun i => P.a (ord i)) +
      copies univ (fun i => P.b (ord i)))).Connected)
    (hl : ∀ e ∈ N, ¬e.IsDiag) : Plan n m where
  G := N
  a := fun i => P.a (ord i)
  b := fun i => P.b (ord i)
  alt := fun i => P.alt (ord i)
  U := fun i => P.U (ord i)
  W := fun i => P.W (ord i)
  C := fun i => P.C (ord i)
  S := fun i => P.S (ord i)
  uv := fun i => P.uv _
  uc := fun i => P.uc _
  wc := fun i => P.wc _
  pair := fun i => P.pair _
  second := fun i => P.second _
  allowed := fun i e he => P.allowed _ e he
  cheap := fun i => P.cheap _
  earlier := fun i i' h => P.earlier _ _ (mono h)
  parts := parts
  loopless := hl
  connected := conn

/-- `SiteValidE` with the parts of each removal in place of the preserved before-graphs. -/
structure SiteValidP {P : Plan n M} (D : SiteData P m k) : Prop where
  parts : ∀ a (i : Fin m),
    Joined (before (D.graph a) (fun i => P.a (D.ord i)) (fun i => P.b (D.ord i)) i)
      (P.U (D.ord i)) ∧
    Joined (before (D.graph a) (fun i => P.a (D.ord i)) (fun i => P.b (D.ord i)) i)
      (P.W (D.ord i)) ∧
    Joined (before (D.graph a) (fun i => P.a (D.ord i)) (fun i => P.b (D.ord i)) i)
      (P.C (D.ord i))
  conn : ∀ a, (support (D.graph a + copies univ (fun i => P.a (D.ord i)) +
    copies univ (fun i => P.b (D.ord i)))).Connected
  loop : ∀ a, ∀ f ∈ D.graph a, ¬f.IsDiag
  joined : ∀ a l, Joined (D.core a + copies (Iio l) (fun l => D.reserved l (a l))) (D.A l (a l)) ∧
    Joined (D.core a + copies (Iio l) (fun l => D.reserved l (a l))) (D.B l (a l))
  farU : ∀ l, D.e l ∉ cutEdges (P.U (D.site l))
  farW : ∀ l, D.e l ∉ cutEdges (P.W (D.site l))
  later : ∀ i l, i < l → ∀ X, (X = P.U (D.site i) ∨ X = P.W (D.site i)) →
    D.e l ∉ cutEdges X ∧ D.keepOn l ∉ cutEdges X ∧ P.b (D.site l) ∉ cutEdges X ∧
      P.alt (D.site l) ∉ cutEdges X ∧ P.a (D.site l) ∉ cutEdges X
  below : ∀ o i, o < D.site i → ∀ X, (X = P.U (D.site i) ∨ X = P.W (D.site i)) →
    P.a o ∉ cutEdges X ∧ P.b o ∉ cutEdges X
  locality : ∀ l o, ∀ f, (f = D.e l ∨ f = D.keepOn l ∨ f = P.b (D.site l) ∨
    f = P.alt (D.site l) ∨ f = P.a (D.site l)) → f ∈ cutEdges (P.U o) → o ≤ D.site l

/-- Preserved before-graphs give the parts of each removal. -/
theorem SiteValidE.toP {P : Plan n M} {D : SiteData P m k} (V : SiteValidE D) : SiteValidP D :=
  ⟨fun a i => ⟨(V.pres a i).joined (P.parts _).1,(V.pres a i).joined (P.parts _).2.1,
    (V.pres a i).joined (P.parts _).2.2⟩,fun a => (V.full a).connected P.connected,
    V.loop,V.joined,V.farU,V.farW,V.later,V.below,V.locality⟩

namespace SiteValidP
variable {P : Plan n M} {D : SiteData P m k} (V : SiteValidP D)

def plan (a : Fin k → Action) : Plan n m :=
  P.restrictParts D.ord D.mono (D.graph a) (V.parts a) (V.conn a) (V.loop a)

def tests (a : Fin k → Action) : Attachments (V.plan a) k where
  core := D.core a
  edge := fun l => D.reserved l (a l)
  U := fun l => D.tested l (a l)
  A := fun l => D.A l (a l)
  B := fun l => D.B l (a l)
  S := fun l => D.S l (a l)
  base := rfl
  joined := V.joined a
  link := fun l => by
    cases h : a l
    · simpa [h,SiteData.reserved] using D.linkOn l
    · simpa [h,SiteData.reserved] using D.linkLeft l
    · simpa [h,SiteData.reserved] using D.linkRight l
  allow := fun l f hf => D.allow l (a l) f hf

/-- The earlier-aware connectors of each product plan. -/
def orders (a : Fin k → Action) : ConnectorsE (V.tests a) where
  active := activeOf a
  start := D.start a
  pair := D.pair
  fixed := fun l => D.fixedOf l (a l)
  base := rfl
  own := fun i hi => by
    have hon : a i = .on := (mem_filter.mp hi).2
    change P.a (D.site i) ∈ cutEdges (D.tested i (a i))
    rw [hon]
    exact P.across _
  earlierOnly := fun i j _ hne hc => by
    rcases lt_or_gt_of_ne hne with h|h
    · exact h
    · exfalso
      have hm := V.later i j h
      change P.a (D.site j) ∈ cutEdges (D.tested i (a i)) at hc
      cases hi : a i <;> simp [hi,SiteData.tested] at hc
      · exact (hm _ (.inl rfl)).2.2.2.2 hc
      · exact (hm _ (.inl rfl)).2.2.2.2 hc
      · exact (hm _ (.inr rfl)).2.2.2.2 hc
  off := fun i hi => by
    have hne : a i ≠ .on := fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    change D.reserved i (a i) = P.a (D.site i)
    cases h : a i
    · exact absurd h hne
    · rfl
    · rfl

/-- The family of product plans with earlier-aware decisions. -/
def family : FamilyE n m k where
  plan := V.plan
  tests := V.tests
  orders := V.orders
  U := fun l => P.U (D.site l)
  V := fun l => P.W (D.site l)
  pairOf := D.pair
  pair_eq := fun _ _ => rfl
  active := fun a i => by
    change i ∈ activeOf a ↔ _
    simp [activeOf]
  sides := fun a i => by
    change D.tested i (a i) = _
    cases a i <;> rfl

theorem family_own : V.family.OwnFixed := by
  intro a i
  change D.fixedOf i (a i) ∉ cutEdges (D.tested i (a i))
  cases a i
  · exact SiteValid.keepOn_misses i
  · exact P.away _
  · exact SiteValid.alt_misses _

include V in
theorem later_zero {i l : Fin k} (h : i < l) (s : Action) {X : Finset (Fin n)}
    (hX : X = P.U (D.site i) ∨ X = P.W (D.site i)) : crossings X (D.Δ l s) = 0 := by
  apply SiteValid.crossings_zero
  intro f hf
  obtain ⟨h1,h2,h3,h4,h5⟩ := V.later i l h X hX
  rcases SiteValid.mem_Δ hf with rfl|rfl|rfl|rfl|rfl <;> assumption

include V in
theorem own_zero (i : Fin k) (s : Action) {X : Finset (Fin n)}
    (hX : X = P.U (D.site i) ∨ X = P.W (D.site i)) :
    (crossings X (D.Δ i s) : ℤ) - (if D.fixedOf i s ∈ cutEdges X then 1 else 0) = 0 := by
  have he : D.e i ∉ cutEdges X := by
    rcases hX with rfl|rfl
    · exact V.farU i
    · exact V.farW i
  have h0 : crossings X (D.offE i s) = 0 := by
    apply SiteValid.crossings_zero
    intro f hf
    cases s <;> simp [SiteData.offE] at hf
    all_goals (rw [hf]; exact he)
  unfold SiteData.Δ
  rw [Connectors.Family.crossings_add,h0,Connectors.Family.crossings_single_ite]
  split_ifs <;> simp

include V in
theorem Γ_zero {i l : Fin k} (hil : i ≤ l) (s : Action) {j : Fin m}
    (hj : D.site i < D.ord j) :
    crossings (P.U (D.ord j)) (SiteValid.Γ (D := D) l s) = 0 := by
  apply SiteValid.crossings_zero
  intro f hf hc
  have hsl : D.site l ≤ D.site i := D.anti.antitone hil
  have key : f = D.e l ∨ f = D.keepOn l ∨ f = P.b (D.site l) ∨ f = P.alt (D.site l) ∨
      f = P.a (D.site l) := by
    unfold SiteValid.Γ at hf
    rcases Multiset.mem_add.mp hf with h|h
    · exact SiteValid.mem_Δ h
    · split_ifs at h
      · rw [Multiset.mem_singleton] at h
        exact .inr (.inr (.inr (.inr h)))
      · simp at h
  have := V.locality l (D.ord j) f key hc
  exact absurd (lt_of_le_of_lt (this.trans hsl) hj) (lt_irrefl _)

theorem stable (a b : Fin k → Action) (i : Fin k) (hab : ∀ j, j < i → a j = b j)
    (X : Finset (Fin n)) (hX : X = P.U (D.site i) ∨ X = P.W (D.site i)) :
    crossings X (copies univ (V.family.KC a)) = crossings X (copies univ (V.family.KC b)) := by
  have low : ∀ j : Fin m, j.val < D.threshold i →
      (V.family.plan a).a j ∉ cutEdges X ∧ (V.family.plan a).b j ∉ cutEdges X := by
    intro j hj
    exact V.below (D.ord j) i ((D.below_iff i j).mpr hj) X hX
  have par : ∀ j : Fin m, D.threshold i ≤ j.val →
      crossings ((V.family.plan a).U j) (V.family.tests a).core % 2 =
        crossings ((V.family.plan a).U j) (V.family.tests b).core % 2 := by
    intro j hj
    have hgt : D.site i < D.ord j := by
      rcases lt_or_gt_of_ne (D.apart j i) with h|h
      · exact absurd ((D.below_iff i j).mp h) (not_lt.mpr hj)
      · exact h
    change crossings (P.U (D.ord j)) (D.core a) % 2 = crossings (P.U (D.ord j)) (D.core b) % 2
    rw [SiteValid.core_eq a,SiteValid.core_eq b,Connectors.Family.crossings_add,
      Connectors.Family.crossings_add,Connectors.Family.crossings_sum,
      Connectors.Family.crossings_sum]
    congr 2
    refine sum_congr rfl fun l _ => ?_
    rcases lt_or_ge l i with h|h
    · rw [hab l h]
    · rw [V.Γ_zero h (a l) hgt,V.Γ_zero h (b l) hgt]
  by_cases hex : ∃ j : Fin m, D.threshold i ≤ j.val
  · obtain ⟨j0,hj0⟩ := hex
    let t : Fin m := ⟨D.threshold i,lt_of_le_of_lt hj0 j0.2⟩
    exact V.family.stable a b X t rfl rfl rfl
      (fun j hj => low j hj) (fun j hj => par j hj)
  · push Not at hex
    have za : ∀ j, V.family.KC a j ∉ cutEdges X := by
      intro j
      rcases causalPairs_mem (V.family.tests a).core (V.family.plan a).a (V.family.plan a).b
        (V.family.plan a).U j with h|h
      · unfold FamilyE.KC
        rw [h]
        exact (low j (hex j)).1
      · unfold FamilyE.KC
        rw [h]
        exact (low j (hex j)).2
    have zb : ∀ j, V.family.KC b j ∉ cutEdges X := by
      intro j
      rcases causalPairs_mem (V.family.tests b).core (V.family.plan b).a (V.family.plan b).b
        (V.family.plan b).U j with h|h
      · unfold FamilyE.KC
        rw [h]
        exact (low j (hex j)).1
      · unfold FamilyE.KC
        rw [h]
        exact (low j (hex j)).2
    rw [SiteValid.crossings_zero (fun f hf => by
        obtain ⟨j,_,rfl⟩ := mem_copies.mp hf
        exact za j),
      SiteValid.crossings_zero (fun f hf => by
        obtain ⟨j,_,rfl⟩ := mem_copies.mp hf
        exact zb j)]

/-- **Causality for `k` earlier-aware connectors**, by the class argument. -/
theorem family_causal : V.family.Causal := by
  apply V.family.causal_of_product D.base D.Δ D.fixedOf (fun a => D.form a) (fun a i => rfl)
  · intro i l h s s' X hX
    rw [V.later_zero h s hX,V.later_zero h s' hX]
  · intro i s s' X hX
    rw [V.own_zero i s hX,V.own_zero i s' hX]
  · intro a b i hab X hX
    exact V.stable a b i hab X hX

def connectorPlan {x d : Vec n} (t : Terms k) (lim : ∀ a i, (V.orders a).Limits x d t i) :
    Grid.ConnectorPlanE x d m k where
  orders := V.family
  past := V.family_causal
  own := V.family_own
  t := t
  valid := lim

/-- **Tour bound of `k` earlier-aware connectors.** -/
theorem tour {c x d : Vec n} (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) (hd : ∀ e, c e ≤ d e) (t : Terms k)
    (lim : ∀ a i, (V.orders a).Limits x d t i) {b : ℝ}
    (hb : ∀ a, (V.orders a).benchmark x d t ≤ b) :
    TourAt c (b + 1/2 - ∑ i, t.gain i) :=
  (V.connectorPlan t lim).tour hn hc hx unit hd hb

end SiteValidP
end Reservations.Incidence.Plan

namespace Reservations.Bands.Schedules.Realized
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing Incidence Incidence.Plan
open Attachments.Connectors
variable {n m k : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {Ps : Schedules d hx} {T : Labels n} (Q : Realized Ps T)

/-- **Realized sites with displaced edges between final children**, from the parts of each
removal: `LiveLabel`, `farU`, `farW`, `loop` and the separation facts are derived; the
parts, the connectivity and `joined` remain. -/
theorem ofFinalP (D : SiteData Q.plan m k) (hf : ∀ l, FinalLabel (D.site l) (D.e l))
    (hAB : ∀ l, Disjoint (D.A l .on) (D.B l .on))
    (parts : ∀ a (i : Fin m),
      Joined (before (D.graph a) (fun i => Q.plan.a (D.ord i)) (fun i => Q.plan.b (D.ord i)) i)
        (Q.plan.U (D.ord i)) ∧
      Joined (before (D.graph a) (fun i => Q.plan.a (D.ord i)) (fun i => Q.plan.b (D.ord i)) i)
        (Q.plan.W (D.ord i)) ∧
      Joined (before (D.graph a) (fun i => Q.plan.a (D.ord i)) (fun i => Q.plan.b (D.ord i)) i)
        (Q.plan.C (D.ord i)))
    (conn : ∀ a, (support (D.graph a + copies univ (fun i => Q.plan.a (D.ord i)) +
      copies univ (fun i => Q.plan.b (D.ord i)))).Connected)
    (joined : ∀ a l, Joined (D.core a + copies (Iio l) (fun l => D.reserved l (a l)))
      (D.A l (a l)) ∧ Joined (D.core a + copies (Iio l) (fun l => D.reserved l (a l)))
      (D.B l (a l))) : SiteValidP D :=
  have he : ∀ l, LiveLabel (D.site l) (D.e l) := fun l => liveLabel_of_final (hf l)
  { parts := parts
    conn := conn
    loop := D.graph_loopless hAB
    joined := joined
    farU := fun l => Q.final_missesU (hf l)
    farW := fun l => Q.final_missesW (hf l)
    later := by
      intro i l h X hX
      have dec : Ps.DecidedBefore (D.site i) (D.site l) := Ps.decided_of_lt (D.anti h)
      have hXe : X ∈ (Ps.step (D.site i)).ends := by
        rcases hX with rfl|rfl
        · exact Q.U_end _
        · exact Q.W_end _
      have nc : ∀ f, LiveLabel (D.site l) f → f ∉ cutEdges X := by
        rintro f ⟨A,B,hA,hB,u,hu,v,hv,rfl⟩
        exact Ps.not_cross dec hA hB hu hv hXe
      exact ⟨nc _ (Q.site_live D he l _ (.inl rfl)),nc _ (Q.site_live D he l _ (.inr (.inl rfl))),
        nc _ (Q.site_live D he l _ (.inr (.inr (.inl rfl)))),
        nc _ (Q.site_live D he l _ (.inr (.inr (.inr (.inl rfl))))),
        nc _ (Q.site_live D he l _ (.inr (.inr (.inr (.inr rfl)))))⟩
    below := by
      intro o i h X hX
      have hXe : X ∈ (Ps.step (D.site i)).ends := by
        rcases hX with rfl|rfl
        · exact Q.U_end _
        · exact Q.W_end _
      obtain ⟨ha,hb,_⟩ := Q.labels_below h hXe
      exact ⟨ha,hb⟩
    locality := by
      intro l o f hf' hc
      obtain ⟨A,B,hA,hB,u,hu,v,hv,rfl⟩ := Q.site_live D he l f hf'
      exact Ps.crossing_index hA hB hu hv (Q.U_end o) hc }

end Reservations.Bands.Schedules.Realized
