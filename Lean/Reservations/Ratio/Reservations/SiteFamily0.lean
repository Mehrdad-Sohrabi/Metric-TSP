import Reservations.SiteFirstParts

/-!
# Product plans with every connector restored first

Draft lines 5325–5327: "Restore the connectors in their insertion order with the required
contact connectivity, then reverse the ordinary steps." `SiteValid0` is `SiteValidR` with
the ranked tests at `pos = 0` and `rank = site`: every connector is restored before every
ordinary removal, in insertion order.

* `parts`, `conn` and `loop` are no longer assumed. They are derived from the realized plan
  (`SiteData.first_parts_ordinary`, `conn_of_first`, `graph_loopless`) given the fields
  `cover` (every removal is ordinary or a site; `cover_of_card` derives it from
  `m + k = M`), `disp` (the ends of an active displaced edge are joined by the core and the
  reserved links) and `sep` (the reserved anchor link joins disjoint endpoint sets).
* `joined` is the paper's "required contact connectivity" at `pos = 0`: the endpoint sets of
  connector `l` are joined by the core and the reserved links of the connectors inserted
  before it, without any ordinary link.
* Causality is the forward-order parity and deactivation argument (Draft lines 5331–5343):
  `FamilyR.visible` tests the parities in forward order and `choice` deactivates on an odd
  count. It does not depend on `pos`: `KC`, `outside` and `visible` use only the core and the
  realized plan. The proof of `stable` below is the one of `SiteValidR`; there `threshold`
  only counts the ordinary removals below a site in the realized plan (`below_iff`), which
  decides which kept ordinary links can cross the site's members, so it carries over.
-/
noncomputable section
namespace Reservations.Incidence.Plan
open Finset TSPGap RecursiveTSP.Pricing Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 4000000
variable {n M m k : ℕ}

/-- **Every removal is ordinary or a site** once there are `m + k = M` of them. -/
theorem SiteData.cover_of_card {P : Plan n M} (D : SiteData P m k) (h : m + k = M) :
    ∀ j : Fin M, (∃ i, D.ord i = j) ∨ (∃ l, D.site l = j) := by
  classical
  have hd : Disjoint (univ.image D.ord) (univ.image D.site) := by
    rw [disjoint_left]
    intro j hj hj'
    obtain ⟨i,-,rfl⟩ := mem_image.mp hj
    obtain ⟨l,-,hl⟩ := mem_image.mp hj'
    exact D.apart i l hl.symm
  have hc : (univ.image D.ord ∪ univ.image D.site).card = M := by
    rw [card_union_of_disjoint hd,card_image_of_injective _ D.mono.injective,
      card_image_of_injective _ D.anti.injective,card_univ,card_univ,Fintype.card_fin,
      Fintype.card_fin,h]
  have hu : univ.image D.ord ∪ univ.image D.site = univ :=
    eq_univ_of_card _ (by rw [hc,Fintype.card_fin])
  intro j
  have hj : j ∈ univ.image D.ord ∪ univ.image D.site := hu ▸ mem_univ j
  rcases mem_union.mp hj with hj|hj
  · obtain ⟨i,-,rfl⟩ := mem_image.mp hj
    exact .inl ⟨i,rfl⟩
  · obtain ⟨l,-,rfl⟩ := mem_image.mp hj
    exact .inr ⟨l,rfl⟩

/-- `SiteValidR` with every connector restored first, in insertion order. -/
structure SiteValid0 {P : Plan n M} (D : SiteData P m k) : Prop where
  /-- every removal of the realized plan is ordinary or a site -/
  cover : ∀ j : Fin M, (∃ i, D.ord i = j) ∨ (∃ l, D.site l = j)
  /-- the ends of an active displaced edge are joined by the core and the reserved links -/
  disp : ∀ a l, a l = .on → ∀ u v, D.e l = s(u,v) →
    (support (D.core a + copies univ (fun l => D.reserved l (a l)))).Reachable u v
  /-- the reserved anchor link of an active connector joins disjoint sets -/
  sep : ∀ l, Disjoint (D.A l .on) (D.B l .on)
  /-- the required contact connectivity: the endpoint sets are joined by the core and the
  reserved links of the connectors inserted before -/
  joined : ∀ a l,
    Joined (D.core a + copies (univ.filter fun l' : Fin k => (D.site l').val < (D.site l).val)
        (fun l => D.reserved l (a l))) (D.A l (a l)) ∧
    Joined (D.core a + copies (univ.filter fun l' : Fin k => (D.site l').val < (D.site l).val)
        (fun l => D.reserved l (a l))) (D.B l (a l))
  farU : ∀ l, D.e l ∉ cutEdges (P.U (D.site l))
  farW : ∀ l, D.e l ∉ cutEdges (P.W (D.site l))
  later : ∀ i l, i < l → ∀ X, (X = P.U (D.site i) ∨ X = P.W (D.site i)) →
    D.e l ∉ cutEdges X ∧ D.keepOn l ∉ cutEdges X ∧ P.b (D.site l) ∉ cutEdges X ∧
      P.alt (D.site l) ∉ cutEdges X ∧ P.a (D.site l) ∉ cutEdges X
  below : ∀ o i, o < D.site i → ∀ X, (X = P.U (D.site i) ∨ X = P.W (D.site i)) →
    P.a o ∉ cutEdges X ∧ P.b o ∉ cutEdges X
  locality : ∀ l o, ∀ f, (f = D.e l ∨ f = D.keepOn l ∨ f = P.b (D.site l) ∨
    f = P.alt (D.site l) ∨ f = P.a (D.site l)) → f ∈ cutEdges (P.U o) → o ≤ D.site l


namespace SiteValid0
variable {P : Plan n M} {D : SiteData P m k} (V : SiteValid0 D)

include V in
/-- The parts of the ordinary removals, with every connector restored first. -/
theorem parts (a : Fin k → Action) (j : Fin m) :
    Joined (D.core a + copies univ (fun l => D.reserved l (a l)) +
        copies (Iio j) (fun i => P.a (D.ord i)) + copies (Iio j) (fun i => P.b (D.ord i)))
      (P.U (D.ord j)) ∧
    Joined (D.core a + copies univ (fun l => D.reserved l (a l)) +
        copies (Iio j) (fun i => P.a (D.ord i)) + copies (Iio j) (fun i => P.b (D.ord i)))
      (P.W (D.ord j)) ∧
    Joined (D.core a + copies univ (fun l => D.reserved l (a l)) +
        copies (Iio j) (fun i => P.a (D.ord i)) + copies (Iio j) (fun i => P.b (D.ord i)))
      (P.C (D.ord j)) :=
  D.first_parts_ordinary a V.cover (V.disp a) j

include V in
theorem plan_parts (a : Fin k → Action) (j : Fin m) :
    Joined (before (D.graph a) (fun i => P.a (D.ord i)) (fun i => P.b (D.ord i)) j)
      (P.U (D.ord j)) ∧
    Joined (before (D.graph a) (fun i => P.a (D.ord i)) (fun i => P.b (D.ord i)) j)
      (P.W (D.ord j)) ∧
    Joined (before (D.graph a) (fun i => P.a (D.ord i)) (fun i => P.b (D.ord i)) j)
      (P.C (D.ord j)) :=
  D.plan_parts_of_first a V.cover (V.disp a) j

include V in
theorem conn (a : Fin k → Action) :
    (support (D.graph a + copies univ (fun i => P.a (D.ord i)) +
      copies univ (fun i => P.b (D.ord i)))).Connected :=
  D.conn_of_first a V.cover (V.disp a)

include V in
theorem loop (a : Fin k → Action) : ∀ f ∈ D.graph a, ¬f.IsDiag :=
  D.graph_loopless V.sep a

include V in
/-- `joined` in the form of the ranked tests at `pos = 0`. -/
theorem tests_joined (a : Fin k → Action) (l : Fin k) :
    Joined (D.core a + copies (rankedBefore (fun _ => 0) (fun l => (D.site l).val) l)
        (fun l => D.reserved l (a l)) +
        copies (univ.filter fun j : Fin m => j.val < 0) (fun i => P.a (D.ord i)) +
        copies (univ.filter fun j : Fin m => j.val < 0) (fun i => P.b (D.ord i)))
      (D.A l (a l)) ∧
    Joined (D.core a + copies (rankedBefore (fun _ => 0) (fun l => (D.site l).val) l)
        (fun l => D.reserved l (a l)) +
        copies (univ.filter fun j : Fin m => j.val < 0) (fun i => P.a (D.ord i)) +
        copies (univ.filter fun j : Fin m => j.val < 0) (fun i => P.b (D.ord i)))
      (D.B l (a l)) := by
  have sub : ∀ e ∈ D.core a + copies (univ.filter fun l' : Fin k =>
        (D.site l').val < (D.site l).val) (fun l => D.reserved l (a l)),
      e ∈ D.core a + copies (rankedBefore (fun _ => 0) (fun l => (D.site l).val) l)
        (fun l => D.reserved l (a l)) +
        copies (univ.filter fun j : Fin m => j.val < 0) (fun i => P.a (D.ord i)) +
        copies (univ.filter fun j : Fin m => j.val < 0) (fun i => P.b (D.ord i)) := by
    intro e he
    rw [rankedBefore_zero]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl he)))
  exact ⟨joined_mono (V.joined a l).1 sub,joined_mono (V.joined a l).2 sub⟩

include V in
/-- `parts` in the form of the ranked tests at `pos = 0`. -/
theorem tests_parts (a : Fin k → Action) (j : Fin m) :
    Joined (D.core a + copies (univ.filter fun _ : Fin k => (0:ℕ) ≤ j.val)
        (fun l => D.reserved l (a l)) +
        copies (Iio j) (fun i => P.a (D.ord i)) + copies (Iio j) (fun i => P.b (D.ord i)))
      (P.U (D.ord j)) ∧
    Joined (D.core a + copies (univ.filter fun _ : Fin k => (0:ℕ) ≤ j.val)
        (fun l => D.reserved l (a l)) +
        copies (Iio j) (fun i => P.a (D.ord i)) + copies (Iio j) (fun i => P.b (D.ord i)))
      (P.W (D.ord j)) ∧
    Joined (D.core a + copies (univ.filter fun _ : Fin k => (0:ℕ) ≤ j.val)
        (fun l => D.reserved l (a l)) +
        copies (Iio j) (fun i => P.a (D.ord i)) + copies (Iio j) (fun i => P.b (D.ord i)))
      (P.C (D.ord j)) := by
  have hu : (univ.filter fun _ : Fin k => (0:ℕ) ≤ j.val) = univ :=
    filter_true_of_mem fun _ _ => Nat.zero_le _
  rw [hu]
  exact V.parts a j

def plan (a : Fin k → Action) : Plan n m :=
  P.restrictParts D.ord D.mono (D.graph a) (V.plan_parts a) (V.conn a) (V.loop a)

/-- The product plan's connector tests, restored lower sites first, each after the ordinary
removals below it. -/
def tests (a : Fin k → Action) : Ranked (V.plan a) k where
  core := D.core a
  edge := fun l => D.reserved l (a l)
  U := fun l => D.tested l (a l)
  A := fun l => D.A l (a l)
  B := fun l => D.B l (a l)
  S := fun l => D.S l (a l)
  pos := fun _ => 0
  rank := fun l => (D.site l).val
  base := rfl
  joined := V.tests_joined a
  parts := V.tests_parts a
  link := fun l => by
    cases h : a l
    · simpa [h,SiteData.reserved] using D.linkOn l
    · simpa [h,SiteData.reserved] using D.linkLeft l
    · simpa [h,SiteData.reserved] using D.linkRight l
  allow := fun l f hf => D.allow l (a l) f hf


/-- The earlier-aware connectors of each product plan. -/
def orders (a : Fin k → Action) : ConnectorsR (V.tests a) where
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
def family : FamilyR n m k where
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
      · unfold FamilyR.KC
        rw [h]
        exact (low j (hex j)).1
      · unfold FamilyR.KC
        rw [h]
        exact (low j (hex j)).2
    have zb : ∀ j, V.family.KC b j ∉ cutEdges X := by
      intro j
      rcases causalPairs_mem (V.family.tests b).core (V.family.plan b).a (V.family.plan b).b
        (V.family.plan b).U j with h|h
      · unfold FamilyR.KC
        rw [h]
        exact (low j (hex j)).1
      · unfold FamilyR.KC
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
    Grid.ConnectorPlanR x d m k where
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

end SiteValid0
end Reservations.Incidence.Plan

namespace Reservations.Bands.Schedules.Realized
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing Incidence Incidence.Plan
open Attachments.Connectors
variable {n m k : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {Ps : Schedules d hx} {T : Labels n} (Q : Realized Ps T)

/-- **Realized sites with displaced edges between final children, connectors first**:
`farU`, `farW`, `later`, `below`, `locality` are derived as in `ofFinalR`; `parts`, `conn`
and `loop` follow from `cover`, `disp` and `sep`; `cover` follows from `m + k = Ps.m`. What
remains is `disp` and `joined`. -/
theorem ofFinal0 (D : SiteData Q.plan m k) (hf : ∀ l, FinalLabel (D.site l) (D.e l))
    (hAB : ∀ l, Disjoint (D.A l .on) (D.B l .on)) (hcard : m + k = Ps.m)
    (disp : ∀ a l, a l = .on → ∀ u v, D.e l = s(u,v) →
      (support (D.core a + copies univ (fun l => D.reserved l (a l)))).Reachable u v)
    (joined : ∀ a l,
      Joined (D.core a + copies (univ.filter fun l' : Fin k => (D.site l').val < (D.site l).val)
          (fun l => D.reserved l (a l))) (D.A l (a l)) ∧
      Joined (D.core a + copies (univ.filter fun l' : Fin k => (D.site l').val < (D.site l).val)
          (fun l => D.reserved l (a l))) (D.B l (a l))) : SiteValid0 D :=
  have he : ∀ l, LiveLabel (D.site l) (D.e l) := fun l => liveLabel_of_final (hf l)
  { cover := D.cover_of_card hcard
    disp := disp
    sep := hAB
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
