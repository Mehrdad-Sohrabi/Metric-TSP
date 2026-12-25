import Reservations.CloudJointVariation

/-!
# Variable ordinary slots after contracting active connectors

The principal class and orientation of an ordinary row may now vary with
the action vector. To keep the decisions causal it suffices that the
slots *above* the current connector have not changed. It is unnecessary
to preserve any ordinary row below it.
-/
noncomputable section
namespace Reservations.Incidence.Plan.SiteData
open Finset TSPGap RecursiveTSP.Pricing Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {n M m k : ℕ} {P : Plan n M} {D : SiteData P m k}
  {lev : Fin M → ℕ} {S : (Fin k → Action) → D.Variation}

structure Scenario (D : SiteData P m k) (lev : Fin M → ℕ)
    (S : (Fin k → Action) → D.Variation) : Prop where
  replay : ∀ a, (S a).Replayed lev a
  loop : ∀ a, ∀ e ∈ (S a).start, ¬e.IsDiag
  sep : ∀ l, Disjoint (D.A l .on) (D.B l .on)
  uv : ∀ a j, Disjoint ((S a).left j) ((S a).right j)
  uc : ∀ a j, Disjoint ((S a).left j) ((S a).principal j)
  wc : ∀ a j, Disjoint ((S a).right j) ((S a).principal j)
  pair : ∀ a j, Links ((S a).left j) ((S a).right j) ((S a).first j)
  link : ∀ a j, Links ((S a).right j) ((S a).principal j) ((S a).second j)
  cheap : ∀ a j, (S a).alt j ∈ betweenEdges ((S a).left j) ((S a).principal j)
  earlier : ∀ a i j, i < j →
    (S a).first i ∉ cutEdges ((S a).left j) ∧ (S a).second i ∉ cutEdges ((S a).left j)
  later : ∀ i l, i < l → ∀ X, (X = P.U (D.site i) ∨ X = P.W (D.site i)) →
    D.keepOn l ∉ cutEdges X ∧ P.b (D.site l) ∉ cutEdges X ∧
      P.alt (D.site l) ∉ cutEdges X ∧ P.a (D.site l) ∉ cutEdges X
  below : ∀ a j i, D.ord j < D.site i →
    ∀ X, (X = P.U (D.site i) ∨ X = P.W (D.site i)) →
    (S a).first j ∉ cutEdges X ∧ (S a).second j ∉ cutEdges X
  locality : ∀ a l j, ∀ f, (f = D.keepOn l ∨ f = P.b (D.site l) ∨
    f = P.alt (D.site l) ∨ f = P.a (D.site l)) →
      f ∈ cutEdges ((S a).left j) → D.ord j ≤ D.site l
  early : ∀ a b i, (∀ j, j < i → a j = b j) →
    ∀ X, (X = P.U (D.site i) ∨ X = P.W (D.site i)) →
    crossings X (S a).start = crossings X (S b).start
  high : ∀ a b i, (∀ j, j < i → a j = b j) → ∀ j, D.site i < D.ord j →
    (S a).first j = (S b).first j ∧ (S a).second j = (S b).second j ∧
    (S a).left j = (S b).left j ∧
    crossings ((S a).left j) (S a).start = crossings ((S a).left j) (S b).start

namespace Scenario
variable (V : Scenario D lev S)

include V in
theorem loopless (a : Fin k → Action) : ∀ e ∈ (S a).graph a, ¬e.IsDiag := by
  intro e he
  rcases Multiset.mem_add.mp he with h|h
  · rcases Multiset.mem_add.mp h with h|h
    · rcases Multiset.mem_add.mp h with h|h
      · exact V.loop a _ h
      exact D.graph_loopless V.sep a _ (Multiset.mem_add.mpr (.inl
        (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr h))))))
    exact D.graph_loopless V.sep a _ (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inr h))))
  exact D.graph_loopless V.sep a _ (Multiset.mem_add.mpr (.inr h))

include V in
theorem plan_parts (a : Fin k → Action) (j : Fin m) :
    Joined (before ((S a).graph a) (S a).first (S a).second j) ((S a).left j) ∧
    Joined (before ((S a).graph a) (S a).first (S a).second j) ((S a).right j) ∧
    Joined (before ((S a).graph a) (S a).first (S a).second j) ((S a).principal j) := by
  have sub : ∀ e ∈ (S a).atRow lev a j,
      e ∈ before ((S a).graph a) (S a).first (S a).second j := by
    intro e he
    unfold before Variation.graph
    rcases Multiset.mem_add.mp he with he|he
    · rcases Multiset.mem_add.mp he with he|he
      · rcases Multiset.mem_add.mp he with he|he
        · exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
            (Multiset.mem_add.mpr (.inl he)))))
        · obtain ⟨l,_,rfl⟩ := mem_copies.mp he
          exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
            (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨l,mem_univ _,rfl⟩))))))
      · exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr he)))
    · exact Multiset.mem_add.mpr (.inr he)
  obtain ⟨h1,h2,h3⟩ := (V.replay a).ordinary j
  exact ⟨joined_mono h1 sub,joined_mono h2 sub,joined_mono h3 sub⟩


def plan (a : Fin k → Action) : Plan n m where
  G := (S a).graph a
  a := (S a).first
  b := (S a).second
  alt := (S a).alt
  U := (S a).left
  W := (S a).right
  C := (S a).principal
  S := fun i => betweenEdges ((S a).left i) ((S a).principal i)
  uv := V.uv a
  uc := V.uc a
  wc := V.wc a
  pair := V.pair a
  second := V.link a
  allowed := fun _ _ he => (mem_filter.mp he).2
  cheap := V.cheap a
  earlier := V.earlier a
  parts := V.plan_parts a
  loopless := V.loopless a
  connected := (V.replay a).connected

def tests (a : Fin k → Action) : Ranked (V.plan a) k where
  core := (S a).core a
  edge := fun l => D.reserved l (a l)
  U := fun l => D.tested l (a l)
  A := fun l => Classical.choose ((V.replay a).allowed l)
  B := fun l => Classical.choose (Classical.choose_spec ((V.replay a).allowed l))
  S := fun l => D.S l (a l)
  pos := D.place lev a
  rank := D.ticket lev a
  base := rfl
  joined := fun l => by
    have h := Classical.choose_spec (Classical.choose_spec ((V.replay a).allowed l))
    exact ⟨h.1,h.2.1⟩
  parts := (V.replay a).ordinary
  link := fun l => (Classical.choose_spec (Classical.choose_spec ((V.replay a).allowed l))).2.2.1
  allow := fun l => (Classical.choose_spec (Classical.choose_spec ((V.replay a).allowed l))).2.2.2

/-- The earlier-aware connectors of each product plan. -/
def orders (a : Fin k → Action) : ConnectorsR (V.tests a) where
  active := activeOf a
  start := (S a).start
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
      · exact (hm _ (.inl rfl)).2.2.2 hc
      · exact (hm _ (.inl rfl)).2.2.2 hc
      · exact (hm _ (.inr rfl)).2.2.2 hc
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
theorem core_cross (a b : Fin k → Action) (i : Fin k)
    (hab : ∀ j, j < i → a j = b j) (o : Fin m) (hgt : D.site i < D.ord o) :
    crossings ((S a).left o) ((S a).core a) =
    crossings ((S a).left o) ((S b).core b) := by
  let X := (S a).left o
  have key : ∀ l, i ≤ l → ∀ s, D.fixedOf l s ∉ cutEdges X ∧ D.pair l ∉ cutEdges X := by
    intro l h s
    have away : ∀ f, (f = D.keepOn l ∨ f = P.b (D.site l) ∨ f = P.alt (D.site l) ∨
        f = P.a (D.site l)) → f ∉ cutEdges X :=
      fun f hf hc => (not_le_of_gt hgt) ((V.locality a l o f hf hc).trans (D.anti.antitone h))
    refine ⟨?_,away _ (.inr (.inr (.inr rfl)))⟩
    cases s
    · exact away _ (.inl rfl)
    · exact away _ (.inr (.inl rfl))
    · exact away _ (.inr (.inr (.inl rfl)))
  have fixed : crossings X (copies univ (fun l => D.fixedOf l (a l))) =
      crossings X (copies univ (fun l => D.fixedOf l (b l))) := by
    rw [crossings_copies,crossings_copies]
    refine sum_congr rfl fun l _ => ?_
    rcases lt_or_ge l i with h|h
    · rw [hab l h]
    · rw [ite_eq_right (key l h (a l)).1,ite_eq_right (key l h (b l)).1]
  have pairs : crossings X (copies (activeOf a) D.pair) =
      crossings X (copies (activeOf b) D.pair) := by
    rw [crossings_copies,crossings_copies,activeOf,activeOf,sum_filter,sum_filter]
    refine sum_congr rfl fun l _ => ?_
    rcases lt_or_ge l i with h|h
    · rw [hab l h]
    · simp [(key l h (a l)).2]
  unfold Variation.core
  simp only [crossings_add']
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (V.high a b i hab o hgt).2.2.2 fixed) pairs

theorem stable (a b : Fin k → Action) (i : Fin k) (hab : ∀ j, j < i → a j = b j)
    (X : Finset (Fin n)) (hX : X = P.U (D.site i) ∨ X = P.W (D.site i)) :
    crossings X (copies univ (V.family.KC a)) = crossings X (copies univ (V.family.KC b)) := by
  have low (v : Fin k → Action) (j : Fin m) (hj : D.ord j < D.site i) :
      V.family.KC v j ∉ cutEdges X := by
    obtain ⟨ma,mb⟩ := V.below v j i hj X hX
    unfold FamilyR.KC
    rcases causalPairs_mem (V.family.tests v).core (V.family.plan v).a (V.family.plan v).b
        (V.family.plan v).U j with h|h
    · rw [h]; exact ma
    rw [h]; exact mb
  have high : ∀ j : Fin m, D.site i < D.ord j → V.family.KC a j = V.family.KC b j := by
    intro j
    induction j using WellFoundedGT.induction with
    | ind j ih =>
      intro h
      obtain ⟨ma,mb,mu,_⟩ := V.high a b i hab j h
      let A := (S a).core a
      let B := (S b).core b
      change causalPairs A (S a).first (S a).second (S a).left j =
        causalPairs B (S b).first (S b).second (S b).left j
      rw [causalPairs_eq A,causalPairs_eq B]
      have rest : copies (univ.filter fun l : Fin m => j < l)
          (causalPairs A (S a).first (S a).second (S a).left) =
          copies (univ.filter fun l : Fin m => j < l)
          (causalPairs B (S b).first (S b).second (S b).left) := by
        unfold copies
        refine Multiset.map_congr rfl fun l hl => ?_
        have hl' := (mem_filter.mp (mem_val.mp hl)).2
        exact ih l hl' (h.trans (D.mono hl'))
      rw [rest,crossings_add',crossings_add',←mu,ma,mb]
      have hp : crossings ((S a).left j) A = crossings ((S a).left j) B :=
        V.core_cross a b i hab j h
      rw [hp]
  rw [crossings_copies,crossings_copies]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_or_gt_of_ne (D.apart j i) with h|h
  · rw [ite_eq_right (low a j h),ite_eq_right (low b j h)]
  rw [high j h]

/-- **Causality for `k` earlier-aware connectors**, by the class argument. -/
theorem family_causal : V.family.Causal := by
  intro a b i hab
  have comp : ∀ X, (X = P.U (D.site i) ∨ X = P.W (D.site i)) →
      crossings X (V.family.outside a i) = crossings X (V.family.outside b i) := by
    intro X hX
    have fixed : crossings X (copies (univ.erase i) (fun l => D.fixedOf l (a l))) =
        crossings X (copies (univ.erase i) (fun l => D.fixedOf l (b l))) := by
      rw [crossings_copies,crossings_copies]
      refine sum_congr rfl fun l hl => ?_
      rcases lt_or_gt_of_ne (mem_erase.mp hl).1 with h|h
      · rw [hab l h]
      · obtain ⟨hk,hb,ha,_⟩ := V.later i l h X hX
        have hfix : ∀ s, D.fixedOf l s ∉ cutEdges X := by
          intro s
          cases s
          · exact hk
          · exact hb
          · exact ha
        rw [ite_eq_right (hfix _),ite_eq_right (hfix _)]
    unfold FamilyR.outside
    simp only [crossings_add']
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (V.early a b i hab X hX) fixed)
      (V.stable a b i hab X hX)
  have ec : ∀ X, V.family.earlierCount a i X = V.family.earlierCount b i X := by
    intro X
    unfold FamilyR.earlierCount
    congr 1
    ext j
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨hj,ha,hc⟩
      exact ⟨hj,(hab j hj) ▸ ha,hc⟩
    · rintro ⟨hj,hb,hc⟩
      exact ⟨hj,(hab j hj).symm ▸ hb,hc⟩
  unfold FamilyR.visible
  rw [comp (V.family.U i) (.inl rfl),comp (V.family.V i) (.inr rfl),ec,ec]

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


end Scenario
end Reservations.Incidence.Plan.SiteData
