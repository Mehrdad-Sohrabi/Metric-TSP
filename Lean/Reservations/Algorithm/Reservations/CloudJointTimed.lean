import Reservations.SiteNextPrice

/-!
# Interleaving connector restorations with lower-level ordinary pairs

The clock is an input. Its only obligations for the restoration algorithm
are the connectivity of the final graph and of the three parts at each
ordinary step. These suffice for the same causality and benchmark as for
the original schedule.
-/
noncomputable section
namespace Reservations.Incidence.Plan
open Finset TSPGap RecursiveTSP.Pricing Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 4000000
variable {n M m k : ℕ}

namespace SiteData
variable {P : Plan n M} (D : SiteData P m k)
variable (pos rk : (Fin k → Action) → Fin k → ℕ)
def timedRest (a : Fin k → Action) (l : Fin k) : Edges n :=
  D.core a + copies (rankedBefore (pos a) (rk a) l)
    (fun l => D.reserved l (a l)) +
    copies (univ.filter fun j : Fin m => j.val < pos a l) (fun i => P.a (D.ord i)) +
    copies (univ.filter fun j : Fin m => j.val < pos a l) (fun i => P.b (D.ord i))

open Classical in
/-- **The current component** of the first end of the reserved link at its restoration
(Draft line 5272). -/
def timedA (a : Fin k → Action) (l : Fin k) : Finset (Fin n) :=
  univ.filter fun w => (support (D.timedRest pos rk a l)).Reachable (D.resEnds a l).1 w

open Classical in
/-- **The current component** of the second end of the reserved link at its restoration. -/
def timedB (a : Fin k → Action) (l : Fin k) : Finset (Fin n) :=
  univ.filter fun w => (support (D.timedRest pos rk a l)).Reachable (D.resEnds a l).2 w

open Classical in
/-- The allowed labels of the site joining the two current components (Draft line 5276). -/
def timedAllowed (a : Fin k → Action) (l : Fin k) : Finset (Label n) :=
  (D.S l (a l)).filter fun f => Links (D.timedA pos rk a l) (D.timedB pos rk a l) f

theorem timedA_joined (a : Fin k → Action) (l : Fin k) : Joined (D.timedRest pos rk a l) (D.timedA pos rk a l) := by
  classical
  intro u hu v hv
  unfold timedA at hu hv
  exact ((mem_filter.mp hu).2.symm).trans (mem_filter.mp hv).2

theorem timedB_joined (a : Fin k → Action) (l : Fin k) : Joined (D.timedRest pos rk a l) (D.timedB pos rk a l) := by
  classical
  intro u hu v hv
  unfold timedB at hu hv
  exact ((mem_filter.mp hu).2.symm).trans (mem_filter.mp hv).2

theorem link_timed (a : Fin k → Action) (l : Fin k) :
    Links (D.timedA pos rk a l) (D.timedB pos rk a l) (D.reserved l (a l)) := by
  classical
  refine ⟨(D.resEnds a l).1,?_,(D.resEnds a l).2,?_,D.resEnds_spec a l⟩
  · unfold timedA
    exact mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.refl _⟩
  · unfold timedB
    exact mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.refl _⟩

theorem allow_timed (a : Fin k → Action) (l : Fin k) :
    ∀ f ∈ D.timedAllowed pos rk a l, Links (D.timedA pos rk a l) (D.timedB pos rk a l) f := by
  classical
  intro f hf
  unfold timedAllowed at hf
  exact (mem_filter.mp hf).2

/-- With the paper's contact connectivity nothing is lost by the restriction. -/
theorem timedAllowed_eq (a : Fin k → Action) (l : Fin k)
    (h : ∀ f ∈ D.S l (a l), Links (D.timedA pos rk a l) (D.timedB pos rk a l) f) :
    D.timedAllowed pos rk a l = D.S l (a l) := by
  classical
  unfold timedAllowed
  exact filter_true_of_mem h

/-- **Two sets joined at restoration and linked by the reserved link lie in the two current
components**, so every label linking them is kept. -/
theorem links_timed_of_joined (a : Fin k → Action) (l : Fin k) {X Y : Finset (Fin n)}
    (hX : Joined (D.timedRest pos rk a l) X) (hY : Joined (D.timedRest pos rk a l) Y)
    (hl : Links X Y (D.reserved l (a l))) {f : Label n} (hf : Links X Y f) :
    Links (D.timedA pos rk a l) (D.timedB pos rk a l) f := by
  classical
  obtain ⟨x,hx,y,hy,hxy⟩ := hl
  obtain ⟨p,hp,q,hq,rfl⟩ := hf
  have he : s((D.resEnds a l).1,(D.resEnds a l).2) = s(x,y) := (D.resEnds_spec a l).symm.trans hxy
  rcases Sym2.eq_iff.mp he with ⟨h1,h2⟩|⟨h1,h2⟩
  · refine ⟨p,?_,q,?_,rfl⟩
    · unfold timedA
      exact mem_filter.mpr ⟨mem_univ _,h1 ▸ hX x hx p hp⟩
    · unfold timedB
      exact mem_filter.mpr ⟨mem_univ _,h2 ▸ hY y hy q hq⟩
  · refine ⟨q,?_,p,?_,Sym2.eq_swap⟩
    · unfold timedA
      exact mem_filter.mpr ⟨mem_univ _,h1 ▸ hY y hy q hq⟩
    · unfold timedB
      exact mem_filter.mpr ⟨mem_univ _,h2 ▸ hX x hx p hp⟩


end SiteData

structure SiteValidTimed {P : Plan n M} (D : SiteData P m k)
    (pos rk : (Fin k → Action) → Fin k → ℕ) : Prop where
  /-- every removal of the realized plan is ordinary or a site -/
  cover : ∀ j : Fin M, (∃ i, D.ord i = j) ∨ (∃ l, D.site l = j)
  /-- the reserved anchor link of an active connector joins disjoint sets -/
  sep : ∀ l, Disjoint (D.A l .on) (D.B l .on)
  farU : ∀ l, D.e l ∉ cutEdges (P.U (D.site l))
  farW : ∀ l, D.e l ∉ cutEdges (P.W (D.site l))
  later : ∀ i l, i < l → ∀ X, (X = P.U (D.site i) ∨ X = P.W (D.site i)) →
    D.e l ∉ cutEdges X ∧ D.keepOn l ∉ cutEdges X ∧ P.b (D.site l) ∉ cutEdges X ∧
      P.alt (D.site l) ∉ cutEdges X ∧ P.a (D.site l) ∉ cutEdges X
  below : ∀ o i, o < D.site i → ∀ X, (X = P.U (D.site i) ∨ X = P.W (D.site i)) →
    P.a o ∉ cutEdges X ∧ P.b o ∉ cutEdges X
  locality : ∀ l o, ∀ f, (f = D.e l ∨ f = D.keepOn l ∨ f = P.b (D.site l) ∨
    f = P.alt (D.site l) ∨ f = P.a (D.site l)) → f ∈ cutEdges (P.U o) → o ≤ D.site l
  tests_parts (a : Fin k → Action) (j : Fin m) :
    Joined (D.core a + copies (univ.filter fun l : Fin k => pos a l ≤ j.val)
        (fun l => D.reserved l (a l)) +
        copies (Iio j) (fun i => P.a (D.ord i)) + copies (Iio j) (fun i => P.b (D.ord i)))
      (P.U (D.ord j)) ∧
    Joined (D.core a + copies (univ.filter fun l : Fin k => pos a l ≤ j.val)
        (fun l => D.reserved l (a l)) +
        copies (Iio j) (fun i => P.a (D.ord i)) + copies (Iio j) (fun i => P.b (D.ord i)))
      (P.W (D.ord j)) ∧
    Joined (D.core a + copies (univ.filter fun l : Fin k => pos a l ≤ j.val)
        (fun l => D.reserved l (a l)) +
        copies (Iio j) (fun i => P.a (D.ord i)) + copies (Iio j) (fun i => P.b (D.ord i)))
      (P.C (D.ord j))
  conn (a : Fin k → Action) :
    (support (D.graph a + copies univ (fun i => P.a (D.ord i)) +
      copies univ (fun i => P.b (D.ord i)))).Connected
namespace SiteValidTimed
variable {P : Plan n M} {D : SiteData P m k} {pos rk : (Fin k → Action) → Fin k → ℕ} (V : SiteValidTimed D pos rk)

include V in
theorem plan_parts (a : Fin k → Action) (j : Fin m) :
    Joined (before (D.graph a) (fun i => P.a (D.ord i)) (fun i => P.b (D.ord i)) j)
      (P.U (D.ord j)) ∧
    Joined (before (D.graph a) (fun i => P.a (D.ord i)) (fun i => P.b (D.ord i)) j)
      (P.W (D.ord j)) ∧
    Joined (before (D.graph a) (fun i => P.a (D.ord i)) (fun i => P.b (D.ord i)) j)
      (P.C (D.ord j)) := by
  have sub : ∀ e ∈ D.core a + copies (univ.filter fun l : Fin k => pos a l ≤ j.val)
        (fun l => D.reserved l (a l)) +
        copies (Iio j) (fun i => P.a (D.ord i)) + copies (Iio j) (fun i => P.b (D.ord i)),
      e ∈ before (D.graph a) (fun i => P.a (D.ord i)) (fun i => P.b (D.ord i)) j := by
    intro e he
    unfold before SiteData.graph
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
  obtain ⟨h1,h2,h3⟩ := V.tests_parts a j
  exact ⟨joined_mono h1 sub,joined_mono h2 sub,joined_mono h3 sub⟩

include V in
theorem loop (a : Fin k → Action) : ∀ f ∈ D.graph a, ¬f.IsDiag :=
  D.graph_loopless V.sep a

def plan (a : Fin k → Action) : Plan n m :=
  P.restrictParts D.ord D.mono (D.graph a) (V.plan_parts a) (V.conn a) (V.loop a)

/-- The product plan's connector tests, restored lower sites first, each after the ordinary
removals below it. -/
def tests (a : Fin k → Action) : Ranked (V.plan a) k where
  core := D.core a
  edge := fun l => D.reserved l (a l)
  U := fun l => D.tested l (a l)
  A := fun l => D.timedA pos rk a l
  B := fun l => D.timedB pos rk a l
  S := fun l => D.timedAllowed pos rk a l
  pos := pos a
  rank := rk a
  base := rfl
  joined := fun l => ⟨D.timedA_joined pos rk a l,D.timedB_joined pos rk a l⟩
  parts := V.tests_parts a
  link := fun l => D.link_timed pos rk a l
  allow := fun l f hf => D.allow_timed pos rk a l f hf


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

include V

theorem price_split (f : Fin M → ℝ) :
    (∑ i, f i) = (∑ j, f (D.ord j)) + ∑ l, f (D.site l) := by
  have u : (univ : Finset (Fin M)) = (univ.image D.ord) ∪ (univ.image D.site) := by
    ext i
    simpa only [mem_univ,mem_union,mem_image,true_and,true_iff] using V.cover i
  have sep : Disjoint (univ.image D.ord) (univ.image D.site) := by
    rw [disjoint_left]
    rintro i hi hk
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    obtain ⟨l,_,eq⟩ := mem_image.mp hk
    exact D.apart j l eq.symm
  rw [u,sum_union sep,sum_image D.mono.injective.injOn,sum_image D.anti.injective.injOn]

theorem benchmark_exact (x d : Vec n) (t : Terms k) (a : Fin k → Action) :
    (V.orders a).benchmark x d t + (∑ l, D.surplus x d t l) +
      (∑ l, if l ∈ activeOf a then d (D.e l) - t.u l * (1 + t.w l) else 0) =
        P.oldPrice x d := by
  have act : (∑ l, if l ∈ activeOf a then d (D.e l) - t.u l * (1 + t.w l) else 0) =
      (∑ l, if l ∈ activeOf a then d (D.e l) else 0) -
      ∑ l, if l ∈ activeOf a then t.u l * (1+t.w l) else 0 := by
    rw [←sum_sub_distrib]
    exact sum_congr rfl fun l _ => by split <;> simp
  rw [act]
  change cost d (D.start a + copies univ (fun j => P.a (D.ord j)) +
        copies univ (fun j => P.b (D.ord j))) - (∑ j, P.oldIncome x d (D.ord j)) +
      (∑ l, (d (P.a (D.site l)) + t.u l*(1-t.z l) +
        if l ∈ activeOf a then t.u l*(1+t.w l) else 0)) + _ + _ = _
  rw [oldPrice,full,cost_add,cost_add,cost_copies,cost_copies,cost_add,cost_add,
    cost_copies,cost_copies,V.price_split (fun i => d (P.a i)),
    V.price_split (fun i => d (P.b i)),V.price_split (P.oldIncome x d)]
  simp only [SiteData.surplus,sum_add_distrib,sum_sub_distrib]
  linarith only [D.start_cost d a]

theorem benchmark_bound (x d : Vec n) (t : Terms k) (a : Fin k → Action)
    (displace : ∀ l, t.u l * (1+t.w l) ≤ d (D.e l)) :
    (V.orders a).benchmark x d t ≤ P.oldPrice x d - ∑ l, D.surplus x d t l := by
  apply le_sub_iff_add_le.mpr
  rw [← V.benchmark_exact x d t a]
  exact le_add_of_nonneg_right (sum_nonneg fun l _ => ite_nonneg
    (sub_nonneg.mpr (displace l)) le_rfl)
end SiteValidTimed
end Reservations.Incidence.Plan
