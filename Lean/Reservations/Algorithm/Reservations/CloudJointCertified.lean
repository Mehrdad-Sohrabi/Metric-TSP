import Reservations.CloudJointVariation

/-! Individual realizations, permitting the orientation of an active
connector to be chosen after the active set in its band is known. -/
noncomputable section
namespace Reservations.Incidence.Plan.SiteData
open Finset TSPGap RecursiveTSP.Pricing Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {n M m k : ℕ} {P : Plan n M} {D : SiteData P m k}
  {lev : Fin M → ℕ} {S : D.Variation} {a : Fin k → Action}

structure Certified (D : SiteData P m k) (lev : Fin M → ℕ)
    (a : Fin k → Action) (S : D.Variation) : Prop where
  replay : S.Replayed lev a
  loop : ∀ e ∈ S.start, ¬e.IsDiag
  sep : ∀ l, Disjoint (D.A l .on) (D.B l .on)
  uv : ∀ j, Disjoint (S.left j) (S.right j)
  uc : ∀ j, Disjoint (S.left j) (S.principal j)
  wc : ∀ j, Disjoint (S.right j) (S.principal j)
  pair : ∀ j, Links (S.left j) (S.right j) (S.first j)
  link : ∀ j, Links (S.right j) (S.principal j) (S.second j)
  cheap : ∀ j, S.alt j ∈ betweenEdges (S.left j) (S.principal j)
  earlier : ∀ i j, i < j →
    S.first i ∉ cutEdges (S.left j) ∧ S.second i ∉ cutEdges (S.left j)
  later : ∀ i l, i < l → ∀ X, (X = P.U (D.site i) ∨ X = P.W (D.site i)) →
    D.keepOn l ∉ cutEdges X ∧ P.b (D.site l) ∉ cutEdges X ∧
      P.alt (D.site l) ∉ cutEdges X ∧ P.a (D.site l) ∉ cutEdges X

namespace Certified
variable (V : Certified D lev a S)

include V in
theorem loopless : ∀ e ∈ S.graph a, ¬e.IsDiag := by
  intro e he
  rcases Multiset.mem_add.mp he with h|h
  · rcases Multiset.mem_add.mp h with h|h
    · rcases Multiset.mem_add.mp h with h|h
      · exact V.loop _ h
      exact D.graph_loopless V.sep a _ (Multiset.mem_add.mpr (.inl
        (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr h))))))
    exact D.graph_loopless V.sep a _ (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inr h))))
  exact D.graph_loopless V.sep a _ (Multiset.mem_add.mpr (.inr h))

include V in
theorem plan_parts (j : Fin m) :
    Joined (before (S.graph a) S.first S.second j) (S.left j) ∧
    Joined (before (S.graph a) S.first S.second j) (S.right j) ∧
    Joined (before (S.graph a) S.first S.second j) (S.principal j) := by
  have sub : ∀ e ∈ S.atRow lev a j,
      e ∈ before (S.graph a) S.first S.second j := by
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
  obtain ⟨h1,h2,h3⟩ := (V.replay).ordinary j
  exact ⟨joined_mono h1 sub,joined_mono h2 sub,joined_mono h3 sub⟩


def plan : Plan n m where
  G := S.graph a
  a := S.first
  b := S.second
  alt := S.alt
  U := S.left
  W := S.right
  C := S.principal
  S := fun i => betweenEdges (S.left i) (S.principal i)
  uv := V.uv
  uc := V.uc
  wc := V.wc
  pair := V.pair
  second := V.link
  allowed := fun _ _ he => (mem_filter.mp he).2
  cheap := V.cheap
  earlier := V.earlier
  parts := V.plan_parts
  loopless := V.loopless
  connected := (V.replay).connected

def tests : Ranked (V.plan) k where
  core := S.core a
  edge := fun l => D.reserved l (a l)
  U := fun l => D.tested l (a l)
  A := fun l => Classical.choose ((V.replay).allowed l)
  B := fun l => Classical.choose (Classical.choose_spec ((V.replay).allowed l))
  S := fun l => D.S l (a l)
  pos := D.place lev a
  rank := D.ticket lev a
  base := rfl
  joined := fun l => by
    have h := Classical.choose_spec (Classical.choose_spec ((V.replay).allowed l))
    exact ⟨h.1,h.2.1⟩
  parts := (V.replay).ordinary
  link := fun l => (Classical.choose_spec (Classical.choose_spec ((V.replay).allowed l))).2.2.1
  allow := fun l => (Classical.choose_spec (Classical.choose_spec ((V.replay).allowed l))).2.2.2

/-- The earlier-aware connectors of each product plan. -/
def orders : ConnectorsR (V.tests) where
  active := activeOf a
  start := S.start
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


theorem own (i : Fin k) : V.orders.fixed i ∉ cutEdges (V.tests.U i) := by
  change D.fixedOf i (a i) ∉ cutEdges (D.tested i (a i))
  cases a i
  · exact SiteValid.keepOn_misses i
  · exact P.away _
  · exact SiteValid.alt_misses _

def kept (_V : Certified D lev a S) : Fin m → Label n := causalPairs (S.core a) S.first S.second S.left

def outside (i : Fin k) : Edges n :=
  S.start + copies (univ.erase i) (fun l => D.fixedOf l (a l)) + copies univ V.kept

theorem count (i : Fin k) :
    crossings (V.tests.U i) (V.orders.exterior V.kept) =
      crossings (V.tests.U i) (V.outside i) := by
  have hc : copies (univ : Finset (Fin k)) V.orders.fixed =
      V.orders.fixed i ::ₘ copies (univ.erase i) V.orders.fixed := by
    unfold copies
    conv_lhs => rw [← insert_erase (mem_univ i)]
    rw [insert_val_of_notMem (notMem_erase i univ),Multiset.map_cons]
  have eq : V.orders.exterior V.kept = V.outside i + {V.orders.fixed i} := by
    change V.orders.start + copies univ V.orders.fixed + copies univ V.kept =
      V.orders.start + copies (univ.erase i) V.orders.fixed + copies univ V.kept + _
    rw [hc,← Multiset.singleton_add]
    abel
  rw [eq,Connectors.Family.crossings_add,Connectors.Family.crossings_single (V.own i),add_zero]

theorem tour {c x d : Vec n} (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) (hd : ∀ e, c e ≤ d e) (t : Terms k)
    (lim : ∀ i, V.orders.Limits x d t i) (dec : V.orders.decisions V.kept) :
    TourAt c (V.orders.benchmark x d t + 1/2 - ∑ i, t.gain i) := by
  have sw : V.plan.swapped V.kept (causalReserved V.tests.core V.plan.a V.plan.b V.plan.U) :=
    causalPairs_swapped _ _ _ _ (fun i h => V.plan.away i ((show V.plan.a i = V.plan.b i from h) ▸ V.plan.across i))
  have odd : ∀ i, Odd (crossings (V.plan.U i) (V.tests.keep V.kept)) :=
    causalPairs_odd _ _ _ _ V.plan.across V.plan.away V.plan.earlier
  obtain ⟨v,w,hw,ht⟩ := V.orders.tour hn hc hx d hd sw odd dec
  refine ⟨v,w,hw,ht.trans ?_⟩
  have hh := sum_le_sum (s:=univ) fun i _ => V.orders.save hx (lim i)
  rw [sum_add_distrib] at hh
  rw [unit]
  unfold ConnectorsR.benchmark
  linarith only [hh]

end Certified
end Reservations.Incidence.Plan.SiteData
