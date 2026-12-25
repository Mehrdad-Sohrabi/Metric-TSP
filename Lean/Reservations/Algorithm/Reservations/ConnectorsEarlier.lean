import Reservations.CausalFamily

/-!
# Connectors whose decisions count the active pairs of earlier connectors

`Connectors.unique` asks that the pair of an active connector crosses no tested side other
than its own. For realized sites decided top down (higher regions first) this can fail: a
lower site may lie inside a member of a higher one, and the higher site's pair may end in
that lower member. The paper's rule (Draft lines 5329–5352) decides each connector from the
parity of all *earlier* edges, which include the active pairs of earlier connectors.

`ConnectorsE` keeps the fields of `Connectors` but replaces `unique` by

* `own`: an active pair crosses its own tested side;
* `earlierOnly`: an active pair crosses another tested side only for a later connector.

`decisions` adds to the exterior count the number of earlier active pairs crossing the
tested side (`earlier`), and `parity` still gives `OddTests`. Every `Connectors` is a
`ConnectorsE` (`Connectors.toE`). The tour, the limits and the saving carry over
(`tour`, `Limits`, `save`, `benchmark`).

`FamilyE` is a family of such plans with choice-independent pairs (`pairOf`). Its forward
decisions read the exterior without the connector's own kept link plus the earlier active
pairs (`visible`); `commit`, `tour`, `gain_tour` and the class argument `causal_of_product`
carry over with the same hypotheses as `causalC_of_product`. `Grid.ConnectorPlanE` and
`Directed.connectorE_credit` feed the tour into the payment inequality.
-/
noncomputable section
namespace Reservations.Incidence.Plan.Attachments
open Finset TSPGap RecursiveTSP.Pricing Connectors
set_option maxHeartbeats 2000000
variable {n m k : ℕ} {c x d : Vec n} {P : Plan n m} {E : Attachments P k}

/-- Connectors whose active pairs may cross the tested sides of later connectors. -/
structure ConnectorsE (E : Attachments P k) where
  active : Finset (Fin k)
  start : Edges n
  pair : Fin k → Label n
  fixed : Fin k → Label n
  base : E.core = start + copies univ fixed + copies active pair
  own : ∀ i, i ∈ active → pair i ∈ cutEdges (E.U i)
  earlierOnly : ∀ i j, j ∈ active → j ≠ i → pair j ∈ cutEdges (E.U i) → j < i
  off : ∀ i, i ∉ active → E.edge i = pair i

/-- Every `Connectors` is a `ConnectorsE`. -/
def Connectors.toE (C : Connectors E) : ConnectorsE E where
  active := C.active
  start := C.start
  pair := C.pair
  fixed := C.fixed
  base := C.base
  own := fun i hi => (C.unique i i hi).mpr rfl
  earlierOnly := fun i j hj hne hc => absurd ((C.unique i j hj).mp hc) hne
  off := C.off

namespace ConnectorsE
variable (C : ConnectorsE E) {K R : Fin m → Label n} {i : Fin k}

def exterior (K : Fin m → Label n) := C.start + copies univ C.fixed + copies univ K

/-- The earlier active pairs crossing the tested side of connector `i`. -/
def earlier (i : Fin k) : ℕ :=
  (C.active.filter fun j => j < i ∧ C.pair j ∈ cutEdges (E.U i)).card

def decisions (K : Fin m → Label n) :=
  ∀ i, if i ∈ C.active then Even (crossings (E.U i) (C.exterior K) + C.earlier i)
    else Odd (crossings (E.U i) (C.exterior K) + C.earlier i)

theorem pairs_count (i : Fin k) :
    crossings (E.U i) (copies C.active C.pair) =
      (if i ∈ C.active then 1 else 0) + C.earlier i := by
  have hc : crossings (E.U i) (copies C.active C.pair) =
      (C.active.filter fun j => C.pair j ∈ cutEdges (E.U i)).card := by
    unfold crossings copies
    rw [Multiset.filter_map,Multiset.card_map]
    rfl
  have split : (C.active.filter fun j => C.pair j ∈ cutEdges (E.U i)) =
      (C.active.filter fun j => j = i) ∪
        (C.active.filter fun j => j < i ∧ C.pair j ∈ cutEdges (E.U i)) := by
    ext j
    simp only [mem_filter,mem_union]
    constructor
    · rintro ⟨hj,hcr⟩
      by_cases he : j = i
      · exact .inl ⟨hj,he⟩
      · exact .inr ⟨hj,C.earlierOnly i j hj he hcr,hcr⟩
    · rintro (⟨hj,rfl⟩|⟨hj,_,hcr⟩)
      · exact ⟨hj,C.own j hj⟩
      · exact ⟨hj,hcr⟩
  have disj : Disjoint (C.active.filter fun j => j = i)
      (C.active.filter fun j => j < i ∧ C.pair j ∈ cutEdges (E.U i)) := by
    rw [disjoint_left]
    intro j h1 h2
    rw [(mem_filter.mp h1).2] at h2
    exact lt_irrefl _ (mem_filter.mp h2).2.1
  have hone : (C.active.filter fun j => j = i).card = if i ∈ C.active then 1 else 0 := by
    split_ifs with hi
    · exact card_eq_one.mpr ⟨i,by ext j; simp only [mem_filter,mem_singleton]; constructor
        <;> [exact fun h => h.2; exact fun h => ⟨h ▸ hi,h⟩]⟩
    · exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j hj he => hi (he ▸ hj))
  rw [hc,split,card_union_of_disjoint disj,hone]
  rfl

theorem parity (h : C.decisions K)
    (ho : ∀ i, Odd (crossings (P.U i) (E.keep K))) : E.OddTests K := by
  refine ⟨ho,fun i => ?_⟩
  have hu := h i
  have hsum : E.keep K = C.exterior K + copies C.active C.pair := by
    rw [keep,C.base,exterior,add_right_comm]
  rw [hsum,Connectors.Family.crossings_add,C.pairs_count i]
  by_cases hi : i ∈ C.active
  · rw [ite_eq_left hi] at hu
    rw [ite_eq_left hi]
    have : crossings (E.U i) (C.exterior K) + (1 + C.earlier i) =
        (crossings (E.U i) (C.exterior K) + C.earlier i) + 1 := by ring
    rw [this]
    exact hu.add_odd odd_one
  · rw [ite_eq_right hi] at hu
    rw [ite_eq_right hi,zero_add]
    exact hu

def remainder := C.start + copies univ P.a + copies univ P.b

def expense (x d : Vec n) (i : Fin k) :=
  (if i ∈ C.active then d (C.pair i) else 0) +
    d (C.fixed i) + d (E.edge i) * E.forbidden x i

theorem tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, c e ≤ d e) (hs : P.swapped K R)
    (ho : ∀ i, Odd (crossings (P.U i) (E.keep K))) (h : C.decisions K) :
    TourAt c (cost d C.remainder + lpCost c x / 2 -
      (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) +
        ∑ i, C.expense x d i) := by
  obtain ⟨v,w,hw,ht⟩ := E.tour hn hc hx d hd hs (C.parity h ho)
  refine ⟨v,w,hw,ht.trans ?_⟩
  rw [full,E.base,C.base]
  simp only [expense,remainder,cost_add,cost_copies,sum_add_distrib,benefit,sum_sub_distrib,
    ← sum_filter,filter_mem_eq_inter,univ_inter]
  exact le_of_eq (by ring)

def reference (d : Vec n) (t : Terms k) (i : Fin k) :=
  d (C.pair i) + t.u i*(1-t.z i) + if i ∈ C.active then t.u i*(1+t.w i) else 0

structure Limits (x d : Vec n) (t : Terms k) (i : Fin k) : Prop where
  low : (Column.f:ℝ) ≤ t.z i
  high : t.z i ≤ (Column.f:ℝ)+0.0044
  pos : 0 ≤ t.u i
  price : t.u i ≤ d (C.pair i)
  band : t.w i ≤ Bands.ratio
  nonneg : 0 ≤ t.loss i
  on : i ∈ C.active → E.S i ⊆ cutEdges (E.U i) ∧ deficit E x i (t.z i) ≤ 0.145 ∧
    ∃ f r, 0 ≤ r ∧ d (C.fixed i) ≤ t.u i*(1+f) ∧ d (E.edge i) ≤ t.u i*(1+r) ∧
      deficit E x i (t.z i)+f+r ≤ t.loss i
  off : i ∉ C.active → d (C.fixed i) ≤ t.u i*(1+Bands.ratio) ∧
    d (C.pair i) ≤ t.u i*(1+Bands.ratio) ∧ E.forbidden x i ≤ 0.063

theorem cost_active {u z f r : ℝ} (hx : x ∈ subtourLP n) (hi : i ∈ C.active)
    (h : E.S i ⊆ cutEdges (E.U i)) (hf : d (C.fixed i) ≤ u*(1+f))
    (hr : d (E.edge i) ≤ u*(1+r)) (hu : 0 ≤ u) (rr : 0 ≤ r)
    (hz : (Column.f:ℝ) ≤ z) (hd : deficit E x i z ≤ 0.145) :
    C.expense x d i ≤ d (C.pair i) + u*(1-z) + u*(1+deficit E x i z+f+r) := by
  have nn : 0 ≤ E.forbidden x i := sum_nonneg fun _ _ => hx.1 _
  have ze : 0.145 ≤ z := (by norm_num [Column.f] : (0.145:ℝ) ≤ Column.f).trans hz
  have ne : E.forbidden x i ≤ 1 := by
    rw [forbidden_eq x z h]
    linarith only [ze,hd]
  have rr' := mul_le_of_le_one_right (mul_nonneg hu rr) ne
  rw [expense,ite_eq_left hi,← show E.forbidden x i - 1 + z = deficit E x i z by
    rw [forbidden_eq x z h]; ring]
  linarith only [hf,rr',mul_le_mul_of_nonneg_right hr nn]

theorem cost_off {u z : ℝ} (hx : x ∈ subtourLP n) (hi : i ∉ C.active)
    (hz : z ≤ (Column.f:ℝ)+0.0044) (hu : 0 ≤ u)
    (hf : d (C.fixed i) ≤ u*(1+Bands.ratio))
    (hr : d (C.pair i) ≤ u*(1+Bands.ratio))
    (bad : E.forbidden x i ≤ 0.063) :
    C.expense x d i + u*max 0.073 Bands.ratio ≤ u*(2-z) := by
  have nn : 0 ≤ E.forbidden x i := sum_nonneg fun _ _ => hx.1 _
  have hn : 0 ≤ 1+Bands.ratio := by
    norm_num [Bands.ratio,Column.ds,Column.rho,Column.u]
  have he := mul_le_mul hr bad nn (mul_nonneg hu hn)
  have t : (1+Bands.ratio)*1.063 + max 0.073 Bands.ratio ≤ 2-z := by
    have test : (1+Bands.ratio)*1.063 + max 0.073 Bands.ratio ≤ 2-((Column.f:ℝ)+0.0044) := by
      norm_num [Bands.ratio,Column.ds,Column.rho,Column.u,Column.f,max_def]
    exact test.trans (sub_le_sub_left hz _)
  rw [expense,ite_eq_right hi,C.off i hi]
  linarith only [he,hf,mul_le_mul_of_nonneg_left t hu]

theorem save (hx : x ∈ subtourLP n) {t : Terms k} (h : C.Limits x d t i) :
    C.expense x d i + t.gain i ≤ C.reference d t i := by
  unfold reference Terms.gain
  by_cases hi : i ∈ C.active
  · obtain ⟨hs,hd,f,r,hr,hf,he,hl⟩ := h.on hi
    have hh := C.cost_active hx hi hs hf he h.pos hr h.low hd
    rw [ite_eq_left hi]
    linarith only [hh,mul_le_mul_of_nonneg_left hl h.pos]
  obtain ⟨hf,hr,hb⟩ := h.off hi
  have hh := C.cost_off hx hi h.high h.pos hf hr hb
  rw [ite_eq_right hi]
  have cap := (sub_le_self _ h.nonneg).trans (h.band.trans (le_max_right (0.073:ℝ) _))
  linarith only [hh,h.price,mul_le_mul_of_nonneg_left cap h.pos]

def benchmark (x d : Vec n) (t : Terms k) :=
    cost d C.remainder -
      (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) +
        ∑ i, C.reference d t i

end ConnectorsE

/-- A family of plans with earlier-aware connectors and choice-independent pairs. -/
structure FamilyE (n m k : ℕ) where
  plan : (Fin k → Action) → Plan n m
  tests : ∀ a, Attachments (plan a) k
  orders : ∀ a, ConnectorsE (tests a)
  U : Fin k → Finset (Fin n)
  V : Fin k → Finset (Fin n)
  pairOf : Fin k → Label n
  pair_eq : ∀ a i, (orders a).pair i = pairOf i
  active : ∀ a i, i ∈ (orders a).active ↔ a i = .on
  sides : ∀ a i, (tests a).U i = if a i = .offRight then V i else U i

namespace FamilyE
variable (F : FamilyE n m k)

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
def outside (a : Fin k → Action) (i : Fin k) :=
  (F.orders a).start + copies (univ.erase i) (F.orders a).fixed + copies univ (F.KC a)

/-- The earlier active pairs crossing a set. -/
def earlierCount (a : Fin k → Action) (i : Fin k) (X : Finset (Fin n)) : ℕ :=
  (univ.filter fun j => j < i ∧ a j = .on ∧ F.pairOf j ∈ cutEdges X).card

/-- The forward decision: earlier edges, including the earlier active pairs. -/
def visible (a : Fin k → Action) (i : Fin k) :=
  choice (crossings (F.U i) (F.outside a i) + F.earlierCount a i (F.U i))
    (crossings (F.V i) (F.outside a i) + F.earlierCount a i (F.V i))

def Causal : Prop :=
  ∀ a b i, (∀ j, j < i → a j = b j) → F.visible a i = F.visible b i

def OwnFixed : Prop :=
  ∀ a i, (F.orders a).fixed i ∉ cutEdges ((F.tests a).U i)

theorem exterior_split (a : Fin k → Action) (i : Fin k) :
    (F.orders a).exterior (F.KC a) = F.outside a i + {(F.orders a).fixed i} := by
  unfold outside ConnectorsE.exterior
  have hc : copies (univ : Finset (Fin k)) (F.orders a).fixed =
      (F.orders a).fixed i ::ₘ copies (univ.erase i) (F.orders a).fixed := by
    unfold copies
    conv_lhs => rw [← insert_erase (mem_univ i)]
    rw [insert_val_of_notMem (notMem_erase i univ),Multiset.map_cons]
  rw [hc,← Multiset.singleton_add]
  abel

theorem earlier_eq (a : Fin k → Action) (i : Fin k) :
    (F.orders a).earlier i = F.earlierCount a i ((F.tests a).U i) := by
  unfold ConnectorsE.earlier earlierCount
  congr 1
  ext j
  simp only [mem_filter,mem_univ,true_and,F.active a j,F.pair_eq a j]
  tauto

theorem commit (h : F.Causal) (own : F.OwnFixed) :
    ∃ a, (F.orders a).decisions (F.KC a) := by
  obtain ⟨a,ha⟩ := forward F.visible h
  refine ⟨a,?_⟩
  intro i
  have hh := ha i
  have cnt : crossings ((F.tests a).U i) ((F.orders a).exterior (F.KC a)) =
      crossings ((F.tests a).U i) (F.outside a i) := by
    rw [F.exterior_split a i,Connectors.Family.crossings_add,
      Connectors.Family.crossings_single (own a i),add_zero]
  rw [cnt,F.earlier_eq a i,F.sides a i]
  simp only [F.active]
  unfold visible choice at hh
  by_cases l : Even (crossings (F.U i) (F.outside a i) + F.earlierCount a i (F.U i))
  · by_cases r : Even (crossings (F.V i) (F.outside a i) + F.earlierCount a i (F.V i))
    · simp [l,r] at hh
      simp [hh,l]
    simp [l,r] at hh
    simpa [hh] using Nat.not_even_iff_odd.mp r
  simp [l] at hh
  simpa [hh] using Nat.not_even_iff_odd.mp l

theorem tour (h : F.Causal) (own : F.OwnFixed) (hn : 3 ≤ n) (hc : IsMetric c)
    (hx : x ∈ subtourLP n) (d : Vec n) (hd : ∀ e, c e ≤ d e) :
    ∃ a, let P := F.plan a
      let C := F.orders a
      TourAt c (cost d C.remainder + lpCost c x / 2 -
        (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) +
        ∑ i, C.expense x d i) := by
  obtain ⟨a,ha⟩ := F.commit h own
  exact ⟨a,(F.orders a).tour hn hc hx d hd (F.KC_swapped a) (F.KC_odd a) ha⟩

theorem gain_tour (h : F.Causal) (own : F.OwnFixed)
    (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, c e ≤ d e) (t : Terms k)
    (g : ∀ a i, (F.orders a).Limits x d t i) :
    ∃ a, TourAt c ((F.orders a).benchmark x d t + lpCost c x / 2 - ∑ i, t.gain i) := by
  obtain ⟨a,v,w,hw,ht⟩ := F.tour h own hn hc hx d hd
  refine ⟨a,v,w,hw,ht.trans ?_⟩
  have hh := sum_le_sum (s:=univ) fun i _ => (F.orders a).save hx (g a i)
  rw [sum_add_distrib] at hh
  unfold ConnectorsE.benchmark
  linarith only [hh]

/-- `stable` from fixed ties, as `Family.stableC`. -/
theorem stable (a b : Fin k → Action) (X : Finset (Fin n)) (t : Fin m)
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
      · unfold KC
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
    rw [ite_eq_right za,ite_eq_right zb]

/-- **The class argument for earlier-aware connectors**, with the hypotheses of
`causalC_of_product`. The earlier active pairs agree because the earlier choices do. -/
theorem causal_of_product (B : Edges n) (Δ : Fin k → Action → Edges n)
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
    F.Causal := by
  intro a b i hab
  have key : ∀ (a : Fin k → Action) X, (crossings X (F.outside a i) : ℤ) =
      crossings X B + (∑ l, (crossings X (Δ l (a l)) : ℤ)) + crossings X (copies univ (F.KC a)) -
        (if fixedOf i (a i) ∈ cutEdges X then 1 else 0) := by
    intro a X
    have h1 := F.exterior_split a i
    have h2 : (F.orders a).exterior (F.KC a) = B + (∑ l, Δ l (a l)) + copies univ (F.KC a) := by
      unfold ConnectorsE.exterior
      rw [hform a]
    rw [h2] at h1
    have h3 := congrArg (crossings X) h1
    simp only [Connectors.Family.crossings_add,Connectors.Family.crossings_single_ite,
      Connectors.Family.crossings_sum] at h3
    rw [hfix a i] at h3
    split_ifs at h3 ⊢ <;> linarith
  have comp : ∀ X, (X = F.U i ∨ X = F.V i) →
      crossings X (F.outside a i) = crossings X (F.outside b i) := by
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
    have : (crossings X (F.outside a i) : ℤ) = crossings X (F.outside b i) := by
      rw [ka,kb,before,after,hK]
      linarith
    exact_mod_cast this
  have ec : ∀ X, F.earlierCount a i X = F.earlierCount b i X := by
    intro X
    unfold earlierCount
    congr 1
    ext j
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨hj,ha,hc⟩
      exact ⟨hj,(hab j hj) ▸ ha,hc⟩
    · rintro ⟨hj,hb,hc⟩
      exact ⟨hj,(hab j hj).symm ▸ hb,hc⟩
  unfold visible
  rw [comp _ (.inl rfl),comp _ (.inr rfl),ec,ec]

end FamilyE
end Reservations.Incidence.Plan.Attachments

namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing Column Bands Bands.Schedules
open Incidence Incidence.Plan Incidence.Plan.Attachments Attachments.Connectors
set_option maxHeartbeats 2000000
variable {n m k : ℕ} {c x d' : Vec n}

/-- A connector plan with earlier-aware decisions. -/
structure ConnectorPlanE (x d' : Vec n) (m k : ℕ) where
  orders : FamilyE n m k
  past : orders.Causal
  own : orders.OwnFixed
  t : Terms k
  valid : ∀ a i, (orders.orders a).Limits x d' t i

namespace ConnectorPlanE
variable (B : ConnectorPlanE x d' m k)

def gain := ∑ i, B.t.gain i

def bounded (b : ℝ) := ∀ a, (B.orders.orders a).benchmark x d' B.t ≤ b

theorem tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) (unit : lpCost c x = 1)
    (hd : ∀ e, c e ≤ d' e) {b : ℝ} (h : B.bounded b) :
    TourAt c (b + 1/2 - B.gain) := by
  obtain ⟨a,ha⟩ := B.orders.gain_tour B.past B.own hn hc hx d' hd B.t B.valid
  rw [unit] at ha
  exact ha.mono (sub_le_sub (add_le_add (h a) le_rfl) le_rfl)

end ConnectorPlanE
end Reservations.Grid

namespace Reservations.Directed
open Funded Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x d' : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
variable {L : D.Schedules hx} {T K₀ : Finset (Label (n+1))}

theorem connectorE_credit (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (W : Realized L T) (hd : ∀ e, c e ≤ d' e) {m k : ℕ}
    (B : ConnectorPlanE x d' m k) {b : ℝ} (hb : B.bounded b) :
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
