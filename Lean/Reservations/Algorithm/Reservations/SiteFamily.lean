import Reservations.SiteOrder
import Reservations.SiteConnector

/-!
# The connector family of several realized sites

`SiteConnector` handles one connector site. Here `k` sites of a plan `P` are connectors at
once, ordered by decreasing index of their removal (`site` strictly antitone), so that a
connector of a higher region, or an earlier removal of the same region, is decided first.
The other removals of `P` form the ordinary list (`ord`, increasing).

For a choice vector `a`, the product plan has base graph

  `base + ∑ l, Δ l (a l) + (active pairs) + (reserved links)`,

where `base` is `P.G` without the displaced edges of all sites, and site `l` contributes
`Δ l s`: its kept link, plus its displaced edge when it is off. Its reserved link is the
anchor link when on, and the pair `P.a (site l)` otherwise.

`SiteData` holds the sites and their links; `SiteValid` holds the facts that make every
product plan a plan with interleaving-free attachments (the analogues of
`SiteConnector.onPreserves`, `onFull`, `onLoop`, `joined`) and the separation facts.
From these:

* `SiteValid.family`, with `family_own` (`OwnFixed`);
* `family_causalC`: the class argument (`causalC_of_product`) with
  - `later`: the labels of a later site cross no member of an earlier one,
  - `own`: the displaced edge misses the site's own members (`farU`, `farW`),
  - `stable`: by fixed ties (`stableC`), from the links of removals below the site
    (`below`) and the locality of every site label (`local`);
* `connectorPlan` and `tour`: the tour bound through `Grid.ConnectorPlanC`.

`SiteValid.ofRealized` derives `later`, `laterPair`, `below` and `local` for the realized
plan of a `Realized` list from `site_labels_separated`, `labels_below`, `crossing_index` and
`member_to_principal`, given that the displaced edges join pieces live at their site.
The field `earlierPair` (the pair of an earlier connector misses the members of a later one)
is what `Connectors.unique` needs; it is not implied by the region structure when a lower
site lies inside a member of a higher one.
-/
noncomputable section
namespace Reservations.Incidence.Plan
open Finset TSPGap RecursiveTSP.Pricing Attachments Attachments.Connectors
set_option maxHeartbeats 4000000
variable {n M m k : ℕ}

/-- The plan with base `N` and the ordinary removals `ord` of `P`. -/
def restrictTo (P : Plan n M) (ord : Fin m → Fin M) (mono : StrictMono ord) (N : Edges n)
    (h : ∀ i : Fin m, Preserves (before P.G P.a P.b (ord i))
      (before N (fun i => P.a (ord i)) (fun i => P.b (ord i)) i))
    (hc : Preserves (P.G + copies univ P.a + copies univ P.b)
      (N + copies univ (fun i => P.a (ord i)) + copies univ (fun i => P.b (ord i))))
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
  parts := fun i => ⟨(h i).joined (P.parts _).1,(h i).joined (P.parts _).2.1,
    (h i).joined (P.parts _).2.2⟩
  loopless := hl
  connected := hc.connected P.connected

/-- The sites, the ordinary list and the links of a family of `k` connectors. -/
structure SiteData (P : Plan n M) (m k : ℕ) where
  site : Fin k → Fin M
  anti : StrictAnti site
  ord : Fin m → Fin M
  mono : StrictMono ord
  apart : ∀ j l, ord j ≠ site l
  /-- the displaced edge of each site -/
  e : Fin k → Label n
  /-- the partner's anchor link, kept when on -/
  keepOn : Fin k → Label n
  /-- the tested member's anchor link, reserved when on -/
  reserveOn : Fin k → Label n
  A : Fin k → Action → Finset (Fin n)
  B : Fin k → Action → Finset (Fin n)
  S : Fin k → Action → Finset (Label n)
  /-- `P.G` without the displaced edges -/
  base : Edges n
  split : P.G = base + copies univ e
  keepOn_link : ∀ l, Links (P.W (site l)) (P.C (site l)) (keepOn l)
  linkOn : ∀ l, Links (A l .on) (B l .on) (reserveOn l)
  linkLeft : ∀ l, Links (A l .offLeft) (B l .offLeft) (P.a (site l))
  linkRight : ∀ l, Links (A l .offRight) (B l .offRight) (P.a (site l))
  allow : ∀ l s f, f ∈ S l s → Links (A l s) (B l s) f

/-- The active connectors of a choice vector. -/
def activeOf (a : Fin k → Action) : Finset (Fin k) := univ.filter fun l => a l = .on

namespace SiteData
variable {P : Plan n M} (D : SiteData P m k)

/-- The displaced edge returns when the connector is off. -/
def offE (l : Fin k) : Action → Edges n
  | .on => 0
  | _ => {D.e l}

/-- The kept link of site `l` under each choice. -/
def fixedOf (l : Fin k) : Action → Label n
  | .on => D.keepOn l
  | .offLeft => P.b (D.site l)
  | .offRight => P.alt (D.site l)

/-- The choice-dependent part of the exterior at site `l`. -/
def Δ (l : Fin k) (s : Action) : Edges n := D.offE l s + {D.fixedOf l s}

def reserved (l : Fin k) : Action → Label n
  | .on => D.reserveOn l
  | _ => P.a (D.site l)

def tested (l : Fin k) : Action → Finset (Fin n)
  | .offRight => P.W (D.site l)
  | _ => P.U (D.site l)

def pair (l : Fin k) : Label n := P.a (D.site l)

def start (a : Fin k → Action) : Edges n := D.base + ∑ l, D.offE l (a l)

def core (a : Fin k → Action) : Edges n :=
  D.start a + copies univ (fun l => D.fixedOf l (a l)) + copies (activeOf a) D.pair

def graph (a : Fin k → Action) : Edges n :=
  D.core a + copies univ (fun l => D.reserved l (a l))

theorem copies_eq_sum {ι : Type*} (s : Finset ι) (f : ι → Label n) :
    copies s f = ∑ l ∈ s, ({f l} : Edges n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [copies]
  | insert j s hj ih =>
    rw [sum_insert hj,← ih]
    simp only [copies,insert_val_of_notMem hj,Multiset.map_cons,Multiset.singleton_add]

theorem form (a : Fin k → Action) :
    D.start a + copies univ (fun l => D.fixedOf l (a l)) = D.base + ∑ l, D.Δ l (a l) := by
  simp only [start,Δ,sum_add_distrib,copies_eq_sum]
  abel

/-- The ordinary removals below a site form an initial segment of the ordinary list. -/
def threshold (i : Fin k) : ℕ := (univ.filter fun j : Fin m => D.ord j < D.site i).card

theorem below_iff (i : Fin k) (j : Fin m) : D.ord j < D.site i ↔ j.val < D.threshold i := by
  constructor
  · intro h
    have sub : (univ.filter fun j' : Fin m => j' ≤ j) ⊆
        univ.filter fun j' : Fin m => D.ord j' < D.site i := by
      intro j' hj'
      have hle := (mem_filter.mp hj').2
      exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (D.mono.monotone hle) h⟩
    have card : (univ.filter fun j' : Fin m => j' ≤ j).card = j.val + 1 := by
      have : (univ.filter fun j' : Fin m => j' ≤ j) = Iic j := by ext; simp
      rw [this,Fin.card_Iic]
    have := card_le_card sub
    unfold threshold
    omega
  · intro h
    by_contra hn
    have sub : (univ.filter fun j' : Fin m => D.ord j' < D.site i) ⊆
        univ.filter fun j' : Fin m => j' < j := by
      intro j' hj'
      have hlt := (mem_filter.mp hj').2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra hge
      exact hn (lt_of_le_of_lt (D.mono.monotone (le_of_not_gt hge)) hlt)
    have card : (univ.filter fun j' : Fin m => j' < j).card = j.val := by
      have : (univ.filter fun j' : Fin m => j' < j) = Iio j := by ext; simp
      rw [this,Fin.card_Iio]
    have := card_le_card sub
    unfold threshold at h
    omega

end SiteData

/-- The facts that make every product plan valid, and the separation of the sites. -/
structure SiteValid {P : Plan n M} (D : SiteData P m k) where
  pres : ∀ a i, Preserves (before P.G P.a P.b (D.ord i))
    (before (D.graph a) (fun i => P.a (D.ord i)) (fun i => P.b (D.ord i)) i)
  full : ∀ a, Preserves (P.G + copies univ P.a + copies univ P.b)
    (D.graph a + copies univ (fun i => P.a (D.ord i)) + copies univ (fun i => P.b (D.ord i)))
  loop : ∀ a, ∀ f ∈ D.graph a, ¬f.IsDiag
  joined : ∀ a l, Joined (D.core a + copies (Iio l) (fun l => D.reserved l (a l))) (D.A l (a l)) ∧
    Joined (D.core a + copies (Iio l) (fun l => D.reserved l (a l))) (D.B l (a l))
  farU : ∀ l, D.e l ∉ cutEdges (P.U (D.site l))
  farW : ∀ l, D.e l ∉ cutEdges (P.W (D.site l))
  /-- the labels of a later site cross no member of an earlier one -/
  later : ∀ i l, i < l → ∀ X, (X = P.U (D.site i) ∨ X = P.W (D.site i)) →
    D.e l ∉ cutEdges X ∧ D.keepOn l ∉ cutEdges X ∧ P.b (D.site l) ∉ cutEdges X ∧
      P.alt (D.site l) ∉ cutEdges X ∧ P.a (D.site l) ∉ cutEdges X
  /-- the pair of an earlier connector misses the members of a later one -/
  earlierPair : ∀ i l, l < i → P.a (D.site l) ∉ cutEdges (P.U (D.site i)) ∧
    P.a (D.site l) ∉ cutEdges (P.W (D.site i))
  /-- the links of the removals below a site cross none of its members -/
  below : ∀ o i, o < D.site i → ∀ X, (X = P.U (D.site i) ∨ X = P.W (D.site i)) →
    P.a o ∉ cutEdges X ∧ P.b o ∉ cutEdges X
  /-- every label of a site crosses only members of removals with no larger index -/
  locality : ∀ l o, ∀ f, (f = D.e l ∨ f = D.keepOn l ∨ f = P.b (D.site l) ∨
    f = P.alt (D.site l) ∨ f = P.a (D.site l)) → f ∈ cutEdges (P.U o) → o ≤ D.site l

namespace SiteValid
variable {P : Plan n M} {D : SiteData P m k} (V : SiteValid D)

def plan (a : Fin k → Action) : Plan n m :=
  P.restrictTo D.ord D.mono (D.graph a) (V.pres a) (V.full a) (V.loop a)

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

theorem pair_cross_W (j : Fin M) : P.a j ∈ cutEdges (P.W j) := by
  obtain ⟨u,hu,w,hw,h⟩ := P.pair j
  have hu' : u ∉ P.W j := fun h' => disjoint_left.mp (P.uv j) hu h'
  rw [h]
  exact mem_cutEdges_pair.mpr (.inr ⟨hw,hu'⟩)

def orders (a : Fin k → Action) : Connectors (V.tests a) where
  active := activeOf a
  start := D.start a
  pair := D.pair
  fixed := fun l => D.fixedOf l (a l)
  base := rfl
  unique := fun i l hl => by
    have hon : a l = .on := (mem_filter.mp hl).2
    constructor
    · intro hc
      by_contra hne
      rcases lt_or_gt_of_ne hne with h|h
      · have hm := V.earlierPair i l h
        change P.a (D.site l) ∈ cutEdges (D.tested i (a i)) at hc
        cases hi : a i <;> simp [hi,SiteData.tested] at hc
        · exact hm.1 hc
        · exact hm.1 hc
        · exact hm.2 hc
      · have hm := V.later i l h
        change P.a (D.site l) ∈ cutEdges (D.tested i (a i)) at hc
        cases hi : a i <;> simp [hi,SiteData.tested] at hc
        · exact (hm _ (.inl rfl)).2.2.2.2 hc
        · exact (hm _ (.inl rfl)).2.2.2.2 hc
        · exact (hm _ (.inr rfl)).2.2.2.2 hc
    · rintro rfl
      change P.a (D.site l) ∈ cutEdges (D.tested l (a l))
      rw [hon]
      exact P.across _
  off := fun i hi => by
    have hne : a i ≠ .on := fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    change D.reserved i (a i) = P.a (D.site i)
    cases h : a i
    · exact absurd h hne
    · rfl
    · rfl

/-- The family of product plans. -/
def family : Connectors.Family n m k where
  plan := V.plan
  tests := V.tests
  orders := V.orders
  U := fun l => P.U (D.site l)
  V := fun l => P.W (D.site l)
  active := fun a i => by
    change i ∈ activeOf a ↔ _
    simp [activeOf]
  sides := fun a i => by
    change D.tested i (a i) = _
    cases a i <;> rfl

theorem keepOn_misses (l : Fin k) : D.keepOn l ∉ cutEdges (P.U (D.site l)) := by
  obtain ⟨w,hw,c,hc,h⟩ := D.keepOn_link l
  have hw' : w ∉ P.U (D.site l) := fun h' => disjoint_left.mp (P.uv _) h' hw
  have hc' : c ∉ P.U (D.site l) := fun h' => disjoint_left.mp (P.uc _) h' hc
  rw [h]
  simp only [mem_cutEdges_iff'',Sym2.eq_iff]
  aesop

theorem alt_misses (j : Fin M) : P.alt j ∉ cutEdges (P.W j) := by
  obtain ⟨u,hu,c,hc,h⟩ := P.allowed j _ (P.cheap j)
  have hu' : u ∉ P.W j := fun h' => disjoint_left.mp (P.uv j) hu h'
  have hc' : c ∉ P.W j := fun h' => disjoint_left.mp (P.wc j) h' hc
  rw [h]
  simp only [mem_cutEdges_iff'',Sym2.eq_iff]
  aesop

theorem family_own : V.family.OwnFixed := by
  intro a i
  change D.fixedOf i (a i) ∉ cutEdges (D.tested i (a i))
  cases a i
  · exact keepOn_misses i
  · exact P.away _
  · exact alt_misses _

theorem crossings_zero {X : Finset (Fin n)} {N : Edges n} (h : ∀ f ∈ N, f ∉ cutEdges X) :
    crossings X N = 0 := by
  unfold crossings
  rw [Multiset.card_eq_zero,Multiset.filter_eq_nil]
  exact h

/-- The choice-dependent labels of a site lie among its five labels. -/
theorem mem_Δ {l : Fin k} {s : Action} {f : Label n} (hf : f ∈ D.Δ l s) :
    f = D.e l ∨ f = D.keepOn l ∨ f = P.b (D.site l) ∨ f = P.alt (D.site l) ∨
      f = P.a (D.site l) := by
  unfold SiteData.Δ at hf
  rcases Multiset.mem_add.mp hf with h|h
  · cases s <;> simp [SiteData.offE] at h <;> exact .inl h
  · rw [Multiset.mem_singleton] at h
    cases s <;> simp [SiteData.fixedOf] at h <;> simp [h]

include V in
theorem later_zero {i l : Fin k} (h : i < l) (s : Action) {X : Finset (Fin n)}
    (hX : X = P.U (D.site i) ∨ X = P.W (D.site i)) : crossings X (D.Δ l s) = 0 := by
  apply crossings_zero
  intro f hf
  obtain ⟨h1,h2,h3,h4,h5⟩ := V.later i l h X hX
  rcases mem_Δ hf with rfl|rfl|rfl|rfl|rfl <;> assumption

include V in
theorem own_zero (i : Fin k) (s : Action) {X : Finset (Fin n)}
    (hX : X = P.U (D.site i) ∨ X = P.W (D.site i)) :
    (crossings X (D.Δ i s) : ℤ) - (if D.fixedOf i s ∈ cutEdges X then 1 else 0) = 0 := by
  have he : D.e i ∉ cutEdges X := by
    rcases hX with rfl|rfl
    · exact V.farU i
    · exact V.farW i
  have h0 : crossings X (D.offE i s) = 0 := by
    apply crossings_zero
    intro f hf
    cases s <;> simp [SiteData.offE] at hf
    all_goals (rw [hf]; exact he)
  unfold SiteData.Δ
  rw [Connectors.Family.crossings_add,h0,Connectors.Family.crossings_single_ite]
  split_ifs <;> simp

/-- The core of each product plan, site by site. -/
def Γ (l : Fin k) (s : Action) : Edges n :=
  D.Δ l s + (if s = .on then {D.pair l} else 0)

theorem core_eq (a : Fin k → Action) : D.core a = D.base + ∑ l, Γ (D := D) l (a l) := by
  have hp : copies (activeOf a) D.pair = ∑ l, (if a l = .on then {D.pair l} else 0 : Edges n) := by
    rw [SiteData.copies_eq_sum,activeOf,sum_filter]
  simp only [SiteData.core,D.form,hp,Γ,sum_add_distrib]
  abel

include V in
/-- Labels of a connector decided at or after `i` cross no ordinary test above site `i`. -/
theorem Γ_zero {i l : Fin k} (hil : i ≤ l) (s : Action) {j : Fin m}
    (hj : D.site i < D.ord j) : crossings (P.U (D.ord j)) (Γ (D := D) l s) = 0 := by
  apply crossings_zero
  intro f hf hc
  have hsl : D.site l ≤ D.site i := D.anti.antitone hil
  have key : f = D.e l ∨ f = D.keepOn l ∨ f = P.b (D.site l) ∨ f = P.alt (D.site l) ∨
      f = P.a (D.site l) := by
    unfold Γ at hf
    rcases Multiset.mem_add.mp hf with h|h
    · exact mem_Δ h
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
    rw [core_eq a,core_eq b,Connectors.Family.crossings_add,Connectors.Family.crossings_add,
      Connectors.Family.crossings_sum,
      Connectors.Family.crossings_sum]
    congr 2
    refine sum_congr rfl fun l _ => ?_
    rcases lt_or_ge l i with h|h
    · rw [hab l h]
    · rw [V.Γ_zero h (a l) hgt,V.Γ_zero h (b l) hgt]
  by_cases hex : ∃ j : Fin m, D.threshold i ≤ j.val
  · obtain ⟨j0,hj0⟩ := hex
    let t : Fin m := ⟨D.threshold i,lt_of_le_of_lt hj0 j0.2⟩
    exact V.family.stableC a b X t rfl rfl rfl
      (fun j hj => low j hj) (fun j hj => par j hj)
  · push Not at hex
    have za : ∀ j, V.family.KC a j ∉ cutEdges X := by
      intro j
      rcases causalPairs_mem (V.family.tests a).core (V.family.plan a).a (V.family.plan a).b
        (V.family.plan a).U j with h|h
      · unfold Connectors.Family.KC
        rw [h]
        exact (low j (hex j)).1
      · unfold Connectors.Family.KC
        rw [h]
        exact (low j (hex j)).2
    have zb : ∀ j, V.family.KC b j ∉ cutEdges X := by
      intro j
      rcases causalPairs_mem (V.family.tests b).core (V.family.plan b).a (V.family.plan b).b
        (V.family.plan b).U j with h|h
      · unfold Connectors.Family.KC
        rw [h]
        exact (low j (hex j)).1
      · unfold Connectors.Family.KC
        rw [h]
        exact (low j (hex j)).2
    rw [crossings_zero (fun f hf => by
        obtain ⟨j,_,rfl⟩ := mem_copies.mp hf
        exact za j),
      crossings_zero (fun f hf => by
        obtain ⟨j,_,rfl⟩ := mem_copies.mp hf
        exact zb j)]

/-- **Causality for `k` realized connectors**, by the class argument. -/
theorem family_causalC : V.family.CausalC := by
  apply V.family.causalC_of_product D.base D.Δ D.fixedOf (fun a => D.form a) (fun a i => rfl)
  · intro i l h s s' X hX
    rw [V.later_zero h s hX,V.later_zero h s' hX]
  · intro i s s' X hX
    rw [V.own_zero i s hX,V.own_zero i s' hX]
  · intro a b i hab X hX
    exact V.stable a b i hab X hX

/-- The connector plan of the `k` sites, for terms satisfying the limits in every plan. -/
def connectorPlan {x d : Vec n} (t : Terms k) (lim : ∀ a i, (V.orders a).Limits x d t i) :
    Grid.ConnectorPlanC x d m k where
  orders := V.family
  past := V.family_causalC
  own := V.family_own
  t := t
  valid := lim

/-- **Tour bound of `k` connectors at realized sites.** -/
theorem tour {c x d : Vec n} (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) (hd : ∀ e, c e ≤ d e) (t : Terms k)
    (lim : ∀ a i, (V.orders a).Limits x d t i) {b : ℝ}
    (hb : ∀ a, (V.orders a).benchmark x d t ≤ b) :
    TourAt c (b + 1/2 - ∑ i, t.gain i) :=
  (V.connectorPlan t lim).tour hn hc hx unit hd hb

end SiteValid
end Reservations.Incidence.Plan

namespace Reservations.Bands.Schedules.Realized
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing Incidence Incidence.Plan
open Attachments.Connectors
variable {n m k : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {Ps : Schedules d hx} {T : Labels n} (Q : Realized Ps T)

/-- A label between two pieces live at the step of removal `l`. -/
def LiveLabel (l : Fin Ps.m) (f : Label n) : Prop :=
  ∃ A B : Piece n, A ∈ (Ps.step l).live ∧ B ∈ (Ps.step l).live ∧ ∃ u ∈ A, ∃ v ∈ B, f = s(u,v)

theorem liveLabel_principal {l : Fin Ps.m} {p : Piece n} (hp : p ∈ (Ps.step l).ends)
    {f : Label n} (hf : Links p (Ps.C l) f) : LiveLabel l f := by
  obtain ⟨u,hu,v,hv,rfl⟩ := hf
  obtain ⟨B,hB,hvB⟩ := mem_biUnion.mp hv
  exact ⟨p,B,Ps.ends_live hp,Ps.C_live hB,u,hu,v,hvB,rfl⟩

theorem U_end (l : Fin Ps.m) : Q.plan.U l ∈ (Ps.step l).ends := by
  rw [Q.left]
  exact mem_insert_self _ _

theorem W_end (l : Fin Ps.m) : Q.plan.W l ∈ (Ps.step l).ends := by
  rw [Q.right]
  exact mem_insert_of_mem (mem_singleton_self _)

/-- The five labels of a realized site are live at its step. -/
theorem site_live (D : SiteData Q.plan m k) (he : ∀ l, LiveLabel (D.site l) (D.e l)) (l : Fin k)
    (f : Label n) (hf : f = D.e l ∨ f = D.keepOn l ∨ f = Q.plan.b (D.site l) ∨
      f = Q.plan.alt (D.site l) ∨ f = Q.plan.a (D.site l)) : LiveLabel (D.site l) f := by
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact he l
  · have hk := D.keepOn_link l
    rw [Q.principal] at hk
    exact liveLabel_principal (Q.W_end _) hk
  · have hb := Q.plan.second (D.site l)
    rw [Q.principal] at hb
    exact liveLabel_principal (Q.W_end _) hb
  · have ha := Q.plan.allowed (D.site l) _ (Q.plan.cheap (D.site l))
    rw [Q.principal] at ha
    exact liveLabel_principal (Q.U_end _) ha
  · obtain ⟨u,hu,v,hv,heq⟩ := Q.plan.pair (D.site l)
    have hU := Q.U_end (D.site l)
    have hW := Q.W_end (D.site l)
    exact ⟨_,_,Ps.ends_live hU,Ps.ends_live hW,u,hu,v,hv,heq⟩

/-- **The separation facts of `k` realized connectors.** With the sites ordered by decreasing
index, the labels of a later site cross no member of an earlier one, the links of the removals
below a site cross none of its members, and every site label crosses only members of
removals with no larger index. The displaced edges are assumed to join live pieces. -/
theorem ofRealized (D : SiteData Q.plan m k) (he : ∀ l, LiveLabel (D.site l) (D.e l))
    (pres : ∀ a i, Preserves (before Q.plan.G Q.plan.a Q.plan.b (D.ord i))
      (before (D.graph a) (fun i => Q.plan.a (D.ord i)) (fun i => Q.plan.b (D.ord i)) i))
    (full : ∀ a, Preserves (Q.plan.G + copies univ Q.plan.a + copies univ Q.plan.b)
      (D.graph a + copies univ (fun i => Q.plan.a (D.ord i)) +
        copies univ (fun i => Q.plan.b (D.ord i))))
    (loop : ∀ a, ∀ f ∈ D.graph a, ¬f.IsDiag)
    (joined : ∀ a l, Joined (D.core a + copies (Iio l) (fun l => D.reserved l (a l)))
      (D.A l (a l)) ∧ Joined (D.core a + copies (Iio l) (fun l => D.reserved l (a l)))
      (D.B l (a l)))
    (farU : ∀ l, D.e l ∉ cutEdges (Q.plan.U (D.site l)))
    (farW : ∀ l, D.e l ∉ cutEdges (Q.plan.W (D.site l)))
    (earlierPair : ∀ i l, l < i → Q.plan.a (D.site l) ∉ cutEdges (Q.plan.U (D.site i)) ∧
      Q.plan.a (D.site l) ∉ cutEdges (Q.plan.W (D.site i))) : SiteValid D where
  pres := pres
  full := full
  loop := loop
  joined := joined
  farU := farU
  farW := farW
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
  earlierPair := earlierPair
  below := by
    intro o i h X hX
    have hXe : X ∈ (Ps.step (D.site i)).ends := by
      rcases hX with rfl|rfl
      · exact Q.U_end _
      · exact Q.W_end _
    obtain ⟨ha,hb,_⟩ := Q.labels_below h hXe
    exact ⟨ha,hb⟩
  locality := by
    intro l o f hf hc
    obtain ⟨A,B,hA,hB,u,hu,v,hv,rfl⟩ := Q.site_live D he l f hf
    exact Ps.crossing_index hA hB hu hv (Q.U_end o) hc

/-- **Tour bound of `k` realized connectors.** -/
theorem connectors_tour (D : SiteData Q.plan m k) (he : ∀ l, LiveLabel (D.site l) (D.e l))
    (pres : ∀ a i, Preserves (before Q.plan.G Q.plan.a Q.plan.b (D.ord i))
      (before (D.graph a) (fun i => Q.plan.a (D.ord i)) (fun i => Q.plan.b (D.ord i)) i))
    (full : ∀ a, Preserves (Q.plan.G + copies univ Q.plan.a + copies univ Q.plan.b)
      (D.graph a + copies univ (fun i => Q.plan.a (D.ord i)) +
        copies univ (fun i => Q.plan.b (D.ord i))))
    (loop : ∀ a, ∀ f ∈ D.graph a, ¬f.IsDiag)
    (joined : ∀ a l, Joined (D.core a + copies (Iio l) (fun l => D.reserved l (a l)))
      (D.A l (a l)) ∧ Joined (D.core a + copies (Iio l) (fun l => D.reserved l (a l)))
      (D.B l (a l)))
    (farU : ∀ l, D.e l ∉ cutEdges (Q.plan.U (D.site l)))
    (farW : ∀ l, D.e l ∉ cutEdges (Q.plan.W (D.site l)))
    (earlierPair : ∀ i l, l < i → Q.plan.a (D.site l) ∉ cutEdges (Q.plan.U (D.site i)) ∧
      Q.plan.a (D.site l) ∉ cutEdges (Q.plan.W (D.site i)))
    {d' : Vec n} (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1) (hd : ∀ e, c e ≤ d' e)
    (t : Terms k)
    (lim : ∀ a i, ((Q.ofRealized D he pres full loop joined farU farW earlierPair).orders a).Limits
      x d' t i) {b : ℝ}
    (hb : ∀ a, ((Q.ofRealized D he pres full loop joined farU farW earlierPair).orders a).benchmark
      x d' t ≤ b) :
    TourAt c (b + 1/2 - ∑ i, t.gain i) :=
  (Q.ofRealized D he pres full loop joined farU farW earlierPair).tour hn hc hx unit hd t lim hb

end Reservations.Bands.Schedules.Realized
