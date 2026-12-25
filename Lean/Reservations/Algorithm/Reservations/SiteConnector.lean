import Reservations.SitePlans

/-!
# The connector at a realized site

`SiteConnector P j` is the connector of Draft §12.5 at removal `j` of a plan `P`, for
instance the realized full list `W.plan`. Compared with `OneConnector`, everything the plan
already carries is derived instead of assumed:

* the base plans have the ordinary list of `P` without `j` (`siteRewire`);
* the kept pair is the mate link `a j`, which crosses the first member (`pair_cross`);
* when off on the first side the kept link is the second link `b j`, and the plan is
  `siteLeft`, valid with no hypothesis; `b j` misses the tested member (`own_left`);
* when off on the second side the kept link is the repair `alt j`, and the plan is
  `siteRight`, valid with no hypothesis; `alt j` misses the tested member (`own_right`);
* the active plan's kept anchor link misses the tested member as soon as it runs from the
  partner to the principal component (`keepOn_misses`).

The remaining fields are the paper's claims that the realized data does not carry:

* `keepOn`, `reserveOn`, `e` and the preservation of every before-graph by the active graph:
  anchors and the displaced edge (Draft lines 5226–5285);
* `joined`: the endpoint sets of the reserved edge are joined in the core of each plan.
  `Attachments` requires this without ordinary links, while the realized data only gives
  the members joined at the time of `j` (`Plan.parts j`), with earlier ordinary links;
* `farU`, `farW`, `ordinary`: the displaced edge and the ordinary pair links miss the two
  members, so that the visible counts do not depend on the choice. With several
  connectors this is replaced by the class argument (Draft lines 5348–5363).
-/
noncomputable section
namespace Reservations.Incidence.Plan
open Finset TSPGap RecursiveTSP.Pricing Attachments Attachments.Connectors
set_option maxHeartbeats 2000000
variable {n m : ℕ}

/-- The local facts of a connector at removal `j` of `P` that the plan does not carry. -/
structure SiteConnector (P : Plan n (m+1)) (j : Fin (m+1)) where
  /-- the displaced edge -/
  e : Label n
  /-- the partner's anchor link, kept when on -/
  keepOn : Label n
  /-- the tested member's anchor link, reserved when on -/
  reserveOn : Label n
  /-- endpoint sets and allowed labels of the reserved edge in each plan -/
  A : Action → Finset (Fin n)
  B : Action → Finset (Fin n)
  S : Action → Finset (Label n)
  keepOn_link : Links (P.W j) (P.C j) keepOn
  onPreserves : ∀ i : Fin m, Preserves (before P.G P.a P.b (j.succAbove i))
    (before (P.G.erase e + {keepOn} + {P.a j} + {reserveOn}) (fun i => P.a (j.succAbove i))
      (fun i => P.b (j.succAbove i)) i)
  onFull : Preserves (P.G + copies univ P.a + copies univ P.b)
    (P.G.erase e + {keepOn} + {P.a j} + {reserveOn} + copies univ (fun i => P.a (j.succAbove i)) +
      copies univ (fun i => P.b (j.succAbove i)))
  onLoop : ∀ f ∈ P.G.erase e + {keepOn} + {P.a j} + {reserveOn}, ¬f.IsDiag
  joinedOn : Joined (P.G.erase e + {keepOn} + {P.a j}) (A .on) ∧
    Joined (P.G.erase e + {keepOn} + {P.a j}) (B .on)
  joinedLeft : Joined (P.G + {P.b j}) (A .offLeft) ∧ Joined (P.G + {P.b j}) (B .offLeft)
  joinedRight : Joined (P.G + {P.alt j}) (A .offRight) ∧ Joined (P.G + {P.alt j}) (B .offRight)
  linkOn : Links (A .on) (B .on) reserveOn
  linkLeft : Links (A .offLeft) (B .offLeft) (P.a j)
  linkRight : Links (A .offRight) (B .offRight) (P.a j)
  allow : ∀ s f, f ∈ S s → Links (A s) (B s) f
  mem : e ∈ P.G
  farU : e ∉ cutEdges (P.U j)
  farW : e ∉ cutEdges (P.W j)
  ordinary : ∀ i : Fin m, P.a (j.succAbove i) ∉ cutEdges (P.U j) ∧
    P.a (j.succAbove i) ∉ cutEdges (P.W j) ∧ P.b (j.succAbove i) ∉ cutEdges (P.U j) ∧
    P.b (j.succAbove i) ∉ cutEdges (P.W j)

namespace SiteConnector
variable {P : Plan n (m+1)} {j : Fin (m+1)} (O : SiteConnector P j)

/-- The kept anchor link runs from the partner to the principal component, so it misses the
tested member. -/
theorem keepOn_misses : O.keepOn ∉ cutEdges (P.U j) := by
  obtain ⟨w,hw,c,hc,h⟩ := O.keepOn_link
  have hw' : w ∉ P.U j := fun h' => disjoint_left.mp (P.uv j) h' hw
  have hc' : c ∉ P.U j := fun h' => disjoint_left.mp (P.uc j) h' hc
  rw [h]
  simp only [mem_cutEdges_iff'',Sym2.eq_iff]
  aesop

def plan : Action → Plan n m
  | .on => siteRewire P j (P.G.erase O.e + {O.keepOn} + {P.a j} + {O.reserveOn})
      O.onPreserves O.onFull O.onLoop
  | .offLeft => siteLeft P j
  | .offRight => siteRight P j

def core : Action → Edges n
  | .on => P.G.erase O.e + {O.keepOn} + {P.a j}
  | .offLeft => P.G + {P.b j}
  | .offRight => P.G + {P.alt j}

def reserved : Action → Label n
  | .on => O.reserveOn
  | _ => P.a j

def tested (_ : SiteConnector P j) : Action → Finset (Fin n)
  | .offRight => P.W j
  | _ => P.U j

def start : Action → Edges n
  | .on => P.G.erase O.e
  | _ => P.G

def kept : Action → Label n
  | .on => O.keepOn
  | .offLeft => P.b j
  | .offRight => P.alt j

theorem plan_G (s : Action) : (O.plan s).G = O.core s + {O.reserved s} := by
  cases s <;> rfl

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

def tests (s : Action) : Attachments (O.plan s) 1 where
  core := O.core s
  edge := fun _ => O.reserved s
  U := fun _ => O.tested s
  A := fun _ => O.A s
  B := fun _ => O.B s
  S := fun _ => O.S s
  base := by rw [copies_one,O.plan_G]
  joined := fun i => by
    have h : (Iio i : Finset (Fin 1)) = ∅ := by
      have : i = 0 := Subsingleton.elim _ _
      subst this
      ext l
      simp only [mem_Iio,Finset.notMem_empty,iff_false]
      exact Fin.not_lt_zero l
    rw [h]
    simpa [copies] using O.joined s
  link := fun _ => O.link s
  allow := fun _ f hf => O.allow s f hf

def orders (s : Action) : Connectors (O.tests s) where
  active := if s = .on then univ else ∅
  start := O.start s
  pair := fun _ => P.a j
  fixed := fun _ => O.kept s
  base := by
    change O.core s = _
    cases s <;> simp [core,start,kept,copies]
  unique := fun i l hl => by
    have : l = i := Subsingleton.elim _ _
    subst this
    cases s
    · simpa [tests,tested] using pair_cross P j
    · simp at hl
    · simp at hl
  off := fun i hi => by
    have : i = 0 := Subsingleton.elim _ _
    subst this
    cases s
    · simp at hi
    · rfl
    · rfl

def family : Connectors.Family n m 1 where
  plan := fun a => O.plan (a 0)
  tests := fun a => O.tests (a 0)
  orders := fun a => O.orders (a 0)
  U := fun _ => P.U j
  V := fun _ => P.W j
  active := fun a i => by
    have : i = 0 := Subsingleton.elim _ _
    subst this
    cases a 0 <;> simp [orders]
  sides := fun a i => by
    have : i = 0 := Subsingleton.elim _ _
    subst this
    cases a 0 <;> simp [tests,tested]

theorem visible_counts (a : Fin 1 → Action) (i : Fin 1) {X : Finset (Fin n)}
    (he : O.e ∉ cutEdges X)
    (hk : ∀ l : Fin m, P.a (j.succAbove l) ∉ cutEdges X ∧ P.b (j.succAbove l) ∉ cutEdges X) :
    crossings X (O.family.outsideAt a i) = crossings X P.G := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have hK : ∀ l, O.family.K a l ∉ cutEdges X := by
    intro l
    obtain ⟨R,hs,_⟩ := (choose_pairs (O.family.tests a).core (O.family.plan a).a
      (O.family.plan a).b (O.family.plan a).U (O.family.plan a).across (O.family.plan a).away
      (O.family.plan a).earlier univ).choose_spec
    have ea : (O.family.plan a).a l = P.a (j.succAbove l) := by
      change (O.plan (a 0)).a l = _
      cases a 0 <;> rfl
    have eb : (O.family.plan a).b l = P.b (j.succAbove l) := by
      change (O.plan (a 0)).b l = _
      cases a 0 <;> rfl
    rcases hs l (mem_univ _) with ⟨h,_⟩|⟨h,_⟩
    · unfold Family.K
      rw [h,ea]
      exact (hk l).1
    · unfold Family.K
      rw [h,eb]
      exact (hk l).2
  have he0 : (univ : Finset (Fin 1)).erase 0 = ∅ := by
    ext l
    simp [Subsingleton.elim l 0]
  unfold Family.outsideAt
  rw [he0,Family.crossings_add,Family.crossings_add,OneConnector.crossings_copies_zero _ hK]
  simp only [copies,Finset.empty_val,Multiset.map_zero,add_zero]
  change crossings X (O.start (a 0)) + crossings X 0 = _
  simp only [crossings,Multiset.filter_zero,Multiset.card_zero,add_zero]
  cases a 0
  · exact OneConnector.crossings_erase O.mem he
  · rfl
  · rfl

theorem family_causalAt : O.family.CausalAt := by
  apply Family.causalAt_of_local
  intro a b i _
  have hU : ∀ l : Fin m, P.a (j.succAbove l) ∉ cutEdges (P.U j) ∧
      P.b (j.succAbove l) ∉ cutEdges (P.U j) :=
    fun l => ⟨(O.ordinary l).1,(O.ordinary l).2.2.1⟩
  have hW : ∀ l : Fin m, P.a (j.succAbove l) ∉ cutEdges (P.W j) ∧
      P.b (j.succAbove l) ∉ cutEdges (P.W j) :=
    fun l => ⟨(O.ordinary l).2.1,(O.ordinary l).2.2.2⟩
  change crossings (P.U j) _ = crossings (P.U j) _ ∧ crossings (P.W j) _ = crossings (P.W j) _
  rw [O.visible_counts a i O.farU hU,O.visible_counts b i O.farU hU,
    O.visible_counts a i O.farW hW,O.visible_counts b i O.farW hW]
  exact ⟨rfl,rfl⟩

theorem family_own : O.family.OwnFixed := by
  intro a i
  change O.kept (a 0) ∉ cutEdges (O.tested (a 0))
  cases a 0
  · exact O.keepOn_misses
  · exact own_left P j
  · exact own_right P j

/-- The connector plan at the site, for terms satisfying the limits in each of its plans. -/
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

/-- **Tour bound of the connector at a realized site.** -/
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

end SiteConnector
end Reservations.Incidence.Plan
