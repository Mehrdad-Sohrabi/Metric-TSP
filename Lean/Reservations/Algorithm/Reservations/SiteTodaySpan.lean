import Reservations.SiteTodayOrder
/-!
# Lifting the initial Kruskal forest to the actual city graph (§11)

The forest at a level contains edges of the cheap spoke set. Other
levels and expensive contacts are invisible to its reachability tests.
We read each retained spoke at its actual label, with two joined shores
supplied by the completed tree. The initial through-price reachability
condition then follows from Kruskal.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Spokes.PieceBudget Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 3800000
set_option maxRecDepth 9300
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {K V : Piece n} {h : ℝ} {j : ℤ} {M N : Edges n}
  {A : ∀ j, Board L j} {hh : h ∈ Set.Ioc 0 0.07204}
  {e f : Edge L}

theorem eq_filter (he : e ∈ (A j).P.contacts) :
    filterPrice A j ((A j).label e) = (A j).premium e := by
  have q := (A j).point_spec he
  rw [filterPrice,ite_eq_left (And.intro (d.band_eq.mpr q.2.2.2) (mem_image_of_mem _ he)),
    q.2.2.1,Board.premium,contactPremium,Bands.Schedules.price,
    (A j).level _ ((A j).P.mem_contacts.mp he).1]

def slab (A : ∀ j, Board L j) (h : ℝ) (j : ℤ) (Z : Edges n) := Z.filter fun a =>
  c a < d.s (j+1) ∧ (d.band a < d.s j ∨ L.stage a = 0) ∧
  ∀ K ∈ (A j).pieces (ceiling d j h), a ∉ cutEdges K

structure AvailableLayer (A : ∀ j, Board L j) {h : ℝ} (hh : h ∈ Set.Ioc 0 0.07204)
    (j : ℤ) (N M : Edges n) : Prop where
  groups : ∀ K ∈ (A j).pieces (ceiling d j h), Joined N K
  centres : ∀ i ∈ (A j).P.sites, Joined N ((A j).P.B i)
  spokes : ∀ e ∈ (A j).P.contacts, (A j).premium e < h →
    ((A j).label e ∈ M ↔ e ∈ ((A j).data hh).forest)

theorem linked (hh : h ∈ Set.Ioc 0 0.07204) {S : Finset (Edge L)}
    (sub : S ⊆ (A j).P.contacts)
    (groups : ∀ K ∈ (A j).pieces (ceiling d j h), Joined N K)
    (centres : ∀ i ∈ (A j).P.sites, Joined N ((A j).P.B i))
    (mem : ∀ e ∈ S, (A j).label e ∈ M)
    (he : e ∈ (A j).P.contacts)
    (lift : (forestGraph (fun f : Edge L => part L (ceiling d j h) f.2) Prod.fst S).Reachable
      (.inl (part L (ceiling d j h) e.2)) (.inr e.1)) :
    (support (N+M)).Reachable ((A j).point e).1 ((A j).point e).2 := by
  let F := fun f : Edge L => part L (ceiling d j h) f.2
  let G := forestGraph F Prod.fst S
  let b := fun i : Fin L.m => Board.name ((A j).P.B i)
  let k := fun U : Piece n => Board.name U
  let rep : Piece n ⊕ Fin L.m → Fin n := Sum.elim k b
  have keep : support N ≤ support (N+M) :=
    supp_le (fun _ h => Multiset.mem_add.mpr (.inl h))
  have start (a) (ha : a ∈ (A j).P.contacts) :
      (support (N+M)).Reachable ((A j).point a).1 (k (F a)) := by
    have present : F a ∈ (A j).pieces (ceiling d j h) := mem_image_of_mem _ ha
    have z := (A j).locate present
    have hm := part_member (window d j hh) ((A j).level _ ((A j).P.mem_contacts.mp ha).1)
      ((A j).stays _ ha) (show part L (ceiling d j h) a.2 = F a from rfl)
    exact (groups _ present _ (shore_sub (z.below (window d j hh)) hm
      ((A j).point_spec ha).1) _ (Board.name_mem z.nonempty)).mono keep
  have finish (a) (ha : a ∈ (A j).P.contacts) :
      (support (N+M)).Reachable (b a.1) ((A j).point a).2 := by
    have hi := ((A j).P.mem_contacts.mp ha).1
    exact (centres _ hi _ (Board.name_mem ((A j).end_cell hi).nonempty) _
      ((A j).point_spec ha).2.1).mono keep
  have cross {U : Piece n} {y : Piece n ⊕ Fin L.m} (ha : G.Adj (.inl U) y) :
      (support (N+M)).Reachable (k U) (rep y) := by
    obtain ⟨a,ha,hU,hy⟩ := at_end ha
    rw [←hU,hy]
    have q : (A j).label a ∈ N+M := Multiset.mem_add.mpr (.inr (mem _ ha))
    exact (start _ (sub ha)).symm.trans ((reach_of_mem q).trans (finish _ (sub ha)).symm)
  have across {u v} (ha : G.Adj u v) : (support (N+M)).Reachable (rep u) (rep v) := by
    rcases u with u|i
    · exact cross ha
    rcases v with v|f
    · exact (cross ha.symm).symm
    have no : ∀ B : Finset (Edge L), ¬ (forestGraph F Prod.fst B).Adj (.inr i) (.inr f) := by
      intro B
      induction B using Finset.induction_on with
      | empty => simp [forestGraph]
      | @insert x B hx ih =>
        unfold forestGraph at ih ⊢
        rw [sup_insert,SimpleGraph.sup_adj]
        simp [spoke,SimpleGraph.edge_adj]
        exact ih
    exact (no S ha).elim
  have lift' {u v} (r : G.Reachable u v) : (support (N+M)).Reachable (rep u) (rep v) := by
    obtain ⟨p⟩ := r
    induction p with
    | nil => rfl
    | cons a _ ih => exact (across a).trans ih
  exact (start e he).trans ((lift' lift).trans (finish e he))

theorem reaches (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
    (s : AvailableLayer A hh j N M) (call : K ∈ (A j).due hh)
    (a : Label n) (ha : a ∈ (Board.physical call).spokes) :
    (support (N + through (filterPrice A j) ((A j).instant hh K) M)).Reachable
      ((Board.physical call).foot a) ((Board.physical call).tip a) := by
  obtain ⟨e,he,rfl⟩ := Board.decode (A:=A j) (hh:=hh) (K:=K) ha
  have act := Board.among he
  let Q := (A j).data hh
  have hlt : (A j).premium e < h := (mem_filter.mp he).2.trans_lt (Board.trigger call).2.1
  have seed := Q.kruskal.covers e (mem_filter.mpr ⟨act,hlt⟩)
  let S := Q.forest.filter (fun f => Q.premium f ≤ Q.premium e)
  have sub (f) (hf : f ∈ S) := Q.kruskal.sub (mem_filter.mp hf).1
  have inside (f) (hf : f ∈ S) :
      (A j).label f ∈ through (filterPrice A j) ((A j).instant hh K) M := by
    obtain ⟨hf₁,hf₂⟩ := mem_filter.mp (sub f hf)
    have hp : (A j).premium f ≤ (A j).premium e := (mem_filter.mp hf).2
    exact Multiset.mem_filter.mpr ⟨(s.spokes f hf₁ hf₂).mpr (mem_filter.mp hf).1,
      (eq_filter hf₁).trans_le (hp.trans (mem_filter.mp he).2)⟩
  change (support (N + through (filterPrice A j) ((A j).instant hh K) M)).Reachable
    ((A j).read (fun a => ((A j).point a).1) ((A j).label e))
    ((A j).read (fun a => ((A j).point a).2) ((A j).label e))
  rw [(A j).read_label _ act,(A j).read_label _ act]
  exact linked (A:=A) (j:=j) (h:=h) (S:=S) hh (fun f hf => (mem_filter.mp (sub f hf)).1)
    s.groups s.centres inside act seed

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.reaches
