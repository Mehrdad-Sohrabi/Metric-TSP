import Reservations.CloudAcyclicRoute
import Reservations.SpokeAdvanceMarkerPath
import Reservations.SpokeAdvancePivotLink
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Third-contact traces in nested regions

Use the full cheap Kruskal prefix for each trace. The common-cost
chamber and the separation proof depend only on that region's own
band. In particular, sharing a costly label forces two traces to
have the same band, the same region and the same chamber. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Marker.Lifted
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Route
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i j : Fin L.m}
  {S : Finset (Fin L.m)} {h : ℝ} {e : Label (n+1)} {u v : Fin (n+1)}
  {a b : Fin L.m → Fin (n+1)} {A K : Piece (n+1)}
open Bypass
open Matching hiding Scene chamber at_chamber
open Spokes.PieceBudget RecursiveTSP.Price.Exposure
variable {E F : Labels (n+1)} {Z : Piece (n+1)}


structure Scene (L : d.Schedules hx) (i : Fin L.m) (h : ℝ) (Z : Piece (n+1)) : Prop where
  pieces : ∃ X : L.Anchor i (L.U i) (anchorMass L i),
    ∃ Y : L.Anchor i (L.V i) (anchorMass L i),
      part L (top L i) X.A = Z ∧ part L (top L i) Y.A = Z ∧
      part L (splitAt L i h) X.A ≠ part L (splitAt L i h) Y.A

def chamber (L : d.Schedules hx) (h : ℝ) (i : Fin L.m) :=
  if p : ∃ Z, Scene L i h Z then p.choose else ∅

theorem at_chamber (p : ∃ Z, Scene L i h Z) : Scene L i h (chamber L h i) := by
  rw [chamber,dite_eq_left p]
  exact p.choose_spec

theorem Scene.endpoints (R : Scene L i h K) (he : e ∈ eligible W i h K) :
    Realized.FinalLabel (P:=L) i e := by
  obtain ⟨X,_,eq,_⟩ := R.pieces
  exact eligible_final (mem_filter.mp X.final).2 eq he

def costly (W : Realized L T) (i : Fin L.m) (h : ℝ) :=
  eligible W i h (chamber L h i)

structure Trace (L : d.Schedules hx) (i : Fin L.m) (h : ℝ) where
  band : h ∈ Set.Ioc 0 0.07204
  good : farClass L i
  X : L.Anchor i (L.U i) (anchorMass L i)
  Y : L.Anchor i (L.V i) (anchorMass L i)
  ex : part L (top L i) X.A = chamber L h i
  ey : part L (top L i) Y.A = chamber L h i
  apart : part L (splitAt L i h) X.A ≠ part L (splitAt L i h) Y.A
  p : Fin (n+1)
  q : Fin (n+1)
  hp : p ∈ X.A
  hq : q ∈ Y.A
  Z : Piece (n+1)
  hit : Z ∈ L.finalContactsAt i (L.U i) ∪ L.finalContactsAt i (L.V i)
  first : part L (splitAt L i h) Z ≠ part L (splitAt L i h) X.A
  last : part L (splitAt L i h) Z ≠ part L (splitAt L i h) Y.A

namespace Trace
variable (R : Trace L i h)
include R

theorem loc : Located L (L.site i).level (top L i) (chamber L h i) :=
  ⟨i,R.X.A,rfl,(mem_filter.mp R.X.final).2,R.ex⟩

theorem scene : Scene L i h (chamber L h i) :=
  ⟨R.X,R.Y,R.ex,R.ey,R.apart⟩

theorem fin : R.Z ∈ (L.localPlan (L.site i)).final := by
  rcases mem_union.mp R.hit with h|h <;> exact (mem_filter.mp h).2

def deleted := part L (splitAt L i h) R.Z
def openSet := (L.step i).rest.erase R.Z
def graph := remaining (L.site i).graph R.openSet
def sign (u : Fin (n+1)) : Prop :=
  u ∈ chamber L h i ∧ R.graph.Reachable R.Y.A (vertex d (L.site i).level u)

theorem outside (ha : u ∉ R.deleted) : vertex d (L.site i).level u ≠ R.Z :=
  fun e => ha (part_contains (window _ _ R.band) R.fin (e ▸ own_vertex d _ _))

theorem within (hu : u ∈ chamber L h i) (ha : u ∉ R.deleted) :
    vertex d (L.site i).level u ∈ R.openSet := by
  have g := Cutoff.final (top_band L i) (i:=i) rfl (mem_filter.mp R.X.final).2 R.ex
  exact mem_erase.mpr ⟨R.outside ha,(L.localPlan _).after _ (L.in_plan i)
    (g (mem_image_of_mem _ hu))⟩

theorem in_prefix (he : e ∈ Route.lifted W i h ∪ costly W i h) :
    e ∈ L.lowPrefix (top L i) := by
  rcases mem_union.mp he with a|b
  · exact Early.prefix_mono L (show splitAt L i h ≤ top L i from (window _ _ R.band).2)
      (mem_inter.mp a).2
  exact (mem_inter.mp (mem_inter.mp (mem_filter.mp b).1).1).2

theorem follows (he : s(u,v) ∈ Route.lifted W i h ∪ costly W i h)
    (a : u ∉ R.deleted) (b : v ∉ R.deleted) (s : R.sign u) : R.sign v := by
  by_cases eq : vertex d (L.site i).level u = vertex d (L.site i).level v
  · have inV : v ∈ chamber L h i := by
      have r : (edgeGraph (L.lowPrefix (top L i))).Reachable u v := by
        by_cases same : u = v
        · rw [same] <;> exact .refl _
        exact (edgeGraph_adj.mpr ⟨R.in_prefix he,same⟩).reachable
      exact R.loc.closed _ s.1 _ r
    exact ⟨inV,eq ▸ s.2⟩
  have ne : u ≠ v := fun same => eq (congrArg (vertex d (L.site i).level) same)
  have pr := R.in_prefix he
  have inV := R.loc.closed _ s.1 _ (edgeGraph_adj.mpr ⟨pr,ne⟩).reachable
  have adj : R.graph.Adj (vertex d (L.site i).level u) (vertex d (L.site i).level v) :=
    ⟨⟨eq,s(u,v),mem_inter.mpr ⟨mem_betweenEdges_pair.mpr (.inl
      ⟨own_vertex _ _ _,own_vertex _ _ _⟩),(mem_filter.mp pr).1⟩⟩,
      R.within s.1 a,R.within inV b⟩
  exact ⟨inV,s.2.trans adj.reachable⟩

theorem partition (W : Realized L T) (hT : Bands.Greedy L.priorityKey T) :
    Marker.Partition (Route.lifted W i h) (costly W i h) R.deleted R.sign := by
  obtain ⟨z,hz⟩ := (final_cell R.fin).1.nonempty
  have eq : R.deleted = component (Route.lifted W i h) z :=
    (Route.whole_lifted R.fin W hT R.band hz).symm
  refine ⟨?_,?_,?_⟩
  · rw [eq]
    exact Route.joined _ _
  · rw [eq]
    intro u hu v hv
    exact mem_component.mpr ((mem_component.mp hu).trans (mem_component.mp hv))
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    have reverse : s(b,a) ∈ Route.lifted W i h ∪ costly W i h := by
      rw [Sym2.eq_swap]
      exact he
    intro u hu h v hv k
    rcases Sym2.mem_iff.mp hu with rfl|rfl <;> rcases Sym2.mem_iff.mp hv with rfl|rfl
    · rfl
    · exact ⟨R.follows he h k,R.follows reverse k h⟩
    · exact ⟨R.follows reverse h k,R.follows he k h⟩
    rfl

theorem extract (W : Realized L T) (hT : Bands.Greedy L.priorityKey T) :
    ∃ D ⊆ costly W i h, Minimal (Route.lifted W i h) D R.p R.q := by
  have fx := (mem_filter.mp R.X.final).2
  have fy := (mem_filter.mp R.Y.final).2
  have xeq := Route.whole_lifted fx W hT R.band R.hp
  have yeq := Route.whole_lifted fy W hT R.band R.hq
  have origin : spanAt (L.lowPrefix (top L i)) R.p = chamber L h i :=
    (part_eq (top_band L i) (i:=i) rfl (final_cell fx).1 R.hp).symm.trans R.ex
  have path := top_path_lifted W hT R.band ((final_cell fx).2 R.hp) origin
    (R.ey ▸ part_contains (top_band L i) fy R.hq)
  apply Marker.extract path
  intro r
  apply R.apart
  rw [←xeq,←yeq]
  ext z
  rw [mem_component,mem_component]
  exact ⟨fun y => r.symm.trans y,fun y => r.trans y⟩

end Trace
namespace Trace
variable (R : Trace L i h)

theorem avoid_end {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    R.openSet ⊆ ((L.step i).live.erase U).erase R.Z := by
  intro V hV
  obtain ⟨n,v⟩ := mem_erase.mp hV
  exact mem_erase.mpr ⟨n,mem_erase.mpr ⟨(end_separate hu v).1.symm,(L.step i).rest_sub v⟩⟩

theorem off_left : R.p ∉ R.deleted := by
  have fy := (mem_filter.mp R.X.final).2
  have k : Located L (L.site i).level (splitAt L i h) R.deleted := ⟨i,R.Z,rfl,R.fin,rfl⟩
  have a : Located L (L.site i).level (splitAt L i h) (part L (splitAt L i h) R.X.A) :=
    ⟨i,R.X.A,rfl,fy,rfl⟩
  exact fun h => disjoint_left.mp (k.apart a R.first) h (part_contains (window _ _ R.band) fy R.hp)

theorem off_right : R.q ∉ R.deleted := by
  have fy := (mem_filter.mp R.Y.final).2
  have k : Located L (L.site i).level (splitAt L i h) R.deleted := ⟨i,R.Z,rfl,R.fin,rfl⟩
  have a : Located L (L.site i).level (splitAt L i h) (part L (splitAt L i h) R.Y.A) :=
    ⟨i,R.Y.A,rfl,fy,rfl⟩
  exact fun h => disjoint_left.mp (k.apart a R.last) h (part_contains (window _ _ R.band) fy R.hq)

theorem right : R.sign R.q := by
  have fy := (mem_filter.mp R.Y.final).2
  refine ⟨R.ey ▸ part_contains (top_band L i) fy R.hq,?_⟩
  rw [vertex_eq (final_cell fy).1 R.hq] <;> exact .refl _

theorem left (full : (L.localPlan (L.site i)).Full) : ¬R.sign R.p := by
  intro s
  have fx := (mem_filter.mp R.X.final).2
  have fy := (mem_filter.mp R.Y.final).2
  have xp := vertex_eq (final_cell fx).1 R.hp
  have yq := vertex_eq (final_cell fy).1 R.hq
  have path : R.graph.Reachable R.Y.A R.X.A := xp ▸ s.2
  have hu : L.U i ∈ (L.step i).ends := mem_insert_self ..
  have hv : L.V i ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  have z := (L.localPlan _).after _ (L.in_plan i) R.fin
  rcases mem_union.mp R.hit with hc|hc
  · let G := ((L.step i).live.erase (L.U i)).erase R.Z
    have v : L.V i ∈ G := mem_erase.mpr ⟨(end_separate hv z).1,mem_erase.mpr
      ⟨(L.avail i).adj.ne.symm,(L.avail i).right⟩⟩
    have y : R.Y.A ∈ R.openSet := mem_erase.mpr
      ⟨fun e => R.outside R.off_right (yq.trans e),(L.localPlan _).after _ (L.in_plan i) fy⟩
    have first : (remaining (L.site i).graph G).Adj (L.V i) R.Y.A :=
      ⟨(mem_filter.mp (mem_filter.mp R.Y.final).1).2,v,R.avoid_end hu y⟩
    exact Bypass.left R.good full R.X R.Z (L.final_sub _ _ hc)
      (first.reachable.trans (path.mono (remaining_mono _ (R.avoid_end hu))))
  let G := ((L.step i).live.erase (L.V i)).erase R.Z
  have u : L.U i ∈ G := mem_erase.mpr ⟨(end_separate hu z).1,mem_erase.mpr
    ⟨(L.avail i).adj.ne,(L.avail i).left⟩⟩
  have a : R.X.A ∈ R.openSet := mem_erase.mpr
    ⟨fun e => R.outside R.off_left (xp.trans e),(L.localPlan _).after _ (L.in_plan i) fx⟩
  have first : (remaining (L.site i).graph G).Adj (L.U i) R.X.A :=
    ⟨(mem_filter.mp (mem_filter.mp R.X.final).1).2,u,R.avoid_end hv a⟩
  exact Bypass.right R.good full R.Y R.Z (L.final_sub _ _ hc)
    (first.reachable.trans (path.symm.mono (remaining_mono _ (R.avoid_end hv))))

theorem bridge (B : Trace L j h) (lt : j < i) (region : L.site i = L.site j)
    (common : chamber L h i = chamber L h j)
    (hp : B.p ∉ R.deleted) (hq : B.q ∉ R.deleted) :
    R.sign B.p = R.sign B.q := by
  have bz : (L.step j).live ⊆ (L.step i).rest := by
    rcases L.decided_of_lt lt with a|⟨_,ne⟩|⟨_,z⟩
    · rw [region] at a
      exact (lt_irrefl _ a).elim
    · exact (ne region).elim
    exact z
  have step {A} (a : A ∈ (L.step j).ends) : A ∈ R.openSet :=
    mem_erase.mpr ⟨fun eq => final_away R.fin j (eq ▸ a),
      bz (Bands.Region.Step.ends_sub (L.avail j) a)⟩
  have fx := (mem_filter.mp B.X.final).2
  have fy := (mem_filter.mp B.Y.final).2
  have px : B.p ∈ chamber L h i := (B.ex.trans common.symm) ▸
    part_contains (top_band L j) fx B.hp
  have qy : B.q ∈ chamber L h i := (B.ey.trans common.symm) ▸
    part_contains (top_band L j) fy B.hq
  have vx : vertex d (L.site i).level B.p = B.X.A := by
    rw [region]
    exact vertex_eq (final_cell fx).1 B.hp
  have vy : vertex d (L.site i).level B.q = B.Y.A := by
    rw [region]
    exact vertex_eq (final_cell fy).1 B.hq
  have ax : B.X.A ∈ R.openSet := vx ▸ R.within px hp
  have ay : B.Y.A ∈ R.openSet := vy ▸ R.within qy hq
  have u := step (show L.U j ∈ (L.step j).ends from mem_insert_self ..)
  have v := step (show L.V j ∈ (L.step j).ends from mem_insert_of_mem (mem_singleton_self _))
  have p : R.graph.Adj (L.U j) B.X.A := by
    refine ⟨?_,u,ax⟩
    rw [region]
    exact (mem_filter.mp (mem_filter.mp B.X.final).1).2
  have q : R.graph.Adj (L.V j) B.Y.A := by
    refine ⟨?_,v,ay⟩
    rw [region]
    exact (mem_filter.mp (mem_filter.mp B.Y.final).1).2
  have r : R.graph.Adj (L.U j) (L.V j) := by
    refine ⟨?_,u,v⟩
    rw [region]
    exact (L.avail j).adj
  have pair := p.reachable.symm.trans (r.reachable.trans q.reachable)
  unfold sign
  rw [vx,vy]
  exact propext ⟨fun h => ⟨qy,h.2.trans pair⟩,fun h => ⟨px,h.2.trans pair.symm⟩⟩

end Trace
namespace Trace
variable (R : Trace L i h)

def tint (W : Realized L T) (e : Label (n+1)) : Prop :=
  e ∈ costly W i h ∧ color R.deleted R.sign e

include R in
theorem zone (he : e ∈ costly W i h) (hu : u ∈ e) : u ∈ (L.site i).P := by
  obtain ⟨X,Y,hx,hy,x,hx',y,hy',rfl⟩ := R.scene.endpoints he
  rcases Sym2.mem_iff.mp hu with rfl|rfl
  · exact (final_cell hx).2 hx'
  exact (final_cell hy).2 hy'

include R in
theorem shared (B : Trace L j h) (he : e ∈ costly W i h) (hf : e ∈ costly W j h) :
    L.site i = L.site j ∧ chamber L h i = chamber L h j := by
  have levels : (L.site i).level = (L.site j).level := by
    rcases lt_trichotomy (L.site i).level (L.site j).level with lt|eq|gt
    · have le : top L i ≤ d.s (L.site j).level := d.monotone (by omega)
      exact ((mem_filter.mp hf).2.not_gt
        (((internal he).1.trans_le le).trans (window _ _ R.band).1)).elim
    · exact eq
    have le : top L j ≤ d.s (L.site i).level := d.monotone (by omega)
    exact ((mem_filter.mp he).2.not_gt
      (((internal hf).1.trans_le le).trans (window _ _ R.band).1)).elim
  induction e using Sym2.ind with
  | _ a b =>
    have ha := Sym2.mem_mk_left a b
    constructor
    · by_contra ne
      exact disjoint_left.mp (Bands.Region.disjoint levels ne) (R.zone he ha) (B.zone hf ha)
    by_contra ne
    have atI := R.loc
    have t : top L i = top L j := by rw [top,levels];rfl
    rw [levels,t] at atI
    exact disjoint_left.mp (atI.apart B.loc ne) ((mem_insideEdges.mp (internal he).2).2 _ ha)
      ((mem_insideEdges.mp (internal hf).2).2 _ ha)

theorem own (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
    (sub : E ⊆ costly W i h) (p : Minimal (Route.lifted W i h) E R.p R.q) :
    ∃ e ∈ E, ∃ f ∈ E, R.tint W e ≠ R.tint W f := by
  have ne : R.sign R.p ≠ R.sign R.q := fun eq => R.left (full _) (eq.symm ▸ R.right)
  obtain ⟨e,he,f,hf,no⟩ := (R.partition W hT).contrast sub p R.off_left R.off_right ne
  refine ⟨e,he,f,hf,?_⟩
  simp only [tint,sub he,sub hf,true_and]
  exact no

theorem prior (hT : Bands.Greedy L.priorityKey T) (B : Trace L j h) (lt : j < i)
    (sub : E ⊆ costly W j h) (p : Minimal (Route.lifted W j h) E B.p B.q) :
    ∀ e ∈ E, ∀ f ∈ E, R.tint W e = R.tint W f := by
  by_cases overlap : ∃ e ∈ E, e ∈ costly W i h
  · obtain ⟨e,he,hf⟩ := overlap
    obtain ⟨region,bin⟩ := R.shared B hf (sub he)
    have same : costly W i h = costly W j h := by
      unfold costly eligible splitAt top
      rw [region,bin]
    have small : Route.lifted W i h = Route.lifted W j h := by
      unfold Route.lifted splitAt
      rw [region]
    rw [← same] at sub
    rw [← small] at p
    intro e he f hf
    simp only [tint,sub he,sub hf,true_and]
    exact (R.partition W hT).monochrome sub p (R.bridge B lt region bin) _ he _ hf
  intro e he f hf
  have first : e ∉ costly W i h := fun z => overlap ⟨_,he,z⟩
  have last : f ∉ costly W i h := fun z => overlap ⟨_,hf,z⟩
  simp [tint,first,last]

end Trace

structure Portfolio (W : Realized L T) (S : Finset (Fin L.m)) (h : ℝ)
    (path : Fin L.m → Labels (n+1)) where
  obs : ∀ i ∈ S, Trace L i h
  sub : ∀ i ∈ S, path i ⊆ costly W i h
  min : ∀ i, ∀ hi : i ∈ S, Minimal (Route.lifted W i h) (path i) (obs i hi).p (obs i hi).q

namespace Portfolio
variable {path : Fin L.m → Labels (n+1)} (R : Portfolio W S h path)

def tint (i : Fin L.m) : Label (n+1) → Prop :=
  if hi : i ∈ S then (R.obs i hi).tint W else fun _ => False

theorem colors (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full) :
    Colors S path R.tint := by
  constructor
  · intro i hi
    simp only [tint,dite_eq_left hi]
    exact (R.obs _ hi).own hT full (R.sub _ hi) (R.min _ hi)
  intro i hi j hj lt
  simp only [tint,dite_eq_left hi]
  exact (R.obs _ hi).prior hT (R.obs _ hj) lt (R.sub _ hj) (R.min _ hj)

include R in
theorem count (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full) :
    ∃ A ⊆ S, (∀ i ∈ A, Adds path S i) ∧ S.card ≤ 2*A.card :=
  Marker.half (R.colors hT full)

end Portfolio

theorem portfolio (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (obs : ∀ i ∈ S, Trace L i h) :
    ∃ path, Nonempty (Portfolio W S h path) := by
  choose! path ok using fun i (hi : i ∈ S) => (obs i hi).extract W hT
  exact ⟨path,⟨⟨obs,fun i hi => (ok i hi).1,fun i hi => (ok i hi).2⟩⟩⟩


end Reservations.Assembly.Discount.Cutoff.Marker.Lifted
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.Lifted.Trace.partition
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.Lifted.Portfolio.count
