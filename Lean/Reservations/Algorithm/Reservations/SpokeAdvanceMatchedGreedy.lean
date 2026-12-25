import Reservations.SpokeAdvanceMatchedCut
import Reservations.SiteNextAutomatic
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! The retained pieces of plain regions are actual components of a
common original subgraph. Distinct regions in use are disjoint, even
when they lie at different levels. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Matching
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Route
set_option maxHeartbeats 850000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i j : Fin L.m}
  {S : Finset (Fin L.m)} {h : ℝ} {e : Label (n+1)} {u v : Fin (n+1)}
  {a b : Fin L.m → Fin (n+1)} {A K : Piece (n+1)}

def kept (W : Realized L T) (S : Finset (Fin L.m)) (h : ℝ) :=
  S.biUnion fun i => Route.retained W i h ∩ insideEdges (L.site i).P

structure Scene (L : d.Schedules hx) (i : Fin L.m) (h : ℝ) (Z : Piece (n+1)) : Prop where
  plain : Plain L i
  pieces : ∃ X : L.Anchor i (L.U i) (anchorMass L i),
    ∃ Y : L.Anchor i (L.V i) (anchorMass L i),
      part L (top L i) X.A = Z ∧ part L (top L i) Y.A = Z ∧
      part L (splitAt L i h) X.A ≠ part L (splitAt L i h) Y.A

def chamber (L : d.Schedules hx) (h : ℝ) (i : Fin L.m) :=
  if p : ∃ Z, Scene L i h Z then p.choose else ∅

theorem at_chamber (p : ∃ Z, Scene L i h Z) : Scene L i h (chamber L h i) := by
  rw [chamber,dite_eq_left p]
  exact p.choose_spec

theorem from_left (p : ∃ Z, Ready L i h Z) : Scene L i h (chamber L h i) := by
  obtain ⟨Z,p⟩ := p
  obtain ⟨X,Y,ex,ey,ne,_⟩ := p.pieces
  exact at_chamber ⟨Z,p.plain,X,Y,ex,ey,ne⟩

theorem Scene.endpoints (R : Scene L i h K) (he : e ∈ eligible W i h K) :
    Realized.FinalLabel (P:=L) i e := by
  obtain ⟨X,_,eq,_⟩ := R.pieces
  exact eligible_final (mem_filter.mp X.final).2 eq he

def pool (W : Realized L T) (S : Finset (Fin L.m)) (h : ℝ) :=
  S.biUnion fun i => eligible W i h (chamber L h i)

structure Active (L : d.Schedules hx) (S : Finset (Fin L.m)) (h : ℝ) : Prop where
  band : h ∈ Set.Ioc 0 0.07204
  good : ∀ i ∈ S, farClass L i
  ready : ∀ i ∈ S, Scene L i h (chamber L h i)

theorem plain_lower (flat : Plain L i) (lt : (L.site j).level < (L.site i).level) :
    Disjoint (L.site i).P (L.site j).P := by
  refine disjoint_left.mpr ?_
  intro u hu hv
  have sub := (L.site j).upper.mono (L.site i).upper (by omega) hv hu
  obtain ⟨a,ha⟩ := (L.U_cell j).nonempty
  have inP : a ∈ (L.site j).P :=
    (L.end_cell (i:=j) (show L.U j ∈ (L.step j).ends from mem_insert_self ..)).2 ha
  exact disjoint_left.mp (flat j lt) (mem_union_left _ ha) (sub inP)

namespace Active
variable (R : Active L S h)
include R

theorem common (hi : i ∈ S) (hj : j ∈ S)
    (hu : u ∈ (L.site i).P) (hv : u ∈ (L.site j).P) : L.site i = L.site j := by
  by_contra no
  rcases lt_trichotomy (L.site i).level (L.site j).level with lt|eq|gt
  · exact disjoint_left.mp (plain_lower (R.ready j hj).plain lt) hv hu
  · exact disjoint_left.mp (Bands.Region.disjoint eq no) hu hv
  exact disjoint_left.mp (plain_lower (R.ready i hi).plain gt) hu hv

theorem retained_at (hi : i ∈ S) (hu : u ∈ (L.site i).P)
    (he : s(u,v) ∈ kept W S h) : s(u,v) ∈ Route.retained W i h := by
  obtain ⟨j,hj,he⟩ := mem_biUnion.mp he
  obtain ⟨ht,hp⟩ := mem_inter.mp he
  have eq := R.common hi hj hu ((mem_insideEdges.mp hp).2 u (Sym2.mem_mk_left _ _))
  unfold Route.retained splitAt at ht ⊢
  rw [eq]
  exact ht

theorem inside (hi : i ∈ S) (hu : u ∈ (L.site i).P)
    (p : (support (kept W S h).val).Reachable u v) :
    (edgeGraph (L.lowPrefix (splitAt L i h))).Reachable u v := by
  obtain ⟨p⟩ := p
  induction p with
  | nil => exact .refl _
  | @cons x y z adj p ih =>
    have e := R.retained_at (W:=W) hi hu (show s(x,y) ∈ kept W S h from adj.1)
    have r : (edgeGraph (L.lowPrefix (splitAt L i h))).Reachable x y :=
      (edgeGraph_adj.mpr ⟨(mem_inter.mp e).2,adj.ne⟩).reachable
    exact r.trans (ih (prefix_in (window _ _ R.band) r hu))

theorem joined_at (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (hi : i ∈ S) (hu : u ∈ (L.site i).P)
    (p : (edgeGraph (L.lowPrefix (splitAt L i h))).Reachable u v) :
    (support (kept W S h).val).Reachable u v := by
  apply travel W hT (R.ready i hi).plain (window _ _ R.band) hu p
  intro a b ra rb pr tree
  refine mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨mem_inter.mpr
    ⟨Multiset.mem_toFinset.mpr tree,pr⟩,mem_insideEdges.mpr ⟨?_,?_⟩⟩⟩
  · exact (mem_filter.mp (mem_filter.mp (mem_filter.mp pr).1).1).2
  intro x hx
  rcases Sym2.mem_iff.mp hx with rfl|rfl
  · exact prefix_in (window _ _ R.band) ra hu
  exact prefix_in (window _ _ R.band) rb hu

theorem member_joined (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (hi : i ∈ S) (ha : A ∈ (L.step i).ends) : Joined (kept W S h).val A := by
  intro u hu v hv
  obtain ⟨cell,sub⟩ := L.end_cell ha
  exact R.joined_at W hT hi (sub hu)
    ((cell.reach hu hv).mono (edgeGraph_mono (L.lower_prefix ((window _ _ R.band).active rfl))))

theorem whole (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (hi : i ∈ S) (ha : A ∈ (L.localPlan (L.site i)).final) (hu : u ∈ A) :
    component (kept W S h) u = part L (splitAt L i h) A := by
  rw [splitAt,part_eq (window _ _ R.band) (i:=i) rfl (final_cell ha).1 hu]
  ext v
  rw [mem_component,spanAt_mem]
  exact ⟨R.inside hi ((final_cell ha).2 hu),R.joined_at W hT hi ((final_cell ha).2 hu)⟩

theorem pool_local (he : e ∈ pool W S h) :
    ∃ j ∈ S, Realized.FinalLabel (P:=L) j e ∧ (∀ w ∈ e, w ∈ (L.site j).P) ∧
      L.adjustedUnit j * (1+h) ≤ Windows.clipped d e ∧ splitAt L j h ≤ c e := by
  obtain ⟨j,hj,elig⟩ := mem_biUnion.mp he
  have ends := (R.ready j hj).endpoints elig
  refine ⟨j,hj,ends,?_,eligible_price elig,(mem_filter.mp elig).2⟩
  obtain ⟨X,Y,hx,hy,x,hx',y,hy',rfl⟩ := ends
  intro w hw
  rcases Sym2.mem_iff.mp hw with rfl|rfl
  · exact (final_cell hx).2 hx'
  exact (final_cell hy).2 hy'

theorem away (W : Realized L T) : Disjoint (kept W S h) (pool W S h) := by
  refine disjoint_left.mpr fun e he hf => ?_
  obtain ⟨j,hj,_,sub,_,cost⟩ := R.pool_local hf
  induction e using Sym2.ind with
  | _ a b =>
    have mem := R.retained_at (W:=W) hj (sub a (Sym2.mem_mk_left _ _)) he
    exact (mem_filter.mp (mem_filter.mp (mem_inter.mp mem).2).1).2.not_ge cost

end Active
end Reservations.Assembly.Discount.Cutoff.Matching
#print axioms Reservations.Assembly.Discount.Cutoff.Matching.Active.whole
