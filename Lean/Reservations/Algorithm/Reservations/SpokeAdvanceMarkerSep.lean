import Reservations.SpokeAdvanceMarkerGeometry
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! Earlier connector paths cannot bypass a mandatory contact. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Marker
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Route
set_option maxHeartbeats 850000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i j : Fin L.m}
  {S : Finset (Fin L.m)} {h : ℝ} {e : Label (n+1)} {u v : Fin (n+1)}
  {a b : Fin L.m → Fin (n+1)} {A K : Piece (n+1)}
open Bypass
open Matching Spokes.PieceBudget RecursiveTSP.Price.Exposure
open Pivot (costly)
variable {E F : Labels (n+1)} {Z : Piece (n+1)}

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
end Reservations.Assembly.Discount.Cutoff.Marker
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.Trace.bridge
