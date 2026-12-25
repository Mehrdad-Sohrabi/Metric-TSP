import Reservations.CloudCycleSpine
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Projecting a cable path that avoids a deleted contact. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Triangle
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Assembly Discount.Cutoff Bands.Residual RecursiveTSP.Price.Exposure
open Route
set_option maxHeartbeats 2400000
set_option maxRecDepth 9600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {R : d.Region} {i j : Fin L.m} {U V X Y Z : Piece (n+1)}
  {A S : Finset (Fin L.m)} {T : Labels (n+1)} {W : Realized L T} {pay : Fin L.m → ℝ}
  {u v : Fin (n+1)} {e : Label (n+1)}

variable {ext : Fin L.m → Label (n+1)} {H : Labels (n+1)}

theorem lift_avoid
    (sub : H ⊆ L.lowPrefix (Route.top L i) ∪ L.cables A ext (L.site i).level)
    (lt : ∀ j ∈ A, j < i)
    (ends : ∀ j ∈ A, EndsAt L j (ext j))
    (hz : Z ∈ contacts L i)
    (hu : u ∈ U) (hv : v ∈ V)
    (hU : U ∈ (L.localPlan (L.site i)).final) (nu : U ≠ Z)
    (hV : V ∈ (L.localPlan (L.site i)).final) (_nv : V ≠ Z)
    (path : (edgeGraph (H ∩ insideEdges Zᶜ)).Reachable u v) :
    (graph L i Z).Reachable U V := by
  let g := vertex d (L.site i).level
  let Inv := fun a => g a ∈ (L.localPlan (L.site i)).final ∧ g a ≠ Z ∧
    (graph L i Z).Reachable U (g a)
  have vu : g u = U := vertex_eq (final_cell hU).1 hu
  have vv : g v = V := vertex_eq (final_cell hV).1 hv
  have beginPath : Inv u := by
    dsimp only [Inv]
    rw [vu]
    exact ⟨hU,nu,.refl _⟩
  suffices goal : Inv v from vv ▸ goal.2.2
  refine Bands.propagate_reachable path Inv beginPath ?_
  intro a b ha edge
  obtain ⟨fa,na,ready⟩ := ha
  obtain ⟨e,inside⟩ := mem_inter.mp (edgeGraph_adj.mp edge).1
  have nb : g b ≠ Z := by
    intro eq
    exact mem_compl.mp ((mem_insideEdges.mp inside).2 b (Sym2.mem_mk_right _ _))
      (eq ▸ own_vertex _ _ _)
  rcases mem_union.mp (sub e) with low|wire
  · have fb : g b ∈ (L.localPlan (L.site i)).final := by
      have labels := Discount.Cutoff.final (top_band L i) (i:=i) rfl fa rfl
      apply labels
      rw [part_eq (top_band L i) (i:=i) rfl (vertex_cell d _ a) (own_vertex d _ a)]
      exact mem_image_of_mem _ (spanAt_mem.mpr
        (edgeGraph_adj.mpr ⟨low,(edgeGraph_adj.mp edge).2⟩).reachable)
    refine ⟨fb,nb,ready.trans ?_⟩
    by_cases eq : g a = g b
    · rw [eq]
    have adj : (graph L i Z).Adj (g a) (g b) := by
      refine ⟨⟨eq,s(a,b),mem_inter.mpr ⟨?_,(mem_filter.mp low).1⟩⟩,
        mem_erase.mpr ⟨na,(L.localPlan _).after _ (L.in_plan i) fa⟩,
        mem_erase.mpr ⟨nb,(L.localPlan _).after _ (L.in_plan i) fb⟩⟩
      exact mem_betweenEdges_pair.mpr (.inl ⟨own_vertex _ _ _,own_vertex _ _ _⟩)
    exact adj.reachable
  obtain ⟨j,hj,eq⟩ := mem_image.mp wire
  obtain ⟨hj,level⟩ := mem_filter.mp hj
  obtain ⟨X,Y,s,hs,t,ht,st⟩ := ends j hj
  have aux (P Q : Piece (n+1)) (p : P ∈ contacts L j) (q : Q ∈ contacts L j)
      (aP : a ∈ P) (bQ : b ∈ Q) : Inv b := by
    have same : L.site i = L.site j := by
      by_contra off
      exact disjoint_left.mp (Bands.Region.disjoint level (Ne.symm off))
        ((final_cell (stays p)).2 aP) ((final_cell fa).2 (own_vertex d _ _))
    have fP : P ∈ (L.localPlan (L.site i)).final := by rw [same];exact stays p
    have fQ : Q ∈ (L.localPlan (L.site i)).final := by rw [same];exact stays q
    have ap : g a = P := vertex_eq (final_cell fP).1 aP
    have bq : g b = Q := vertex_eq (final_cell fQ).1 bQ
    have ar := earlier hz (lt j hj) same p (fun e => na (ap.trans e))
    have br := earlier hz (lt j hj) same q (fun e => nb (bq.trans e))
    rw [ap] at ready
    dsimp only [Inv]
    rw [bq]
    exact ⟨fQ,fun e => nb (bq.trans e),ready.trans (ar.symm.trans br)⟩
  rw [st] at eq
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact aux _ _ (mem_union_left _ X.final) (mem_union_right _ Y.final) hs ht
  exact aux _ _ (mem_union_right _ Y.final) (mem_union_left _ X.final) ht hs

end Reservations.Manuscript.Sparse.Triangle
#print axioms Reservations.Manuscript.Sparse.Triangle.lift_avoid
