import Reservations.SpokeAdvanceMarkerPath
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! A minimal connector has an edge whose removal leaves precisely the
original cheap component at its terminal. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Marker
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Incidence Incidence.Plan Route
set_option maxHeartbeats 680000
set_option maxRecDepth 6400
variable {n : ℕ} {E F G D : Labels (n+1)} {u v a b : Fin (n+1)} {K : Piece (n+1)}
    {e : Label (n+1)} {σ : Fin (n+1) → Prop}



namespace Minimal
variable (P : Minimal E D u v)

include P in
theorem terminal_edge :
    ∃ e ∈ D, component (E ∪ D.erase e) v = component E v := by
  obtain ⟨p⟩ := P.path.symm
  obtain ⟨z,_,hz,_hz⟩ := p.exists_boundary_dart (component E v : Set (Fin (n+1)))
    (center E v) (fun h => P.split (mem_component.mp h).symm)
  let e := s(z.fst,z.snd)
  have he : e ∈ D := by
    rcases mem_union.mp (show e ∈ E ∪ D from z.adj.1) with he|he
    · exact (_hz (mem_component.mpr ((mem_component.mp hz).trans
        (reach_of_mem (N:=E.val) he rfl)))).elim
    exact he
  let G := E ∪ D.erase e
  have inc : E ⊆ G := subset_union_left
  have no : ¬(support G.val).Reachable u v := P.necessary _ he
  have path : (support (insert e G).val).Reachable u v := by
    dsimp only [G]
    rw [← union_insert,insert_erase he]
    exact P.path
  obtain ⟨a,ha,b,eq⟩ := Route.leave path no
  have near : b ∈ component E v := by
    rcases Sym2.eq_iff.mp (show s(a,b) = s(z.fst,z.snd) from eq.symm) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (no ((mem_component.mp ha).trans (mem_component.mp (Route.sub inc _ hz)).symm)).elim
    exact hz
  refine ⟨e,he,Subset.antisymm ?_ (Route.sub inc _)⟩
  intro w hw
  by_contra off
  obtain ⟨q⟩ := mem_component.mp (show w ∈ component G v from hw)
  obtain ⟨t,_,ht,out⟩ := q.exists_boundary_dart (component E v : Set (Fin (n+1)))
    (center E v) off
  let f := s(t.fst,t.snd)
  have hf : f ∈ D.erase e := by
    rcases mem_union.mp (show f ∈ E ∪ D.erase e from t.adj.1) with hf|hf
    · exact (out (mem_component.mpr ((mem_component.mp ht).trans
        (reach_of_mem (N:=E.val) hf rfl)))).elim
    exact hf
  let H := E ∪ (D.erase e).erase f
  have incH : H ⊆ G := union_subset_union (Subset.refl _) (erase_subset ..)
  have still : a ∈ component H u := by
    by_contra h
    have before : (support (insert f H).val).Reachable u a := by
      dsimp only [H]
      rw [← union_insert,insert_erase hf]
      exact mem_component.mp ha
    obtain ⟨c,hc,d,eq'⟩ := Route.leave before (fun r => h (mem_component.mpr r))
    have back : (support G.val).Reachable v c := by
      have start := mem_component.mp (Route.sub inc _ ht)
      rcases Sym2.eq_iff.mp (show s(c,d) = s(t.fst,t.snd) from eq'.symm) with
        ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact start
      exact start.trans t.adj.reachable
    exact no ((mem_component.mp (Route.sub incH _ hc)).trans back.symm)
  have inc' : H ⊆ E ∪ D.erase f :=
    union_subset_union (Subset.refl _) (erase_subset_erase _ (erase_subset ..))
  have mem : e ∈ E ∪ D.erase f := mem_union_right _
    (mem_erase.mpr ⟨(mem_erase.mp hf).1.symm,he⟩)
  have fin : b ∈ component (E ∪ D.erase f) v := Route.sub subset_union_left _ near
  exact P.necessary f (mem_of_mem_erase hf)
    ((mem_component.mp (Route.sub inc' _ still)).trans
      ((reach_of_mem (N:=(E ∪ D.erase f).val) mem eq).trans (mem_component.mp fin).symm))

end Minimal
end Reservations.Assembly.Discount.Cutoff.Marker
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.Minimal.terminal_edge
