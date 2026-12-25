import Reservations.PathMiddleSum
import Reservations.SitePools

/-!
# Sections 6 and 10, the middle payment leaves every attachment free

The retained labels have two final ends in their region. Neither
end is removed anywhere in the common schedule, so no middle index
can also be a site attachment.
-/
noncomputable section
namespace Reservations.Grid.Blocks
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic Paths.Search
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} (B : Blocks L) {C : ChildTrees d} (K : Labels n)
  (sub : ∀ R, (B.optimized R).lift ⊆ C.tree R)

theorem middle_accept (R) (e : ↥(B.middleEdges R)) :
    (C.adj R (B.asChild sub R e)).accept L := by
  obtain ⟨e,he⟩ := e
  induction e using Sym2.ind with
  | _ i j =>
    let σ := B.asChild sub R ⟨s(i,j),he⟩
    have hout : C.ends R σ = (s((L.localPlan R).emb i,(L.localPlan R).emb j) : Sym2 _).out := rfl
    have heq : (C.adj R σ).endpoints = {(L.localPlan R).U i,(L.localPlan R).U j} := by
      simp only [Adjacency.endpoints,ChildTrees.adj,hout]
      rcases out_cases ((L.localPlan R).emb i) ((L.localPlan R).emb j) with
        ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · rw [h₁,h₂,(L.localPlan R).kid_emb,(L.localPlan R).kid_emb]
      rw [h₁,h₂,(L.localPlan R).kid_emb,(L.localPlan R).kid_emb,pair_comm]
    change Disjoint (C.adj R σ).endpoints L.removals
    rw [heq]
    refine disjoint_left.mpr fun U hU hr => ?_
    rcases mem_insert.mp hU with rfl|h
    · exact L.final_not_removed ((L.localPlan R).U_mem i) hr
    exact L.final_not_removed ((mem_singleton.mp h) ▸ (L.localPlan R).U_mem j) hr

theorem middle_not_attach :
    ∀ i ∈ B.middleSet K sub, ¬ Laminar.Attach (T := K) C L i := by
  intro i hi
  obtain ⟨σ,_,rfl⟩ := mem_map.mp hi
  obtain ⟨R,e⟩ := σ
  rintro ⟨j,he,hn⟩
  change Fin.castAdd (zeroEdges c K).card
    ((Fintype.equivFin C.Edge) ⟨R,B.asChild sub R e⟩) = Fin.castAdd _ j at he
  have h : (Fintype.equivFin C.Edge).symm j = ⟨R,B.asChild sub R e⟩ := by
    rw [← Fin.castAdd_inj.mp he,Equiv.symm_apply_apply]
  rw [h] at hn
  exact hn (B.middle_accept sub R e)

end Reservations.Grid.Blocks
#print axioms Reservations.Grid.Blocks.middle_not_attach
