import Reservations.PathNextExposed

/-!
# The two senders approach the pendant from opposite sides

If the senders still communicated after deleting the owner and its
terminal, all three owners would be exposed. The two exits of a
heavy interval rule this out. Consequently paths from the senders
to the owner enter through different heavy edges.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3900000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U W V Y X Z : Piece n}
  {H T : Labels q.final.card}

theorem exposes_three {L : Finset (Piece n)} (hw : W ∈ q.isolates J)
    (link : W ∈ q.neighbors U) (h : L.erase U ⊆ {V,Y})
    (conn : (remaining R.graph ((J.erase U).erase W)).Reachable V Y) :
    q.Exposed J L U := by
  refine ⟨W,hw,link,fun A ha B hb => ?_⟩
  have a := h ha
  have b := h hb
  rw [mem_insert,mem_singleton] at a b
  rcases a with rfl|rfl <;> rcases b with rfl|rfl
  · exact .refl _
  · exact conn
  · exact conn.symm
  · exact .refl _

theorem exposes_via_terminal {L : Finset (Piece n)}
    (hu : U ∈ J ∩ q.ordinary) (hw : W ∈ q.isolates J) (hv : V ∈ J ∩ q.ordinary) (hy : Y ∈ J ∩ q.ordinary)
    (nv : W ∈ q.neighbors V) (ny : W ∈ q.neighbors Y) (hvu : V ≠ U) (hyu : Y ≠ U)
    (foreign : ∃ Z ∈ q.isolates J, Z ≠ W ∧ Z ∈ q.neighbors U)
    (h : L.erase U ⊆ {V,Y}) : q.Exposed J L U := by
  obtain ⟨Z,hz,ne,link⟩ := foreign
  have hZ := (mem_sdiff.mp (mem_filter.mp hz).1).2
  have wU : W ≠ U := fun eq =>
    (mem_sdiff.mp (mem_filter.mp hw).1).2 (eq.symm ▸ (mem_inter.mp hu).2)
  have hW : W ∈ (J.erase U).erase Z :=
    mem_erase.mpr ⟨ne.symm,mem_erase.mpr ⟨wU,(mem_sdiff.mp (mem_filter.mp hw).1).1⟩⟩
  apply exposes_three hz link h
  have step {A} (ha : A ∈ J ∩ q.ordinary) (na : W ∈ q.neighbors A) (ne : A ≠ U) :
      (remaining R.graph ((J.erase U).erase Z)).Adj A W :=
    ⟨(q.neighbors_mem na).2,mem_erase.mpr ⟨fun e => hZ (e ▸ (mem_inter.mp ha).2),
      mem_erase.mpr ⟨ne,(mem_inter.mp ha).1⟩⟩,hW⟩
  exact (step hv nv hvu).reachable.trans (step hy ny hyu).symm.reachable

namespace Straight
variable (b : q.Straight H T J)
include b

theorem opposite (hu : U ∈ J ∩ q.ordinary) (hw : W ∈ q.isolates J)
    (link : W ∈ q.neighbors U) (hv : V ∈ J ∩ q.ordinary) (hy : Y ∈ J ∩ q.ordinary)
    (vu : V ≠ U) (yu : Y ≠ U) (vy : V ≠ Y)
    (nv : W ∈ q.neighbors V) (ny : W ∈ q.neighbors Y)
    (fv : ∃ Z ∈ q.isolates J, Z ≠ W ∧ Z ∈ q.neighbors V)
    (fy : ∃ Z ∈ q.isolates J, Z ≠ W ∧ Z ∈ q.neighbors Y) :
    ¬ (remaining R.graph ((J.erase U).erase W)).Reachable V Y := by
  intro conn
  let L := ({U,V,Y} : Finset (Piece n))
  have sub : L ⊆ J ∩ q.ordinary :=
    insert_subset hu (insert_subset hv (singleton_subset_iff.mpr hy))
  have h := b.exposed_le sub (by
    intro A ha
    simp only [L,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact exposes_three hw link (by intro X hx; simp only [L,mem_erase,mem_insert,mem_singleton] at hx ⊢; tauto) conn
    · exact exposes_via_terminal hv hw hu hy link ny vu.symm vy.symm fv
        (by intro X hx; simp only [L,mem_erase,mem_insert,mem_singleton] at hx ⊢; tauto)
    exact exposes_via_terminal hy hw hu hv link nv yu.symm vy fy
      (by intro X hx; simp only [L,mem_erase,mem_insert,mem_singleton] at hx ⊢; tauto))
  simp [L,vu.symm,yu.symm,vy] at h

theorem side (hu : U ∈ J ∩ q.ordinary) (hv : V ∈ J ∩ q.ordinary)
    (vu : V ≠ U) :
    ∃ X ∈ J, (q.indexed H).Adj U X ∧
      (remaining (q.indexed H) (J.erase U)).Reachable V X := by
  have hr := b.heavy_connected hv (mem_inter.mp hu).1
    (fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_inter.mp hu).2)
  obtain ⟨X,hx,adj,r⟩ := neighbor_of_reachable (q.indexed H) J
    (mem_erase.mpr ⟨vu,(mem_inter.mp hv).1⟩) hr
  exact ⟨X,(mem_erase.mp hx).2,adj,r⟩

theorem different_sides (hw : W ∈ q.isolates J)
    (hs : ¬ (remaining R.graph ((J.erase U).erase W)).Reachable V Y)
    (hv : (remaining (q.indexed H) (J.erase U)).Reachable V X)
    (hy : (remaining (q.indexed H) (J.erase U)).Reachable Y Z) : X ≠ Z := by
  intro eq
  subst Z
  refine hs ((hv.trans hy.symm).mono ?_)
  intro A B h
  have ha : A ≠ W := by rintro rfl; exact q.isolate_no_heavy b.g.rel.1 b.base hw h.1
  have hb : B ≠ W := by rintro rfl; exact q.isolate_no_heavy b.g.rel.1 b.base hw h.1.symm
  exact ⟨q.indexed_le (b.tree.sub.trans (q.block_sub J)) (q.indexed_mono b.keeps h.1),
    mem_erase.mpr ⟨ha,h.2.1⟩,mem_erase.mpr ⟨hb,h.2.2⟩⟩

end Straight
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Straight.opposite
#print axioms Reservations.Bands.Region.Schedule.Straight.different_sides
