import Reservations.SoftNextValence

/-! # Chords to another component separate both local ends -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J K M : Finset (Piece n)}
  {H T : Labels q.final.card} {B : q.BlockTrees} {S : q.PriceSeed}
  {p r u v w a b : Piece n}
namespace LocalPair
variable (g : q.LocalPair H J K)
include g

theorem exit_reach (hu : u ∈ K) (hw : w ∈ J) (wk : w ∉ K)
    (ha : a ∈ K) (ne : a ≠ u) :
    ∃ p ∈ K ∩ q.terminals J, (remaining R.graph ((J.erase u).erase w)).Reachable a p := by
  have hb := (mem_filter.mp g.rel.1).2.core_biconnected
  have rw₀ := hb.erase u (component_sub g.comp hu) a (mem_erase.mpr ⟨ne,component_sub g.comp ha⟩)
    w (mem_erase.mpr ⟨fun e => wk (e.symm ▸ hu),hw⟩)
  let C := remaining R.graph ((J.erase u).erase w)
  have reach := propagate_reachable rw₀ (fun x =>
      (∃ p ∈ K ∩ q.terminals J, C.Reachable a p) ∨ x ∈ K ∧ C.Reachable a x)
    (.inr ⟨ha,Reachable.refl _⟩) (by
      rintro i j (hit|⟨hi,h⟩) E
      · exact .inl hit
      by_cases ht : i ∈ q.terminals J
      · exact .inl ⟨_,mem_inter.mpr ⟨hi,ht⟩,h⟩
      have hj := no_exit (q.ordinary_kept g.rel.1 g.base) g.comp hi ht (mem_erase.mp E.2.2).2 E.1
      have edge : C.Adj i j := ⟨E.1.1,mem_erase.mpr ⟨fun eq => wk (eq ▸ hi),E.2.1⟩,
        mem_erase.mpr ⟨fun eq => wk (eq ▸ hj),E.2.2⟩⟩
      exact .inr ⟨hj,h.trans edge.reachable⟩)
  exact reach.resolve_right (fun t => wk t.1)

theorem chord_ends (hu : u ∈ K) (ho : u ∈ q.ordinary) (hw : w ∈ J)
    (wk : w ∉ K) (edge : R.graph.Adj u w) :
    ∃ p ∈ K ∩ q.terminals J, ∃ r ∈ K ∩ q.terminals J, p ≠ r ∧
      ¬(remaining R.graph ((J.erase u).erase w)).Reachable p r := by
  have uj := component_sub g.comp hu
  obtain ⟨a,b,_,eq⟩ := card_eq_two.mp (q.ordinary_degree (mem_filter.mp g.rel.1).1 uj ho)
  have ha : a ∈ usable R.graph J u := by rw [eq]; simp
  have hb : b ∈ usable R.graph J u := by rw [eq]; simp
  have inK (x) (hx : x ∈ usable R.graph J u) :=
    g.adj_in hu (mem_usable.mp hx).1 (.inl ho) (mem_usable.mp hx).2
  have hsep := chord_separates (mem_filter.mp g.rel.1).2 uj eq hw edge (fun e => wk (inK w e))
  obtain ⟨p,hp,ap⟩ := g.exit_reach hu hw wk (inK a ha) (mem_usable.mp ha).2.1.ne.symm
  obtain ⟨r,hr,br⟩ := g.exit_reach hu hw wk (inK b hb) (mem_usable.mp hb).2.1.ne.symm
  have pr : ¬(remaining R.graph ((J.erase u).erase w)).Reachable p r :=
    fun h => hsep (ap.trans (h.trans br.symm))
  exact ⟨p,hp,r,hr,fun he => pr (he ▸ Reachable.refl _),pr⟩

theorem chord_split (hu : u ∈ K) (ho : u ∈ q.ordinary) (hw : w ∈ J)
    (wk : w ∉ K) (edge : R.graph.Adj u w)
    (hp : p ∈ K ∩ q.terminals J) (hr : r ∈ K ∩ q.terminals J) (ne : p ≠ r) :
    ¬(remaining R.graph ((J.erase u).erase w)).Reachable p r := by
  obtain ⟨a,ha,b,hb,nab,sep⟩ := g.chord_ends hu ho hw wk edge
  by_cases e : a = p
  · subst a
    rwa [← g.distinct hp hb hr nab.symm ne.symm]
  have ep := g.distinct ha hb hp nab.symm (Ne.symm e)
  have er := g.distinct hp ha hr e ne.symm
  rw [← ep,← er]
  exact fun h => sep h.symm
end LocalPair
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.LocalPair.chord_split
