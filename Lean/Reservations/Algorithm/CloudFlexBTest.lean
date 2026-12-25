import CloudFlexBStays

/-! # A usable adjacency is decided by the other neighbors -/

noncomputable section
namespace Reservations.Paper.Basis
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Paths.Graphic SimpleGraph
open Exposure Bands Residual
set_option maxHeartbeats 2200000
set_option maxRecDepth 8400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    (q : Region.Schedule R R.children) {J : Finset (Piece n)} {U V : Piece n}

def CanUse (U V : Piece n) : Prop :=
  R.graph.Adj U V ∧ ∀ a ∈ q.final.erase V, R.graph.Adj U a →
    ∀ b ∈ q.final.erase V, R.graph.Adj U b →
      (remaining R.graph ((q.final.erase V).erase U)).Reachable a b

def nextTo (U : Piece n) := q.final.filter (CanUse q U)

theorem neighborhood (hu : U ∈ q.contributes)
    (hj : J ∈ q.blocks.blocks) (hb : Biconnected R.graph J) (hi : U ∈ J) :
    nextTo q U = usable R.graph J U := by
  have sa := q.blocks.sub _ hj
  have all := q.blocks.absorb J hj U hi (mem_filter.mp hu).2.2.1
  ext V
  rw [nextTo,mem_filter,mem_usable]
  constructor
  · rintro ⟨hv,adj,reach⟩
    have hvJ := all _ hv adj
    refine ⟨hvJ,adj,?_⟩
    intro a ha b hb'
    obtain ⟨c,hc,hUc,hac⟩ := hb.touch hi hvJ adj.ne ha
    obtain ⟨e,he,hUe,hbe⟩ := hb.touch hi hvJ adj.ne hb'
    have left (w) (hw : w ∈ (J.erase U).erase V) : w ∈ q.final.erase V :=
      mem_erase.mpr ⟨(mem_erase.mp hw).1,sa (mem_erase.mp (mem_erase.mp hw).2).2⟩
    have hce := reach c (left c hc) hUc e (left e he) hUe
    have sub : (q.final.erase V).erase U ⊆ q.final :=
      (erase_subset _ _).trans (erase_subset _ _)
    have mid := stays q hj sub (mem_erase.mp (mem_erase.mp hc).2).2
      (mem_erase.mp (mem_erase.mp he).2).2 hce
    have eq : J ∩ ((q.final.erase V).erase U) = (J.erase U).erase V := by
      ext w
      simp only [mem_inter,mem_erase]
      by_cases hw : w ∈ J
      · simp [hw,sa hw,and_comm]
      simp [hw]
    rw [eq] at mid
    exact hac.trans (mid.trans hbe.symm)
  rintro ⟨hv,adj,conn⟩
  refine ⟨sa hv,adj,?_⟩
  intro a ha ea b hb eb
  have left {w} (hw : w ∈ q.final.erase V) (ew : R.graph.Adj U w) :
      w ∈ (J.erase U).erase V := mem_erase.mpr ⟨(mem_erase.mp hw).1,
    mem_erase.mpr ⟨ew.ne.symm,all _ (mem_erase.mp hw).2 ew⟩⟩
  have r := conn _ (left ha ea) _ (left hb eb)
  rw [erase_right_comm]
  exact r.mono (remaining_mono _ (erase_subset_erase _ (erase_subset_erase _ sa)))

theorem ordinary_iff (hu : U ∈ q.contributes) :
    U ∈ q.ordinary ↔ q.loss U ≤ (Column.theta : ℝ) ∧ (nextTo q U).card = 2 := by
  rw [Region.Schedule.ordinary,mem_filter,and_iff_right hu]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨J,hJ,hb,hi,hc⟩
    rw [neighborhood q hu hJ hb hi]
    exact hc
  intro h
  obtain ⟨J,hJ,hb,hi⟩ := (mem_filter.mp hu).2.1
  exact ⟨J,hJ,hb,hi,by rw [← neighborhood q hu hJ hb hi];exact h⟩

theorem heavy_iff (i j : Fin q.final.card) :
    s(i,j) ∈ q.heavyEdges ↔
    (q.U i ∈ q.ordinary ∧ q.U j ∈ nextTo q (q.U i)) ∨
    (q.U j ∈ q.ordinary ∧ q.U i ∈ nextTo q (q.U j)) := by
  have forward {a b : Fin q.final.card} (ha : q.U a ∈ q.ordinary)
      (hb : q.U b ∈ nextTo q (q.U a)) : s(a,b) ∈ q.heavyEdges := by
    have hc := (mem_filter.mp ha).1
    obtain ⟨J,hJ,hbi,hi⟩ := (mem_filter.mp hc).2.1
    have edge := q.mem_F.mpr (mem_filter.mp hb).2.1
    rw [neighborhood q hc hJ hbi hi] at hb
    exact mem_filter.mpr ⟨edge,a,b,rfl,ha,J,hJ,hbi,hi,hb⟩
  constructor
  · intro h
    obtain ⟨_,a,b,eq,ha,J,hJ,hbi,hi,hb⟩ := mem_filter.mp h
    rw [← neighborhood q (mem_filter.mp ha).1 hJ hbi hi] at hb
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨ha,hb⟩
    exact .inr ⟨ha,hb⟩
  rintro (⟨ha,hb⟩|⟨ha,hb⟩)
  · exact forward ha hb
  rw [Sym2.eq_swap]
  exact forward ha hb

end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.heavy_iff
#print axioms Reservations.Paper.Basis.ordinary_iff

