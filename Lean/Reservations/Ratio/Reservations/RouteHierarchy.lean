import Reservations.PathRegional

/-! # Gluing the levels using the cheapest edge of a cut -/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Route Region.Schedule
open RecursiveTSP.Pricing
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R S : Region d}
  {U V W A : Piece n} {e : Label n} {w : Vec n} {G : Edges n}

def freeKit (c : Vec n) : Kit n := (((edgeFinset n).filter fun e => c e = 0).val,0)

theorem mem_free : e ∈ (freeKit c).1 ↔ e ∈ edgeFinset n ∧ c e = 0 := by
  simp [freeKit]

theorem free_safe (c : Vec n) : Clean (freeKit c) :=
  clean_no_test (fun _ he => (mem_filter.mp (mem_free.mp he).1).2)

theorem free_cost (c x : Vec n) : Charge c c x (freeKit c) = 0 := by
  rw [freeKit,charge_no_test]
  change (∑ e ∈ (edgeFinset n).filter (fun i => c i = 0), c e) = 0
  exact sum_eq_zero fun _ he => (mem_filter.mp he).2

theorem Cell.avoids {i : ℤ} (h : d.Cell i U)
    (he : e ∈ edgeFinset n) (hc : c e < d.s i) : e ∉ cutEdges U := by
  intro hx
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_cutEdges_iff''.mp hx
  have hh : (edgeGraph (d.F i)).Adj u v :=
    edgeGraph_adj.mpr ⟨mem_filter.mpr ⟨he,hc⟩,mt Sym2.mk_isDiag_iff.mpr (mem_filter.mp he).2⟩
  exact (mem_compl.mp hv) (h.absorb hu hh.reachable)

theorem Cell.whole {i : ℤ} (h : d.Cell i U)
    (hc : ∀ e ∈ cutEdges A, d.s i ≤ c e) : Flat A U := by
  intro u hu v hv
  refine propagate_reachable (h.reach hu hv) (fun w => u ∈ A ↔ w ∈ A) Iff.rfl ?_
  intro a b ha he
  exact ha.trans (flat_of_no_cross _ _ (fun h =>
    not_lt_of_ge (hc _ h) (mem_filter.mp (edgeGraph_adj.mp he).1).2))

theorem all_flat (d : Bands c x) (hc : IsMetric c)
    (hz : Passed A (freeKit c)) (hr : ∀ R : d.Region, Joined R A) : Flat A univ := by
  have empty : ∀ e, e ∉ cutEdges A := by
    intro i hi
    obtain ⟨e,he,hmin⟩ := (cutEdges A).exists_min_image c ⟨i,hi⟩
    have hm := cutEdges_subset_edgeFinset'' _ he
    have pos : 0 < c e := (hc.nonneg e).lt_of_ne (fun h => hz.1 e (mem_free.mpr ⟨hm,h.symm⟩) he)
    obtain ⟨hl,ht⟩ := d.index_spec e pos
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_cutEdges_iff''.mp he
    let j := d.index s(u,v)
    let P := compVerts ((edgeGraph (d.F (j+1))).connectedComponentMk u)
    let V := compVerts ((edgeGraph (d.F j)).connectedComponentMk u)
    have hp : d.Cell (j+1) P := ⟨_,rfl⟩
    have hV : d.Cell j V := ⟨_,rfl⟩
    have huP : u ∈ P := mem_compVerts.mpr rfl
    have huV : u ∈ V := mem_compVerts.mpr rfl
    have hh : (edgeGraph (d.F (j+1))).Adj u v :=
      edgeGraph_adj.mpr ⟨mem_filter.mpr ⟨hm,ht⟩,mt Sym2.mk_isDiag_iff.mpr (mem_filter.mp hm).2⟩
    have hvP := hp.absorb huP hh.reachable
    have small : ∀ e ∈ cutEdges A, d.s j ≤ c e := fun _ h => hl.trans (hmin _ h)
    have strict : V ⊂ P := ⟨hV.mono hp (by omega) huV huP,fun le =>
      mem_compl.mp hv ((hV.whole small _ huV _ (le hvP)).mp hu)⟩
    let R : d.Region := ⟨j,P,hp,V,hV,strict⟩
    have H := hr R (fun _ h => (R.mem_children.mp h).1.whole small)
    exact mem_compl.mp hv ((H _ huP _ hvP).mp hu)
  exact fun u _ v _ => flat_of_no_cross _ _ (empty s(u,v))

theorem smaller_flat (h : U ∈ R.children) (hne : R ≠ S)
    (hl : S.level ≤ R.level) : Flat U S.P := by
  by_cases hd : Disjoint U S.P
  · exact flat_of_apart hd
  obtain ⟨v,hv,hw⟩ := not_disjoint_iff.mp hd
  rcases hl.eq_or_lt with eq|lt
  · exact (disjoint_left.mp (Region.disjoint eq.symm hne) ((R.mem_children.mp h).2 hv) hw).elim
  exact flat_of_in (S.upper.mono (R.mem_children.mp h).1 (by omega) hw hv)

end Reservations.Bands
