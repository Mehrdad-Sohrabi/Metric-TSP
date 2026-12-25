import Reservations.PathAdvanceEndRanks

/-! # Apply both ranks to all unmarked stars on the same forest -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H S T : Labels q.final.card} {e : Label q.final.card}

theorem maximal_assignments (hj : q.relevant J) :
    ∃ (S : Labels q.final.card) (_ : q.Assignments J S) (p : Piece n → Piece n),
      (∀ W, p W ∈ J ∩ q.ordinary) ∧
      (∀ W, ∀ U ∈ J ∩ q.ordinary, q.bond q.F U W ≤ q.bond q.F (p W) W) ∧
      (∑ W ∈ q.isolates J \ q.marked J, mixedDebt (q.bond q.F (p W) W)) =
      (∑ e ∈ S, mixedDebt (Incidence.mass x q.U e)) := by
  choose p hp top using fun W => exists_max_image (J ∩ q.ordinary)
    (fun U => q.bond q.F U W) hj.2.1
  let I := q.isolates J \ q.marked J
  let F := I.filter fun W => (q.indexed q.F).Adj (p W) W
  let g := fun W => q.strand (p W) W
  have data (W) (hw : W ∈ F) : g W ∈ q.F ∧ Sym2.map q.U (g W) = s(p W,W) :=
    strand_adj (mem_filter.mp hw).2
  have inJ (W) (hw : W ∈ I) : W ∈ J := (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hw).1).1).1
  have no (W) (hw : W ∈ I) : W ∉ q.ordinary :=
    (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hw).1).1).2
  have inj : Set.InjOn g F := by
    intro U hu V hv eq
    have h := congrArg (Sym2.map q.U) eq
    rw [(data U hu).2,(data V hv).2] at h
    rcases Sym2.eq_iff.mp h with e|e
    · exact e.2
    exact (no V (mem_filter.mp hv).1 (e.1 ▸ (mem_inter.mp (hp U)).2)).elim
  refine ⟨F.image g,⟨I,p,?_,fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).1,
    fun _ h => (mem_sdiff.mp h).2,fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2,
    fun W _ => (mem_inter.mp (hp W)).2,?_⟩,p,hp,top,?_⟩
  · intro e he
    obtain ⟨W,hw,rfl⟩ := mem_image.mp he
    refine mem_filter.mpr ⟨(data W hw).1,fun i hi => ?_⟩
    have h : q.U i ∈ Sym2.map q.U (g W) := Sym2.mem_map.mpr ⟨_,hi,rfl⟩
    rw [(data W hw).2,Sym2.mem_iff] at h
    exact h.elim (fun e => e.symm ▸ (mem_inter.mp (hp W)).1)
      (fun e => e.symm ▸ inJ W (mem_filter.mp hw).1)
  · rintro _ _ ⟨i,j,rfl,rfl,adj⟩
    obtain ⟨W,hw,eq⟩ := mem_image.mp (edgeGraph_adj.mp adj).1
    have h := congrArg (Sym2.map q.U) eq
    rw [(data W hw).2,Sym2.map_mk] at h
    rcases Sym2.eq_iff.mp h with h|h
    · rw [← h.1,← h.2]
      exact .inr ⟨(mem_filter.mp hw).1,rfl⟩
    rw [← h.1,← h.2]
    exact .inl ⟨(mem_filter.mp hw).1,rfl⟩
  rw [sum_image inj]
  refine Eq.trans (sum_subset (show F ⊆ I from filter_subset _ _) ?_).symm ?_
  · intro W hw hn
    have absent : ¬(q.indexed q.F).Adj (p W) W := fun h => hn (mem_filter.mpr ⟨hw,h⟩)
    rw [bond,ite_eq_right absent]
    norm_num [mixedDebt]
  exact sum_congr rfl fun W hw => by
    rw [bond,ite_eq_left (mem_filter.mp hw).2,q.oriented_mass (data W hw).2]

namespace BranchBatch.TracePlan
variable {B : q.BlockTrees} {N : q.BranchBatch (B.heavy J) T J} (C : N.TracePlan)

theorem end_forest (hx : x ∈ subtourLP n) (hq : q.Full)
    (many : 2 ≤ (q.isolates J \ q.marked J).card) :
    (∑ W ∈ q.isolates J, C.combined W) + q.allMarks J +
      0.332*(∑ W ∈ q.isolates J ∩ q.marked J, q.height J W) ≤
    B.completionCap J + q.directBudget J + 0.305*(q.spare (B.heavy J) J:ℝ) + 0.3*q.endHeight J := by
  have hj := N.path.rel
  obtain ⟨S,g,p,_,top,eq⟩ := maximal_assignments hj
  have paid := Orientation.lifted_integral hx hq hj N.path.base (B.best _ (mem_filter.mp hj.1).1) many g
  rw [← eq] at paid
  have stars : (∑ W ∈ q.isolates J \ q.marked J, C.combined W) ≤
      ∑ W ∈ q.isolates J \ q.marked J, mixedDebt (q.bond q.F (p W) W) :=
    sum_le_sum fun W hw => le_min
      (C.combined_cap (mem_sdiff.mp hw).1 (q.bond_nn hx ..) (top W))
      (C.combined_peak (mem_sdiff.mp hw).1 (q.bond_nn hx ..) (top W))
  rw [← sum_inter_add_sum_sdiff (q.isolates J) (q.marked J)]
  unfold BlockTrees.completionCap
  linarith only [stars,C.mixed_height hx hq,paid]

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.end_forest
