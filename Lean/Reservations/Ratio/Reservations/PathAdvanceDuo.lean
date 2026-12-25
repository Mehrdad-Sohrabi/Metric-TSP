import Reservations.PathAdvancePayment

/-! # Every branch of a double owner can be tested at the remaining price -/
noncomputable section
namespace Reservations.Bands.Region.Schedule.MissBatch
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V Z : Piece n}
  {H T : Labels q.final.card} (M : q.MissBatch H T J)

theorem double_branch (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ M.doubles)
    (hz : Z ∈ q.ordinary) (he : (q.indexed T).Adj U Z) :
    M.due U - (Column.f:ℝ) ≤ q.testCredit U Z := by
  have ho := M.sub (M.double_sub hu)
  obtain ⟨e,f,ne,h⟩ := M.pair hu
  have all : M.fiber U = q.linksAt H U := by
    have sub : M.fiber U ⊆ q.linksAt H U := by
      intro i hi
      exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hi).1).1,
        by rw [(M.assigned hi).labelEq];simp⟩
    refine eq_of_subset_of_card_le sub ?_
    rw [h,card_pair ne]
    exact q.ordinary_small M.path.g.rel.1 M.path.base (mem_inter.mp ho).1 (mem_inter.mp ho).2
  have hj : Z ∈ J := by
    obtain ⟨a,b,rfl,rfl,hadj⟩ := he
    exact (q.block_mem.mp (M.path.tree.sub (edgeGraph_adj.mp hadj).1)).2.2
  have hh := M.path.no_extra ho hj (fun h' => (mem_sdiff.mp (mem_filter.mp h').1).2 hz) he
  have mem : q.strand U Z ∈ M.fiber U := by
    rw [all]
    exact mem_filter.mpr ⟨(strand_adj hh).1,by rw [(strand_adj hh).2];simp⟩
  have goal {g k} (diff : g ≠ k) (two : M.fiber U = {g,k}) (first : g = q.strand U Z) :
      M.due U - (Column.f:ℝ) ≤ q.testCredit U Z := by
    have hg : g ∈ M.fiber U := by rw [two];simp
    have hk : k ∈ M.fiber U := by rw [two];simp
    have a := (M.assigned hg).toArrowMiss
    have b := (M.assigned hk).toArrowMiss
    have tip : M.tip g = Z := by
      have ht := a.labelEq.symm.trans ((congrArg (Sym2.map q.U) first).trans (strand_adj hh).2)
      rcases Sym2.eq_iff.mp ht with h'|h'
      · exact h'.2
      exact h'.2.trans h'.1
    have pos : 0 < face x U (M.tip g)-surcharge x (M.tip g)-q.loss U := by
      have hn : face x U (M.tip k)-surcharge x (M.tip k)-q.loss U < M.due U :=
        lt_of_not_ge fun h' => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨M.double_sub hu,k,hk,h'⟩)
      rw [M.fee_pair diff two] at hn
      linarith only [hn]
    have cap : pairSum x U (M.tip g) ≤ 1 := by
      by_contra! hbig
      rw [face,min_eq_left hbig.le] at pos
      linarith only [pos,surcharge_nn (x:=x) (M.tip g),
        q.loss_nn hx (q.ordinary_final (mem_inter.mp ho).2)]
    have hh' := q.raw_deficit hx hq M.path.g.rel.1 b.owner b.usable_link
    rw [M.fee_pair diff two,face,min_eq_right cap,← tip,testCredit]
    linarith only [hh',surcharge_nn (x:=x) (M.tip g)]
  rw [h,mem_insert,mem_singleton] at mem
  rcases mem with r|r
  · exact goal ne h r.symm
  exact goal ne.symm (h.trans (pair_comm _ _)) r.symm

end Reservations.Bands.Region.Schedule.MissBatch
#print axioms Reservations.Bands.Region.Schedule.MissBatch.double_branch
