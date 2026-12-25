import Reservations.PathLocalTree

/-! # Uniqueness of a positive direction at a test vertex -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

def testCredit (U V : Piece n) := 1 - q.loss U - pairSum x U V

theorem witness_neighbors (hj : J ∈ q.blocks.blocks) (hu : U ∈ J)
    (ho : U ∈ q.ordinary) : q.neighbors U ⊆ J := by
  have hc := (mem_filter.mp (mem_filter.mp ho).1).2.2.1
  exact fun _ h => q.blocks.absorb J hj U hu hc _ (q.neighbors_mem h).1 (q.neighbors_mem h).2

theorem single_credit (hx : x ∈ subtourLP n)
    (hj : J ∈ q.blocks.blocks) (ho : U ∈ q.ordinary)
    (a : Interior R.graph (q.indexed H) J U V S)
    (b : Interior R.graph (q.indexed H) J U W K)
    (ta : Testable R.graph (q.indexed H) J U V S)
    (tb : Testable R.graph (q.indexed H) J U W K)
    (ha : 0 < q.testCredit U V) (hb : 0 < q.testCredit U W) : V = W := by
  by_contra ne
  have ws : W = S := by
    have h : W ∈ usable R.graph J U := by rw [b.full]; simp
    rw [a.full,mem_insert,mem_singleton] at h
    exact h.resolve_left (Ne.symm ne)
  have kv : K = V := by
    have h : V ∈ usable R.graph J U := by rw [a.full]; simp
    rw [b.full,mem_insert,mem_singleton] at h
    exact (h.resolve_left ne).symm
  subst W K
  have hs : q.neighbors U = {V,S} := by
    have sub := q.witness_neighbors hj a.inside ho
    apply Subset.antisymm
    · intro Z hz
      rw [mem_insert,mem_singleton]
      exact a.both ta tb Z (sub hz) (q.neighbors_mem hz).2
    rw [← a.full]
    intro Z hz
    have hm := mem_usable.mp hz
    exact mem_filter.mpr ⟨q.blocks.sub J hj hm.1,hm.2.1⟩
  have hu := q.blocks.sub J hj a.inside
  have hl : 0 ≤ q.loss U := sub_nonneg.mpr (q.link_budget hx hu)
  have eq : q.loss U = cutSum x U - (pairSum x U V + pairSum x U S) := by
    have hh : q.loss U = cutSum x U - ∑ Z ∈ q.neighbors U, pairSum x U Z := rfl
    rw [hh,hs,sum_pair a.different]
  unfold testCredit at ha hb
  linarith only [ha,hb,hl,eq,R.child_excess hx (q.final_sub hu)]

end Reservations.Bands.Region.Schedule
