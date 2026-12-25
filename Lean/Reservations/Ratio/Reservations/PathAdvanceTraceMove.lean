import Reservations.PathAdvanceTraceTight

/-!
# A tight unmarked isolate must admit a cheap reattachment or a rebate

The witness is one of the two charging vertices. It belongs to the
same heavy component, and has a second distinct pendant chord. Its
edge rate is already the one used by the actual price run.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

namespace PriceRun
open Paths.Price (Λ)
variable {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (N : q.BranchBatch (B.heavy J) (q.portion P.tree J) J)

def CheapLeaf (W : Piece n) : Prop :=
  ∃ U V, N.Pressed U W ∧ q.PendingLeaf (B.heavy J) (q.portion P.tree J) J U W ∧
    V ∈ N.traceSenders W ∧ q.SecondChord J U W V ∧
    (remaining (q.indexed (B.heavy J)) J).Reachable V U ∧
    P.linkRate V W - P.linkRate U W < (Column.v:ℝ)*Λ

def cheapLeaves := N.tightLeaves.filter (P.CheapLeaf N)

theorem cheap_or_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (zero : q.cycles J = 0) (hw : W ∈ N.tightLeaves) (no : ¬P.CheapLeaf N W) :
    (Column.v:ℝ)*0.019071 ≤ P.alternativeSum J W := by
  obtain ⟨wi,tight,_⟩ := mem_filter.mp hw
  obtain ⟨U,h⟩ := N.pressure hx wi (N.unmet_of_plus hx wi tight)
  have pending := h.pending hx hq tight
  have old : W ∈ q.neighbors U := mem_filter.mpr
    ⟨q.blocks.sub _ (mem_filter.mp N.path.rel.1).1 (mem_erase.mp h.terminal_mem).2,
      N.path.block_tree h.attached⟩
  obtain ⟨V,Y,ne,eq⟩ := card_eq_two.mp h.two
  have hv : V ∈ N.traceSenders W := by rw [eq];simp
  have hy : Y ∈ N.traceSenders W := by rw [eq];simp
  have mass := (h.short_bounds hx tight).2.1
  rw [BranchBatch.externalMass,eq,sum_pair ne] at mass
  have costly (X) (send : X ∈ N.traceSenders W) :
      (Column.v:ℝ)*Λ ≤ P.linkRate X W - P.linkRate U W :=
    le_of_not_gt fun low => no ⟨U,X,h,pending,send,h.choices send,h.same_tree send,low⟩
  exact P.trace_expensive_pair hx hs N.path zero (h.same_tree hv) (h.same_tree hy)
    h.regular wi old (h.choices hv).1 (h.choices hy).1 ne (mem_filter.mp hv).2
    (mem_filter.mp hy).2 mass (costly V hv) (costly Y hy)

theorem costly_total (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (zero : q.cycles J = 0) :
    ((N.tightLeaves \ P.cheapLeaves N).card:ℝ) * ((Column.v:ℝ)*0.019071) ≤ P.rebateAt J := by
  have sub : N.tightLeaves \ P.cheapLeaves N ⊆ q.isolates J :=
    sdiff_subset.trans (filter_subset _ _)
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum ?_) (P.alternativeSum_le hx sub)
  intro W hw
  exact P.cheap_or_paid N hx hq hs zero (mem_sdiff.mp hw).1
    (fun h => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1,h⟩))

theorem cheap_movable (hw : W ∈ P.cheapLeaves N) :
    W ∉ q.marked J ∧ P.Movable J W := by
  obtain ⟨tight,U,V,_,p,_,second,_,low⟩ := mem_filter.mp hw
  exact ⟨(mem_filter.mp tight).2.2,U,V,p,second,low⟩

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.costly_total
