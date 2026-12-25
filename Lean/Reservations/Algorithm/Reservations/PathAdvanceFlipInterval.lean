import Reservations.PathAdvanceFlipReturn

/-!
# Reverse intervals share the same free interior losses

An exceptional assignment at an interior vertex would have to
point to a terminal endpoint of the interval. That endpoint is
unblocked and hence a leaf, making the assignment eligible.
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

namespace BranchBatch.TracePlan
variable {M : q.BranchBatch H T J} (A : M.TracePlan)

theorem return_interval (hu : U ∈ A.reversals) :
    ∃ Z I, q.TwinSegment J (A.peer U) U Z I ∧ U ∉ I ∧ I ⊆ M.free ∧
      ¬q.barrier H T J Z ∧ ∀ V ∈ I, M.OpenTrace U V ∧ U ≠ V ∧
        ¬q.barrier H T J V ∧ A.peer U ∉ M.claimants := by
  have clean : ¬q.traceObstruction H T J (A.peer U) U := by
    rintro ⟨Z,hz,zu,zi,V,v,bad⟩
    obtain ⟨_,_,bar,_,vo,_⟩ := (A.return_open hu hz zu zi).2 V v
    exact bad.elim (fun h => h vo) (fun h => bar (.inl h))
  obtain ⟨Z,I,s,out,inside⟩ := (A.reverse hu).segment clean
  obtain ⟨good,walk⟩ := A.return_open hu s.supported s.not_start s.apart
  refine ⟨Z,I,s,out,?_,good,fun V hv => ?_⟩
  · intro V hv
    refine mem_sdiff.mpr ⟨s.inside hv,?_⟩
    intro owner
    obtain ⟨e,he⟩ := (mem_filter.mp owner).2
    have a := M.assigned he
    apply (walk V (inside V hv).1).2.2.2.2.2
    refine mem_filter.mpr ⟨owner,e,he,(inside V hv).2,?_⟩
    have near := q.usable_neighbors (q.blocks.sub _ (mem_filter.mp M.path.rel.1).1) _ a.usable_link
    rcases mem_insert.mp (s.closed V hv near) with eq|h
    · exact .inl (eq.symm ▸ (mem_filter.mp hu).2.1)
    rcases mem_insert.mp h with eq|h
    · by_cases o : M.tip e ∈ q.ordinary
      · exact .inl o
      have term : M.tip e ∈ q.terminals J := mem_sdiff.mpr ⟨eq.symm ▸ s.tip,o⟩
      have bar : ¬q.barrier H T J (M.tip e) := eq.symm ▸ good
      have low : q.valence H (M.tip e) ≤ 1 := Nat.le_of_not_gt fun d => bar (.inr ⟨term,d⟩)
      rw [q.neighbor_valence (M.path.base.sub.trans inter_subset_right)] at low
      have vj := (mem_inter.mp a.owner).1
      exact .inr ⟨⟨term,(eq_of_subset_of_card_le (singleton_subset_iff.mpr
        (mem_filter.mpr ⟨vj,a.adj.symm⟩)) (by rw [card_singleton];exact low)).symm⟩,
        fun m => bar (.inl m)⟩
    exact .inl (mem_inter.mp (s.inside h)).2
  obtain ⟨op,ne,bar,no,_⟩ := walk V (inside V hv).1
  exact ⟨op,ne,bar,no⟩

structure ReturnPlan where
  far : Piece n → Piece n
  inside : Piece n → Finset (Piece n)
  segment : ∀ U ∈ A.reversals, q.TwinSegment J (A.peer U) U (far U) (inside U)
  outside : ∀ U ∈ A.reversals, U ∉ inside U
  free : ∀ U ∈ A.reversals, inside U ⊆ M.free
  clear : ∀ U ∈ A.reversals, ¬q.barrier H T J (far U)
  via : ∀ U ∈ A.reversals, ∀ V ∈ inside U, M.OpenTrace U V ∧ U ≠ V ∧
    ¬q.barrier H T J V ∧ A.peer U ∉ M.claimants

theorem has_return : Nonempty A.ReturnPlan := by
  choose! z I hI out free good via using fun U (hu : U ∈ A.reversals) => A.return_interval hu
  exact ⟨z,I,hI,out,free,good,via⟩

namespace ReturnPlan
variable {A} (B : A.ReturnPlan)

def passing (V) := A.reversals.filter fun U => V ∈ B.inside U
def cost (U) := q.tipDebit (insert (A.peer U) (B.inside U)) (B.far U)
def support (U) := insert (A.peer U) (B.inside U)

theorem passing_two (V) : (B.passing V).card ≤ 2 := by
  refine M.approach_two (Z:=V) ?_
  intro U hu
  obtain ⟨op,ne,bar,_⟩ := B.via U (mem_filter.mp hu).1 V (mem_filter.mp hu).2
  exact ⟨op,ne,bar⟩

end ReturnPlan
end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.ReturnPlan.passing_two
