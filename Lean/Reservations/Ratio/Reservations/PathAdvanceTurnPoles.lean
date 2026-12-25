import Reservations.PathAdvanceTurnAttach

/-!
# Paying both poles before adding the remaining isolates

An unmarked neighbor costs at most 0.0191 and is paid with the pole.
At a marked neighbor, add a second edge. The two edges pay all three
marks if necessary. The sides at opposite poles are disjoint.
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

namespace MissBatch.Intervals
variable {B : q.BlockTrees} {M : q.MissBatch (B.heavy J) T J} (A : M.Intervals)

theorem patch_cost (hx : x ∈ subtourLP n) (hq : q.Full)
    (hp : P ∈ q.marked J) (hy : Y ∈ q.poleSide J W P) (py : Y ∈ usable R.graph J P)
    (ym : Y ∈ q.marked J) (hz : Z ∈ q.poleSide J W P) (yz : Z ∈ usable R.graph J Y) :
    q.turnMark J P + A.turnNet Y + A.turnNet Z ≤
      min 1 (pairSum x P Y) + min 1 (pairSum x Y Z) := by
  have hj := M.path.g.rel.1
  obtain ⟨yi,fy,_⟩ := mem_filter.mp hy
  obtain ⟨zi,fz,_⟩ := mem_filter.mp hz
  by_cases zm : Z ∈ q.marked J
  · have yp := usable_symm (mem_filter.mp hp).1 py
    have zy := usable_symm (mem_filter.mp ym).1 yz
    have c₁ := A.untouched_paid hx hq ym yi fy yp
    have c₂ := A.untouched_paid hx hq zm zi fz zy
    rw [pairSum_comm] at c₁ c₂
    linarith only [c₁,c₂,turnMark_ceiling hx hq hj hp]
  linarith only [turnMark_spare hx hq hj hp py,A.untouched_paid hx hq ym yi fy yz,
    A.untouched_low hx zi fz zm]

theorem pole_patch (hx : x ∈ subtourLP n) (hq : q.Full)
    (wi : W ∈ q.isolates J) (hw : ¬q.noOrdinaryTouch J W)
    (hp : P ∈ q.twoTerminals J) (F : TurnForest B J I H)
    (cover : q.poleSide J W P ⊆ I) :
    ∃ (K : Finset (Piece n)) (D : Labels q.final.card), TurnForest B J K D ∧
      (∀ X ∈ I, X ∉ q.poleSide J W P → X ∈ K) ∧
      B.turnCap J H + (∑ U ∈ I, A.turnNet U) + q.turnMark J P ≤
        B.turnCap J D + ∑ U ∈ K, A.turnNet U := by
  by_cases pm : P ∈ q.marked J
  case neg =>
    refine ⟨I,H,F,fun _ h _ => h,?_⟩
    rw [turnMark,ite_eq_right pm,add_zero]
  obtain ⟨Y,hy,py⟩ := M.path.first_free hp pm wi hw
  have pj := (mem_sdiff.mp (mem_twoTerminals hp)).1
  have out : P ∉ I := fun h => (mem_sdiff.mp hp).2 (F.pool h)
  have yI := cover hy
  obtain ⟨D,f,one⟩ := F.extend pj out yI (mem_usable.mp py).2.1
  have keep (X) (hX : X ∈ I) (no : X ∉ q.poleSide J W P) :
      X ∈ I.erase Y := mem_erase.mpr ⟨fun e => no (e.symm ▸ hy),hX⟩
  rw [← add_sum_erase _ _ yI]
  by_cases ym : Y ∈ q.marked J
  case neg =>
    refine ⟨_,_,f,keep,?_⟩
    have low := A.untouched_low hx (mem_filter.mp hy).1 (mem_filter.mp hy).2.1 ym
    linarith only [one,low,turnMark_spare hx hq M.path.g.rel.1 pm py]
  obtain ⟨Z,hz,yz⟩ := M.path.next_free hp wi hw hy py ym
  have zI : Z ∈ I.erase Y := mem_erase.mpr ⟨(mem_usable.mp yz).2.1.ne.symm,cover hz⟩
  obtain ⟨D',f',two⟩ := f.extend (mem_usable.mp py).1 (notMem_erase _ _) zI
    (mem_usable.mp yz).2.1
  refine ⟨_,_,f',?_,?_⟩
  · exact fun X hX no => mem_erase.mpr ⟨fun e => no (e.symm ▸ hz),keep X hX no⟩
  rw [← add_sum_erase _ _ zI]
  linarith only [one,two,A.patch_cost hx hq pm hy py ym hz yz]

theorem attach_poles (hx : x ∈ subtourLP n) (hq : q.Full)
    (wi : W ∈ q.isolates J) (hw : ¬q.noOrdinaryTouch J W)
    (F : TurnForest B J I H) {S : Finset (Piece n)} (poles : S ⊆ q.twoTerminals J)
    (cover : ∀ P ∈ S, q.poleSide J W P ⊆ I) :
    B.turnCap J H + (∑ U ∈ I, A.turnNet U) + (∑ P ∈ S, q.turnMark J P) ≤
      B.completionCap J := by
  induction S using Finset.induction_on generalizing I H with
  | empty =>
    rw [sum_empty,add_zero]
    exact A.attach_remaining hx hq F
  | @insert P S no ih =>
    have hp := poles (mem_insert_self P S)
    have sub := subset_insert P S
    obtain ⟨K,D,f,keep,step⟩ := A.pole_patch hx hq wi hw hp F (cover _ (mem_insert_self _ _))
    have nextCover (L) (hl : L ∈ S) : q.poleSide J W L ⊆ K := by
      intro X hx'
      have ne : L ≠ P := fun e => no (e ▸ hl)
      have dis := M.path.sides_disjoint (poles (sub hl)) hp ne wi hw
      exact keep _ (cover L (sub hl) hx') (disjoint_left.mp dis hx')
    rw [sum_insert no,← add_assoc]
    exact (add_le_add step le_rfl).trans (ih f (sub.trans poles) nextCover)

theorem turnMark_total :
    (∑ U ∈ q.isolates J, q.turnMark J U) + (∑ P ∈ q.twoTerminals J, q.turnMark J P) =
      q.allMarks J - q.directBudget J := by
  have hi : q.isolates J ⊆ q.terminals J := filter_subset _ _
  rw [add_comm,twoTerminals,sum_sdiff hi]
  unfold turnMark
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (q.mark_terminal_base J),
    sum_sub_distrib,← mul_sum]
  rfl

theorem marked_completion (hx : x ∈ subtourLP n) (hq : q.Full)
    (wi : W ∈ q.isolates J) (hw : ¬q.noOrdinaryTouch J W) :
    (∑ V ∈ q.isolates J, A.totalDue V) + q.allMarks J ≤
      B.completionCap J + q.directBudget J := by
  have hj := M.path.g.rel.1
  have hb := (mem_filter.mp hj).1
  have basis := B.basis J hb
  have F : TurnForest B J (q.isolates J) (B.heavy J) :=
    ⟨hb,Subset.rfl,basis.sub.trans inter_subset_right,basis.acyclic,Subset.rfl,
      fun _ h _ => q.isolate_no_heavy hj basis h⟩
  have cost := A.attach_poles hx hq wi hw F (S:=q.twoTerminals J) Subset.rfl
    (fun _ _ => filter_subset _ _)
  simp only [BlockTrees.turnCap,Finset.sdiff_self,sum_empty,zero_add,turnNet,sum_add_distrib] at cost
  linarith only [cost,turnMark_total (q:=q) (J:=J)]

end MissBatch.Intervals
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.Intervals.marked_completion
