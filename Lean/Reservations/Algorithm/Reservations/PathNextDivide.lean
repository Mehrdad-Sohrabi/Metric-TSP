import Reservations.PathNextActual
import Reservations.PathNextStars

/-!
# §6.7. Single and paired payments

At an owner charge only one failure whenever that pays the entire
signed deficit. At the other owners, both failures have positive
adjusted deficit, so neither has a capped mass above one.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

namespace MissBatch
variable (M : q.MissBatch H T J)

def one (U) := ∃ e ∈ M.fiber U, M.due U ≤ face x U (M.tip e)-surcharge x (M.tip e)-q.loss U
def singles := M.owners.filter M.one
def doubles := M.owners \ M.singles

theorem single_sub : M.singles ⊆ M.owners := filter_subset _ _
theorem double_sub : M.doubles ⊆ M.owners := sdiff_subset

theorem pair (hu : U ∈ M.doubles) :
    ∃ e f, e ≠ f ∧ M.fiber U = {e,f} := by
  rcases M.split (M.double_sub hu) with ⟨e,he⟩|h
  · refine ((mem_sdiff.mp hu).2 (mem_filter.mpr ⟨M.double_sub hu,e,?_,(M.fee_one he).le⟩)).elim
    rw [he];simp
  exact h

theorem parts : M.singles.card + M.doubles.card = M.owners.card :=
  Nat.add_comm _ _ |>.trans (card_sdiff_add_card_eq_card M.single_sub)

theorem lower : M.singles.card + 2*M.doubles.card ≤ (H \ q.trialEdges T J).card := by
  rw [← M.total,← sum_sdiff M.single_sub,add_comm]
  refine Nat.add_le_add ?_ ?_
  · rw [mul_comm,← smul_eq_mul,← sum_const]
    refine sum_le_sum fun U hu => ?_
    obtain ⟨e,f,ne,h⟩ := M.pair hu
    rw [h,card_pair ne]
  rw [card_eq_sum_ones M.singles]
  exact sum_le_sum fun U hu => card_pos.mpr (mem_filter.mp (M.single_sub hu)).2

theorem single_cap (hx : x ∈ subtourLP n) (hq : q.Full)
    (hu : U ∈ M.singles) : M.due U ≤ (Column.f:ℝ) := by
  obtain ⟨e,he,hs⟩ := (mem_filter.mp hu).2
  have a := (M.assigned he).toArrowMiss
  linarith only [hs,q.raw_deficit hx hq M.path.g.rel.1 a.owner a.usable_link]

theorem double_cap (hx : x ∈ subtourLP n) (hq : q.Full)
    (hu : U ∈ M.doubles) : M.due U ≤ 2*(Column.f:ℝ) := by
  obtain ⟨e,f,hef,h⟩ := M.pair hu
  have a := (M.assigned (show e ∈ M.fiber U by rw [h];simp)).toArrowMiss
  have b := (M.assigned (show f ∈ M.fiber U by rw [h];simp)).toArrowMiss
  rw [M.fee_pair hef h]
  linarith only [q.raw_deficit hx hq M.path.g.rel.1 a.owner a.usable_link,
    q.raw_deficit hx hq M.path.g.rel.1 b.owner b.usable_link]

theorem double_mass (hx : x ∈ subtourLP n) (hu : U ∈ M.doubles) :
    M.due U ≤ ∑ W ∈ q.stake H T J U, q.bond q.F U W := by
  obtain ⟨e,f,hef,h⟩ := M.pair hu
  have he : e ∈ M.fiber U := by rw [h];simp
  have hf : f ∈ M.fiber U := by rw [h];simp
  have a := M.assigned he
  have b := M.assigned hf
  have hn (g) (hg : g ∈ M.fiber U) : face x U (M.tip g)-surcharge x (M.tip g)-q.loss U < M.due U :=
    lt_of_not_ge (fun h' => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨M.double_sub hu,g,hg,h'⟩))
  have free := q.loss_nn hx (q.ordinary_final (mem_inter.mp a.owner).2)
  have cap (g) (hg : g ∈ M.fiber U) (i) (hi : i ∈ M.fiber U) (ne : g ≠ i) :
      pairSum x U (M.tip g) ≤ 1 := by
    have hg' : M.fiber U = {g,i} := by
      refine (eq_of_subset_of_card_le (insert_subset hg (singleton_subset_iff.mpr hi)) ?_).symm
      rw [card_pair ne]
      exact M.degree a.owner
    have bad := hn i hi
    rw [M.fee_pair ne hg'] at bad
    by_contra! hbig
    rw [show face x U (M.tip g) = 0 by rw [face,min_eq_left hbig.le,sub_self]] at bad
    linarith only [bad,free,surcharge_nn (x:=x) (M.tip g)]
  have hm : (∑ W ∈ q.stake H T J U, q.bond q.F U W) = q.isolateMass J U := by
    refine sum_subset (filter_subset _ _) fun W hw hw' => ?_
    exact ite_eq_right (fun had => hw' (a.both b hef hw (mem_filter.mpr
      ⟨q.blocks.sub _ (mem_filter.mp M.path.g.rel.1).1 (mem_sdiff.mp (mem_filter.mp hw).1).1,
        q.indexed_le Subset.rfl had⟩)))
  rw [hm,M.fee_pair hef h,face,face,min_eq_right (cap e he f hf hef),
    min_eq_right (cap f hf e he hef.symm)]
  linarith only [free,a.toArrowMiss.pair_mass b.toArrowMiss hx hef,
    surcharge_nn (x:=x) (M.tip e),surcharge_nn (x:=x) (M.tip f)]

end MissBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.double_mass
