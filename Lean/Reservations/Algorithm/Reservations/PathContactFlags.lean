import Reservations.PathContactProfile

/-!
# Eliminating cycle rank from the contact test
Only interior edges that can fail a test affect the incidence count. In
particular, adding isolated terminals with no such contacts supplies
additional budget independently of the number of skipped strings.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 3000000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {H T : Labels q.final.card} {S : q.PriceSeed} {B : q.BlockTrees}

def innerMiss (q : Schedule R R.children) (H T : Labels q.final.card) (J) :=
  (H ∩ q.insideLinks J) \ q.trialEdges T J

theorem inner_le_flags (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    (q.innerMiss H T J).card ≤ ∑ U ∈ J ∩ q.ordinary, (q.flags H T U).card := by
  refine le_trans ?_ (card_biUnion_le (s:=J ∩ q.ordinary) (t:=q.flags H T))
  refine card_le_card fun e he => ?_
  obtain ⟨he,hf⟩ := mem_sdiff.mp he
  obtain ⟨he,hi⟩ := mem_inter.mp he
  exact (mem_union.mp (dense_cover hj hh ht hk (mem_filter.mpr ⟨he,.inr hf⟩))).resolve_left
    (fun h => (mem_sdiff.mp h).2 hi)

theorem dense_exact (hj : q.relevant J) (hh : q.First H J)
    (ht : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    (q.denseEdges H T J).card = q.cycles J +
      2*((q.terminals J).card-(q.isolates J).card-2*(q.heavyClasses H J).card +
        (q.heavyClasses H J).card) + (q.innerMiss H T J).card := by
  have hu : q.denseEdges H T J = (H \ q.insideLinks J) ∪ q.innerMiss H T J := by
    ext e
    simp only [denseEdges,innerMiss,mem_filter,mem_union,mem_sdiff,mem_inter]
    tauto
  have hd : Disjoint (H \ q.insideLinks J) (q.innerMiss H T J) := by
    refine disjoint_left.mpr fun e he he' => ?_
    exact (mem_sdiff.mp he).2 (mem_inter.mp (mem_sdiff.mp he').1).2
  rw [hu,card_union_of_disjoint hd]
  have h₄ := q.completion_count hj.1 hh.1 ht hk
  have h₅ := q.inside_count hj.1 hh
  have h₆ := q.pool_count hj
  have h₇ := q.cycles_eq hj hh.1
  have h₈ := q.rank_excess hj hh.1 ht hk
  have h₉ := card_sdiff_add_card_inter H (q.insideLinks J)
  have h₁ := q.classes_bound hj.1 hh.1 (q.relevant_two hj)
  omega

theorem trial_any_cycles {t m p k z F D b : ℕ} (hk : 1 ≤ k) (hf : F ≤ D)
    (hd : D = z + 2*((t-p-2*k)+k)+b)
    (h : 102201*b + 137816*contactMarks t m p k + 237424 ≤
      20286*m + 51520*p + 142366*(t-p-2*k) + 150264*(k-1) + 67298*(D-F)) :
    TrialTest t m p k z F D := by
  unfold TrialTest
  omega

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree)

def innerFailures (J : Finset (Piece n)) :=
  (q.innerMiss (B.heavy J) (q.portion P.tree J) J).card

theorem dense_eq (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (A : RegionalDirections B P.tree) :
    P.dense J = q.cycles J + 2*((q.terminals J).card-(q.isolates J).card -
      2*(q.heavyClasses (B.heavy J) J).card + (q.heavyClasses (B.heavy J) J).card) +
      P.innerFailures J := by
  have hb := (mem_filter.mp hj.1).1
  exact dense_exact hj (P.order.priority hx hq J hb) (q.portion_forest A.tree hb)
    (B.fixed_on A.extendsFixed hb)

theorem inner_le_length (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J) :
    P.innerFailures J + (q.strings J).card ≤ (J ∩ q.ordinary).card := by
  have hh := P.order.priority hx hq J (mem_filter.mp hj.1).1
  exact le_trans (Nat.add_le_add_right (card_le_card sdiff_subset) _)
    (q.inside_count hj.1 hh).le

theorem inner_le_completions (hj : q.relevant J) (A : RegionalDirections B P.tree) :
    P.innerFailures J + 2*(q.isolates J).card ≤
      4*((q.portion P.tree J \ B.heavy J).card) := by
  have hb := (mem_filter.mp hj.1).1
  have ht := q.portion_forest A.tree hb
  have hh := B.basis J hb
  have hk := B.fixed_on A.extendsFixed hb
  exact (Nat.add_le_add_right (inner_le_flags hj.1 hh ht hk) _).trans
    (ordinary_flags hj.1 hh ht hk)

include A in
theorem profile_uniform (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (h : 102201*P.innerFailures J +
      137816*contactMarks (q.terminals J).card (q.marked J).card (q.isolates J).card
        (q.heavyClasses (B.heavy J) J).card + 237424 ≤
      20286*(q.marked J).card + 51520*(q.isolates J).card +
      142366*((q.terminals J).card-(q.isolates J).card-2*(q.heavyClasses (B.heavy J) J).card) +
      150264*((q.heavyClasses (B.heavy J) J).card-1) + 67298*(P.dense J-P.failures J)) :
    P.contactProfile J :=
  .inr (.inr (trial_any_cycles (q.classes_positive hj.2.1 (B.heavy J))
    (P.fails_le_dense J) (P.dense_eq hx hq hj A) h))

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.profile_uniform
