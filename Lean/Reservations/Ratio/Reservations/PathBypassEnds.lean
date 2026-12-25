import Reservations.PathStoppedQuiet
import Reservations.PathDecision

/-!
# Claim (path:token), charging bypass ends

Each extra adjacency can reach two blocked witnesses at most.
The forest extraction is injective on these extras, while stopped
adjacencies contribute zero to the blocked count.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily.Played.Tracking
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Region.Step Paths.Global Paths.Graphic Route Residual
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {chords : ∀ R, Labels (L.localPlan R).final.card}
  {P : PriceFamily L (L.quoted chords)} {a : Played P W} {t : a.Tracking}

namespace Skeleton
variable (z : t.Skeleton R)

theorem pair_hits {i j} (he : s(i,j) ∈ z.edges) :
    (∑ U ∈ a.blocked R, crossings U {z.label s(i,j)}) ≤ 2 := by
  let q := L.localPlan R
  let A := a.blocked R
  let e := z.label s(i,j)
  have hs : (A.filter fun U => 0 < crossings U {e}) ⊆ {q.U i,q.U j} := by
    intro U hu
    obtain ⟨ha,hh⟩ := mem_filter.mp hu
    have hv := q.final_sub (q.ordinary_final ((a.dirs R).blocked_info _ ha).1)
    rw [mem_insert,mem_singleton]
    by_contra! hn
    apply hh.ne'
    refine Route.quiet fun b hb => ?_
    rw [Multiset.mem_singleton.mp hb]
    exact absent (R.children_disjoint hv (q.final_sub (q.U_mem i)) hn.1)
      (R.children_disjoint hv (q.final_sub (q.U_mem j)) hn.2) (z.belongs _ he)
  have ht : (∑ U ∈ A, crossings U {e}) ≤ ∑ U ∈ A, if 0 < crossings U {e} then 1 else 0 := by
    refine sum_le_sum fun U _ => ?_
    split
    · exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq (Multiset.card_singleton _)
    omega
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at ht
  exact ht.trans ((card_le_card hs).trans ((card_insert_le _ _).trans (by simp)))

include z in
theorem byEnds_le : t.byEnds R ≤ 2 * ((edited a R).card : ℝ) := by
  have hE : (z.edges \ (P.search R).stopped).card ≤ (edited a R).card := by
    rw [← card_image_iff.mpr z.once]
    exact card_le_card (image_subset_iff.mpr z.fromEdit)
  have h : ∀ U, crossings U (copies z.edges z.label) =
      ∑ e ∈ z.edges, crossings U {z.label e} := by
    intro U
    generalize z.edges = E
    induction E using Finset.induction_on with
    | empty => simp [copies,crossings]
    | @insert e E he ih =>
      have eq : copies (insert e E) z.label = {z.label e} + copies E z.label := by
        simp [copies,he]
      rw [eq,Route.crossed,ih,sum_insert he]
  have hs : (∑ U ∈ a.blocked R, crossings U (t.pending R)) ≤ 2 * (edited a R).card := by
    rw [z.exactEdges]
    simp only [h]
    rw [sum_comm]
    refine le_trans ?_ (Nat.mul_le_mul_left 2 hE)
    have eq : 2 * (z.edges \ (P.search R).stopped).card =
        ∑ e ∈ z.edges, if e ∉ (P.search R).stopped then (2:ℕ) else 0 := by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
      congr 2
      ext e
      simp
    rw [eq]
    refine sum_le_sum fun e he => ?_
    split
    · induction e using Sym2.ind with
      | _ i j => exact z.pair_hits he
    next hn =>
      refine le_of_eq (sum_eq_zero fun U hu => Route.quiet fun b hb => ?_)
      rw [Multiset.mem_singleton.mp hb]
      exact (P.search R).quiet (a.dirs R) (a.pairs.earlier R) hu (not_not.mp hn) (z.belongs _ he)
  rw [byEnds,← Nat.cast_sum]
  exact_mod_cast hs

end Skeleton
end Reservations.Grid.PriceFamily.Played.Tracking
