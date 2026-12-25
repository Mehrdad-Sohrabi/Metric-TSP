import Reservations.SoftTodayBudget
import Reservations.PathTodayLiveSupport

/-!
# Marked contacts and completion endpoints charged together

When a terminal gains a tree link, its two allowances suffice to pay
both its mark exception and its terminal contact in the trial bound.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4100000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J D : Finset (Piece n)}
  {H T : Labels q.final.card}

theorem flags_with_contacts (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    (∑ i ∈ J ∩ q.ordinary, (q.flags H T i).card) + 2*(q.terminalContacts H T J).card + 2*(q.isolates J).card ≤
      4*(T \ H).card := by
  have hi := q.contact_incidence hj hh ht hk
  have hJ := q.valence_sum ht.sub
  have hH := q.valence_sum (hh.sub.trans inter_subset_right)
  rw [← sum_inter_add_sum_sdiff _ q.ordinary,← terminals] at hJ hH
  have hF := sum_le_sum (s:= J ∩ q.ordinary) (fun U hu => by
    have h := q.flag_valence hj hh ht hk (mem_inter.mp hu).1
    rw [ite_eq_left (mem_inter.mp hu).2] at h
    exact h)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hF
  have := card_sdiff_add_card_eq_card hk
  omega

theorem marked_flag_joint (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (keep : H ⊆ T) (hn : 2 ≤ (q.terminals J).card)
    (sub : D ⊆ q.largeEnds J \ q.isolates J) :
    (H \ q.trialEdges T J).card + D.card + (q.innerMiss H T J).card +
      2*(q.isolates J).card + (q.terminalContacts H T J).card ≤ (q.denseEdges H T J).card + 4*(T \ H).card := by
  let C := D.filter (q.clearAt H T J)
  let V := D \ C
  let W := V.filter fun p => q.valence H p < q.valence T p
  have sc : C ⊆ D := filter_subset _ _
  have sv : V ⊆ D := sdiff_subset
  have sw : W ⊆ V := filter_subset _ _
  have sd : D ⊆ q.terminals J := sub.trans (sdiff_subset.trans (filter_subset _ _))
  have sa : D ⊆ q.terminals J \ q.isolates J := fun p hp =>
    mem_sdiff.mpr ⟨sd hp,(mem_sdiff.mp (sub hp)).2⟩
  have ha := terminal_flag_cost hj hh ht keep (sw.trans (sv.trans sa))
    (fun _ h => (mem_filter.mp h).2)
  have ha' := flags_with_contacts hj hh ht keep
  have hb := terminal_count hj hh ht hn (sc.trans (sub.trans sdiff_subset))
    (fun _ h => (mem_filter.mp h).2)
  have hc := count_ordinary_flags hj hh ht keep
    (show V \ W ⊆ q.terminals J from sdiff_subset.trans (sv.trans sd))
    (fun _ h h' => (mem_sdiff.mp (mem_sdiff.mp h).1).2
      (mem_filter.mpr ⟨sv (mem_sdiff.mp h).1,h'⟩))
    (fun _ h => le_of_not_gt fun h' => (mem_sdiff.mp h).2
      (mem_filter.mpr ⟨(mem_sdiff.mp h).1,h'⟩))
  have ve : V.card + C.card = D.card := card_sdiff_add_card_eq_card sc
  have we : (V \ W).card + W.card = V.card := card_sdiff_add_card_eq_card sw
  omega

namespace PriceRun
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree)

include A

theorem terminal_joint_count (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J) :
    P.failures J + (q.marked J \ q.isolates J).card + P.terminalCount J ≤
      q.cycles J + 2*((q.terminals J).card - (q.isolates J).card -
        2*(q.heavyClasses (B.heavy J) J).card + (q.heavyClasses (B.heavy J) J).card) +
      4*((q.heavyClasses (B.heavy J) J).card - 1) + 2*(q.isolates J).card := by
  have hb := (mem_filter.mp hj.1).1
  have hh := B.basis _ hb
  have ht := q.portion_forest A.tree hb
  have keep := B.fixed_on A.extendsFixed hb
  have he := q.completion_count hj.1 hh ht keep
  have count := marked_flag_joint hj.1 hh ht keep (q.relevant_two hj)
    (show q.marked J \ q.isolates J ⊆ q.largeEnds J \ q.isolates J from
      fun _ h => mem_sdiff.mpr ⟨q.mark_large _ (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩)
  have hd := P.dense_eq hx hq hj A
  unfold failures dense innerFailures terminalCount at *
  omega

theorem terminal_joint_simple (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J) :
    P.failures J + (q.marked J).card + P.terminalCount J ≤
      q.cycles J + 2*((q.terminals J).card - (q.isolates J).card -
        2*(q.heavyClasses (B.heavy J) J).card + (q.heavyClasses (B.heavy J) J).card) +
      4*((q.heavyClasses (B.heavy J) J).card - 1) + 3*(q.isolates J).card := by
  have := P.terminal_joint_count A hx hq hj
  have he := card_sdiff_add_card_inter (q.marked J) (q.isolates J)
  have hl := card_le_card (show q.marked J ∩ q.isolates J ⊆ q.isolates J from inter_subset_right)
  omega

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.terminal_joint_count
#print axioms Reservations.Bands.Region.Schedule.PriceRun.terminal_joint_simple
