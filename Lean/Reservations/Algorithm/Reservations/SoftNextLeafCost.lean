import Reservations.SoftNextLeafTrial

/-! # Shared budget with trials at clear leaves included -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J K M : Finset (Piece n)}
  {H T : Labels q.final.card} {B : q.BlockTrees} {S : q.PriceSeed}
  {p r u v w a b : Piece n}
variable {D : Finset (Piece n)}
theorem leaf_flag_joint (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (keep : H ⊆ T) (hn : 2 ≤ (q.terminals J).card)
    (sub : D ⊆ q.terminals J \ q.isolates J)
    (prop : ∀ p ∈ D, 3 ≤ (usable R.graph J p).card ∨ q.valence H p ≤ 1) :
    (H \ q.trialEdges T J).card + D.card + (q.innerMiss H T J).card +
      2*(q.isolates J).card + (q.terminalContacts H T J).card ≤ (q.denseEdges H T J).card + 4*(T \ H).card := by
  let C := D.filter (q.clearAt H T J)
  let V := D \ C
  let W := V.filter fun p => q.valence H p < q.valence T p
  have sc : C ⊆ D := filter_subset _ _
  have sv : V ⊆ D := sdiff_subset
  have sw : W ⊆ V := filter_subset _ _
  have sd : D ⊆ q.terminals J := sub.trans sdiff_subset
  have sa : D ⊆ q.terminals J \ q.isolates J := fun p hp =>
    mem_sdiff.mpr ⟨sd hp,(mem_sdiff.mp (sub hp)).2⟩
  have ha := terminal_flag_cost hj hh ht keep (sw.trans (sv.trans sa))
    (fun _ h => (mem_filter.mp h).2)
  have ha' := flags_with_contacts hj hh ht keep
  have hb := terminals_and_leaves_count hj hh ht hn (sc.trans sd)
    (fun _ h => prop _ (sc h))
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
variable (P : PriceRun S B) (A : RegionalDirections B P.tree)

include A in
theorem all_terminal_joint (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (prop : ∀ p ∈ q.terminals J,
      3 ≤ (usable R.graph J p).card ∨ q.valence (B.heavy J) p ≤ 1) :
    P.failures J + ((q.terminals J).card - (q.isolates J).card) + P.terminalCount J ≤
      q.cycles J + 2*((q.terminals J).card - (q.isolates J).card -
        2*(q.heavyClasses (B.heavy J) J).card + (q.heavyClasses (B.heavy J) J).card) +
      4*((q.heavyClasses (B.heavy J) J).card - 1) + 2*(q.isolates J).card := by
  have hb := (mem_filter.mp hj.1).1
  have hh := B.basis _ hb
  have ht := q.portion_forest A.tree hb
  have keep := B.fixed_on A.extendsFixed hb
  have he := q.completion_count hj.1 hh ht keep
  have count := leaf_flag_joint hj.1 hh ht keep (q.relevant_two hj)
    (D:=q.terminals J \ q.isolates J) Subset.rfl (fun _ h => prop _ (mem_sdiff.mp h).1)
  rw [card_sdiff_of_subset (show q.isolates J ⊆ q.terminals J from filter_subset _ _)] at count
  have hd := P.dense_eq hx hq hj A
  unfold failures dense innerFailures terminalCount at *
  omega

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.all_terminal_joint
