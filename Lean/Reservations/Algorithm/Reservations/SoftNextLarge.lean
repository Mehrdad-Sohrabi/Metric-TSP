import Reservations.SoftNextPoolBounds

/-! # Two nonisolated large terminals when a four-terminal block contains a circuit -/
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

theorem two_noniso_of_three_strings (hj : q.relevant J) (hi : (q.isolates J).card = 1)
    (four : (q.terminals J).card = 4) (mark : 1 ≤ (q.marked J).card)
    (strings : 3 ≤ (q.strings J).card) :
    2 ≤ (q.largeEnds J \ q.isolates J).card := by
  have many := two_large_ends hj.1 (card_pos.mp mark)
  have sum := card_sdiff_add_card_inter (q.largeEnds J) (q.isolates J)
  have bound := card_le_card (show q.largeEnds J ∩ q.isolates J ⊆ q.isolates J from
    inter_subset_right)
  by_contra! few
  obtain ⟨X,hX⟩ := card_pos.mp (show 0 < (q.largeEnds J ∩ q.isolates J).card by omega)
  obtain ⟨Y,hY⟩ := card_pos.mp (show 0 < (q.largeEnds J \ q.isolates J).card by omega)
  obtain ⟨mx,ix⟩ := mem_inter.mp hX
  obtain ⟨my,iy⟩ := mem_sdiff.mp hY
  have tx := (mem_filter.mp mx).1
  have ty := (mem_filter.mp my).1
  have full := full_of_large ix (mem_filter.mp mx).2 four
  have ye : Y ∈ (q.terminals J).erase X := mem_erase.mpr ⟨fun e => iy (e.symm ▸ ix),ty⟩
  let D := ((q.terminals J).erase X).erase Y
  have sm (v) (hv : v ∈ D) : q.valence (q.heavyPool J) v ≤ 1 := by
    obtain ⟨ny,hv⟩ := mem_erase.mp hv
    obtain ⟨nx,tv⟩ := mem_erase.mp hv
    apply small_valence_bound hj.1 tv _ tx (mem_usable.mp (full _ tv nx)).2
    intro mv
    have ni : v ∉ q.isolates J := fun iv => nx (card_le_one.mp hi.le _ iv _ ix)
    exact ny (card_le_one.mp (show (q.largeEnds J \ q.isolates J).card ≤ 1 by omega)
      _ (mem_sdiff.mpr ⟨mv,ni⟩) _ hY)
  have count := sum_le_sum (s:=D) sm
  have dc : D.card = 2 := by
    unfold D
    rw [card_erase_of_mem ye,card_erase_of_mem tx,four]
  rw [sum_const,dc,smul_eq_mul] at count
  have hits := all_hits hj
  rw [← add_sum_erase _ _ tx,← add_sum_erase _ _ ye,isolated_valence_zero hj.1 ix] at hits
  have vy := terminal_valence_bound hj ty
  unfold D at count
  omega

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree)
include A

theorem large_joint_count (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J) :
    P.failures J + (q.largeEnds J \ q.isolates J).card + P.terminalCount J ≤
      q.cycles J + 2*((q.terminals J).card - (q.isolates J).card -
        2*(q.heavyClasses (B.heavy J) J).card + (q.heavyClasses (B.heavy J) J).card) +
      4*((q.heavyClasses (B.heavy J) J).card - 1) + 2*(q.isolates J).card := by
  have hb := (mem_filter.mp hj.1).1
  have hh := B.basis _ hb
  have ht := q.portion_forest A.tree hb
  have keep := B.fixed_on A.extendsFixed hb
  have he := q.completion_count hj.1 hh ht keep
  have count := marked_flag_joint hj.1 hh ht keep (q.relevant_two hj)
    (D:=q.largeEnds J \ q.isolates J) Subset.rfl
  have hd := P.dense_eq hx hq hj A
  unfold failures dense innerFailures terminalCount at *
  omega

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.two_noniso_of_three_strings
#print axioms Reservations.Bands.Region.Schedule.PriceRun.large_joint_count
