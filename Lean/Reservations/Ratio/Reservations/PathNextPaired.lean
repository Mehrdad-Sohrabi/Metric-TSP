import Reservations.PathNextSpread

/-!
# §6.7. Splitting each paired-owner bill among its pendant terminals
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
open Paths.Price (eps z₀ X₀)
variable (M : q.MissBatch H T J)

def doubleFee (_M : q.MissBatch H T J) (U W) :=
  if W ∈ q.stake H T J U then paired (q.stake H T J U).card (q.bond q.F U W) else 0

theorem double_bill (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ M.doubles) :
    M.rate U ≤ ((q.stake H T J U).card:ℝ)*((Column.R:ℝ)-1) +
      ∑ W ∈ q.isolates J, M.doubleFee U W := by
  let L := q.stake H T J U
  have ht : L ⊆ q.isolates J := filter_subset _ _
  have hs : 1 ≤ L.card := card_pos.mpr (M.stake (M.double_sub hu))
  have hd : M.due U ≤ ∑ W ∈ L, min (2*(Column.f:ℝ)) (q.bond q.F U W) := by
    refine le_trans (le_min (M.double_cap hx hq hu) (M.double_mass hx hu)) ?_
    exact clip_total (fun _ _ => q.bond_nn hx ..)
      (mul_nonneg (by norm_num) betaFacts.2.2.2.2.2.2.2.2)
  have h : M.rate U ≤ (L.card:ℝ)*((Column.R:ℝ)-1) +
      ∑ W ∈ L, duo (q.bond q.F U W) := by
    have h' := mul_le_mul_of_nonneg_left hd tariff_values.2.1
    rw [mul_sum] at h'
    have h₂ (W) (_hw : W ∈ L) :
        (1+Paths.Global.T)*min (2*(Column.f:ℝ)) (q.bond q.F U W) ≤
        ((Column.R:ℝ)-1) + duo (q.bond q.F U W) := by
      rw [← sub_le_iff_le_add']
      exact le_max_right _ _
    have h₃ := h'.trans (sum_le_sum h₂)
    rwa [sum_add_distrib,sum_const,nsmul_eq_mul] at h₃
  simp only [doubleFee]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ht]
  change M.rate U ≤ (L.card:ℝ)*((Column.R:ℝ)-1) +
    ∑ W ∈ L, paired L.card (q.bond q.F U W)
  by_cases he : L.card = 1
  · simp only [paired,ite_eq_left he]
    exact h
  have h₂ : (2:ℝ) ≤ L.card := by exact_mod_cast (show 2 ≤ L.card by omega)
  obtain ⟨heps,_,_,_,_,_,h₀,hr,_⟩ := betaFacts
  have h₃ := clip_total (F:=L) (f:=fun W => duo (q.bond q.F U W))
    (fun _ _ => duo_nn _) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) heps)
  simp only [paired,ite_eq_right he]
  rw [← sub_le_iff_le_add']
  refine le_trans (le_min ?_ (sub_le_iff_le_add'.mpr h)) h₃
  rw [rate]
  linarith only [h₀,mul_le_mul_of_nonneg_left (M.double_cap hx hq hu) tariff_values.2.1,
    mul_le_mul_of_nonneg_right h₂ hr]

theorem charge_count :
    (∑ U ∈ M.doubles, (q.stake H T J U).card) + M.singles.card ≤ (q.isolates J).card := by
  have hd : (M.owners : Set (Piece n)).PairwiseDisjoint (q.stake H T J) :=
    fun U hu V hv ne => M.path.stake_disjoint (M.sub hu) (M.sub hv) ne
  have sub : M.owners.biUnion (q.stake H T J) ⊆ q.isolates J := by
    intro W hw
    obtain ⟨U,_,hU⟩ := mem_biUnion.mp hw
    exact (mem_filter.mp hU).1
  have h := card_le_card sub
  rw [card_biUnion hd,← sum_sdiff M.single_sub,← doubles] at h
  refine le_trans (Nat.add_le_add_left ?_ _) h
  rw [card_eq_sum_ones]
  exact sum_le_sum fun _ hu => card_pos.mpr (M.stake (M.single_sub hu))

end MissBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.double_bill
