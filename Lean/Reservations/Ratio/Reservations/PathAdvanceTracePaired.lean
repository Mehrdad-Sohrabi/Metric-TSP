import Reservations.PathAdvanceTraceDouble

/-!
# Clipped double charges on disjoint pendant sets

Each simple claim reserves one isolate. All pendants at a double
owner may be counted, since different owners have disjoint sets.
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

namespace BranchBatch
open MissBatch (paired duo betaFacts clip_total duo_nn)
variable (M : q.BranchBatch H T J)

theorem claim_has_pendant (hu : U ∈ M.claimants) : (q.pendantSet H T J U).Nonempty := by
  obtain ⟨_,e,he,ok⟩ := mem_filter.mp hu
  obtain ⟨W,hw,_⟩ := (M.assigned he).chord ok
  exact ⟨W,hw⟩

def doubleFee (_M : q.BranchBatch H T J) (U W) :=
  if W ∈ q.pendantSet H T J U then paired (q.pendantSet H T J U).card (q.bond q.F U W) else 0

theorem double_bill (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ M.traceDoubles) :
    M.traceRate U ≤ ((q.pendantSet H T J U).card:ℝ)*((Column.R:ℝ)-1) +
      ∑ W ∈ q.isolates J, M.doubleFee U W := by
  let L := q.pendantSet H T J U
  have ht : L ⊆ q.isolates J := q.pendantSet_sub
  have hs : 1 ≤ L.card := card_pos.mpr (M.claim_has_pendant (mem_sdiff.mp hu).1)
  have hd : M.traceDue U ≤ ∑ W ∈ L, min (2*(Column.f:ℝ)) (q.bond q.F U W) := by
    refine le_trans (le_min (M.trace_cap hx hq hu) (M.trace_mass hx hq hu)) ?_
    exact clip_total (fun _ _ => q.bond_nn hx ..)
      (mul_nonneg (by norm_num) betaFacts.2.2.2.2.2.2.2.2)
  have h : M.traceRate U ≤ (L.card:ℝ)*((Column.R:ℝ)-1) +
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
  change M.traceRate U ≤ (L.card:ℝ)*((Column.R:ℝ)-1) +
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
  rw [traceRate]
  linarith only [h₀,mul_le_mul_of_nonneg_left (M.trace_cap hx hq hu) tariff_values.2.1,
    mul_le_mul_of_nonneg_right h₂ hr]

theorem charge_count :
    (∑ U ∈ M.traceDoubles, (q.pendantSet H T J U).card) + M.simpleClaims.card ≤ (q.isolates J).card := by
  have hd : (M.claimants : Set (Piece n)).PairwiseDisjoint (q.pendantSet H T J) :=
    fun _ _ _ _ ne => q.pendantSet_disjoint ne
  have sub : M.claimants.biUnion (q.pendantSet H T J) ⊆ q.isolates J := by
    intro W hw
    obtain ⟨U,_,hU⟩ := mem_biUnion.mp hw
    exact q.pendantSet_sub hU
  have h := card_le_card sub
  rw [card_biUnion hd,← sum_sdiff M.simple_sub,← traceDoubles] at h
  refine le_trans (Nat.add_le_add_left ?_ _) h
  rw [card_eq_sum_ones]
  exact sum_le_sum fun _ hu => card_pos.mpr (M.claim_has_pendant (M.simple_sub hu))

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.double_bill
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.charge_count
