import CloudWallStage
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Exact surplus by charging each unordered edge once -/
namespace Reservations.Paper.Cable.OldRows
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff
open Flex
open scoped Classical
set_option maxHeartbeats 1850000
set_option maxRecDepth 9500

noncomputable section
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {code : ℤ ↪ ℕ} {i : Fin L.m}
  {A : List Sample} {s : Sample} {p : ℚ} {tree : Rows} {v : Vectors}

theorem Listing.surplus_eq (ok : Listing W code A) (f : At W code i s)
    (sz : v.1 = n+1) (cost : edgeVec (n+1) v.2.1 = c) (value : edgeVec (n+1) v.2.2 = x)
    (rate : (p:ℝ) = L.price i) (tr : Records T tree) :
    (surplus A s p tree v:ℝ) = L.surplusMass T i := by
  obtain ⟨m,cs,xs⟩ := v
  change m = n+1 at sz
  change edgeVec (n+1) cs = c at cost
  change edgeVec (n+1) xs = x at value
  subst m
  let V := (n+1,cs,xs)
  let fee := fun e => (d.compress (d.s ((L.site i).level+1)) - d.compress (c e)) *
    Bands.Schedules.difference x T e
  have full : L.surplusMass T i =
      ∑ e ∈ completeEdges (Fin (n+1)), if e ∈ L.allBills i then fee e else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr]
    · rfl
    intro e he
    simpa only [completeEdges,TSPGap.edgeFinset] using (mem_filter.mp he).1
  rw [surplus,Measure.rat_sum,List.map_map,full,sum_completeEdges_eq_sum_fin_edgePairs (n+1)]
  conv_rhs => rw [← List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
  conv_lhs => rw [← List.map_get_finRange (edgePairs (n+1))]
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  have b := mem_edgePairs_prod.mp (List.get_mem (edgePairs (n+1)) j)
  let u : Fin (n+1) := ⟨_,b.1.trans b.2⟩
  let w : Fin (n+1) := ⟨_,b.2⟩
  change (lineBill A s p tree V (u.val,w.val):ℝ) =
    if s(u,w) ∈ L.allBills i then fee s(u,w) else 0
  have ne : u ≠ w := ne_of_lt b.1
  have quote : (edgeEntry V.1 V.2.1 u.val w.val:ℝ) = c s(u,w) := by rw [←cost];rfl
  have y : (edgeEntry V.1 V.2.2 u.val w.val:ℝ) = x s(u,w) := by rw [←value];rfl
  have used : tree.contains (u.val,w.val) = true ↔ s(u,w) ∈ T := by
    rw [List.contains_iff_mem,tr u w]
  have h := ok.charged_iff f u w ne rate quote
  unfold lineBill
  by_cases mem : s(u,w) ∈ L.allBills i
  · rw [ite_eq_left (h.mpr mem),ite_eq_left mem]
    exact Due.bill_eq rate quote y used mem
  rw [ite_eq_right (mt h.mp mem),ite_eq_right mem,Rat.cast_zero]
end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.Listing.surplus_eq
