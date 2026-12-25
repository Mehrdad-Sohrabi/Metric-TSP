import Reservations.PathTodayLiveRank
import Reservations.PathTodayClassPressure

/-!
# §6.7. Charging only intact strings in the circuit

The link counted at any charged site is on a selected circuit string.
Hence two copies of the number of intact circuit strings suffice in
the incidence comparison, regardless of the number of contacts on
ordinary bridge paths.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {J A : Finset (Piece n)}
  {H T F : Labels q.final.card} {e : Label q.final.card} {U V : Piece n}
  {D : q.HeavyDirections J H T} {E : q.HeavyDirections J F T} {C : q.CycleSet J}

def CycleSet.liveRims (C : q.CycleSet J) (H : Labels q.final.card) :=
  (C.liveStrings H).biUnion (q.rimLinks J)

theorem CycleSet.liveRims_bound (C : q.CycleSet J) (hj : q.relevant J) (H : Labels q.final.card) :
    (C.liveRims H).card ≤ 2*(C.liveStrings H).card := by
  refine card_biUnion_le.trans ?_
  have h := sum_le_sum (s:=C.liveStrings H) fun A ha =>
    q.rim_count hj (q.unbroken_mem.mp (mem_filter.mp ha).1).1
  simpa only [sum_const,smul_eq_mul,mul_comm] using h

namespace HeavyDirections

def liveEnds (E : q.HeavyDirections J F T) (C : q.CycleSet J) (H : Labels q.final.card) (U : Piece n) :=
  (E.held U).filter fun V => (q.indexed (C.liveRims H)).Adj U V

theorem liveEnds_count (E : q.HeavyDirections J F T) (C : q.CycleSet J) (hf : F ⊆ q.heavyPool J)
    (hj : q.relevant J) (H : Labels q.final.card) :
    (∑ U ∈ J ∩ q.ordinary, ((E.liveEnds C H U).card:ℝ)) ≤ 2*((C.liveStrings H).card:ℝ) := by
  have h := E.sum_held (fun U V => if (q.indexed (C.liveRims H)).Adj U V
    then (1:ℝ) else 0)
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  unfold liveEnds
  rw [h]
  refine le_trans ?_ (show ((C.liveRims H).card:ℝ) ≤ 2*((C.liveStrings H).card:ℝ) by
    exact_mod_cast C.liveRims_bound hj H)
  refine Nat.cast_le.mpr (card_le_card (fun e he => ?_))
  obtain ⟨he,h⟩ := mem_filter.mp he
  exact (E.held_index hf he _).mp h

theorem Shift.live_sub (g : D.Shift E) (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) (hu : U ∈ C.interior) :
    E.sharedEnds H U ⊆ E.liveEnds C H U := by
  intro V hv
  obtain ⟨hv,ha⟩ := mem_filter.mp hv
  have hr := (q.indexed_union ha).resolve_right
    (C.no_inner_adj hj.1 h.1 t hk hu (E.held_sub U hv))
  obtain ⟨i,j,rfl,rfl,he⟩ := hr
  obtain ⟨A,hA,hr⟩ := mem_biUnion.mp (edgeGraph_adj.mp he).1
  have hi : q.U i ∈ A := by
    obtain ⟨hp,k,hk,hk'⟩ := mem_filter.mp (mem_sdiff.mp hr).1
    rcases Sym2.mem_iff.mp hk with rfl|rfl
    · exact hk'
    exfalso
    apply (mem_sdiff.mp hr).2
    refine mem_filter.mpr ⟨hp,fun k hmem => ?_⟩
    rcases Sym2.mem_iff.mp hmem with rfl|rfl
    · exact (mem_inter.mp hu).2
    exact (mem_inter.mp (component_sub (q.unbroken_mem.mp hA).1 hk')).2
  have hal : A ∈ C.liveStrings H := mem_filter.mpr ⟨hA,q.U i,mem_inter.mpr ⟨hi,hu⟩⟩
  exact mem_filter.mpr ⟨hv,q.indexed_adj.mpr (edgeGraph_adj.mpr
    ⟨mem_biUnion.mpr ⟨A,hal,hr⟩,he.ne⟩)⟩

theorem Shift.charge_live (g : D.Shift E) {w r : ℝ} (hw : IncidenceRate w r)
    (C : q.CycleSet J) (hx : x ∈ subtourLP n) (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    w*(C.insideLoss + C.interiorFee) ≤ qE*q.hardLoss J +
      (q.hardLoss J - E.used) + r*(2*((C.liveStrings H).card:ℝ)) := by
  have h₀ := sum_le_sum (s:=C.interior) fun U hu =>
    g.charge_end hw C hx hj h t hk (C.in_subset hu)
  have h₁ : (∑ U ∈ C.interior, ((E.sharedEnds H U).card:ℝ)) ≤
      2*((C.liveStrings H).card:ℝ) := by
    refine le_trans ?_ (E.liveEnds_count C g.basis.sub hj H)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg C.in_subset
      (f:=fun U => ((E.liveEnds C H U).card:ℝ)) (fun U _ _ => Nat.cast_nonneg _))
    exact sum_le_sum fun U hu => Nat.cast_le.mpr (card_le_card (g.live_sub hj h t hk hu))
  have h₂ : qE*C.insideLoss ≤ qE*q.hardLoss J := by
    rw [q.hard_eq hj]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg C.in_subset
      (fun U hu _ => q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2))) qe_nonneg
  have h₃ : (∑ U ∈ C.interior, (q.loss U - E.spent U)) ≤ q.hardLoss J - E.used := by
    rw [q.hard_eq hj,blockLosses,used,← sum_sub_distrib]
    exact sum_le_sum_of_subset_of_nonneg C.in_subset
      (fun U hu _ => sub_nonneg.mpr (E.spent_le_loss hx hj.1 hu))
  simp only [sum_add_distrib,← mul_sum,C.interior_fee_sum] at h₀
  unfold CycleSet.insideLoss at h₂ ⊢
  linarith only [h₀,h₂,h₃,mul_le_mul_of_nonneg_left h₁ hw.rate_nn]

end HeavyDirections
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.HeavyDirections.Shift.charge_live
