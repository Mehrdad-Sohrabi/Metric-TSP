import Reservations.CloudKruskalRates
import Reservations.PathOrientedPremium
import Reservations.PathTrialEdges

/-! # Premium credit for arbitrary exceptional untested links

Raise the covering debit to at least f on each exceptional cycle edge.
The remaining premium at that edge is priced at the actual capped
average. The increase in the covering debit is funded by the existing
f allowance on the cycle interior.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A B : Finset (Piece n)} {U V W : Piece n}
  {H T F : Labels q.final.card} {e p : Label q.final.card}
open Paths.Search
variable {r z : Label q.final.card}
open Paths.Polygon.Problem (ρ rho_nn)
variable {Q : Book q.F q.U} {S : Labels q.final.card}

def cycleFloor (q : Schedule R R.children) (J : Finset (Piece n))
    (S : Labels q.final.card) (e) :=
  if e ∈ S ∩ (q.circuit J).pool then max (Column.f:ℝ) (1-q.cap e) else 1-q.cap e

namespace OrientedBlock
variable (D : q.OrientedBlock J H T) (G : Edges n)
  (Q : Book q.F q.U) (l : Label q.final.card → Label n)

theorem floor_price (hx : x ∈ subtourLP n) (hq : q.Full)
    (hh : H ⊆ q.heavyPool J) (hk : H ⊆ T) (sub : S ⊆ H \ q.trialEdges T J)
    (he : e ∈ H) :
    Q.correction x e (l e) + D.priorGain G Q l e + (if e ∈ S then ρ*(Column.f:ℝ) else 0) ≤
      ρ*q.cycleFloor J S e + (Column.f:ℝ)*(if e ∈ S then q.cycleRate Q J e else 0) := by
  obtain ⟨ha,hb⟩ := average_heavy Q hx hq (hh he)
  have hd : max (1-Incidence.mass x q.U e) 0 = 1-q.cap e := by
    rw [cap]
    rcases le_total 1 (Incidence.mass x q.U e) with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_self]
    rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
  have hf : 1-q.cap e = face x (D.dirs.owner e) (D.dirs.peer e) := by
    rw [face,← q.oriented_mass (D.dirs.actual e he),cap]
  have hp := Book.predecessor_algebra (p:=Q.premium (l e)) hb
    (face_nn ..) (D.weight_limit G hx he)
  rw [Book.correction,hd,priorGain,cycleFloor]
  by_cases hit : e ∈ S ∩ (q.circuit J).pool
  · obtain ⟨hs,hc⟩ := mem_inter.mp hit
    have zero : D.predecessorWeight G e = 0 := by
      apply ite_eq_right
      intro h
      exact (mem_sdiff.mp (sub hs)).2 (mem_filter.mpr
        ⟨hk he,_,_,D.dirs.admissible _ (mem_inter.mp h.2).2,D.dirs.actual e he⟩)
    have extra := Book.grouped_algebra (p:=Q.premium (l e)) ha hb
      (show 0 ≤ 1-q.cap e by rw [hf]; exact face_nn ..)
    rw [ite_eq_left hs,ite_eq_left hs,ite_eq_left hit,cycleRate,ite_eq_left hc,zero,zero_mul]
    have eq : max 0 (1-q.cap e-(Column.f:ℝ)) =
        max (Column.f:ℝ) (1-q.cap e)-(Column.f:ℝ) := by
      rw [max_def,max_def]
      split_ifs <;> linarith
    rw [eq] at extra
    linarith only [extra]
  rw [ite_eq_right hit,hf]
  by_cases hs : e ∈ S
  · have no : e ∉ (q.circuit J).pool := fun h => hit (mem_inter.mpr ⟨hs,h⟩)
    rw [ite_eq_left hs,ite_eq_left hs,cycleRate,ite_eq_right no]
    linarith only [hp]
  rw [ite_eq_right hs,ite_eq_right hs,mul_zero,add_zero,add_zero]
  exact hp

theorem floor_total (hx : x ∈ subtourLP n) (hq : q.Full)
    (hh : H ⊆ q.heavyPool J) (hk : H ⊆ T) (sub : S ⊆ H \ q.trialEdges T J) :
    (∑ e ∈ H, Q.correction x e (l e)) + D.preSaving G Q l + ρ*(Column.f:ℝ)*S.card ≤
      ρ*(∑ e ∈ H, q.cycleFloor J S e) + (Column.f:ℝ)*(∑ e ∈ S, q.cycleRate Q J e) := by
  have h := sum_le_sum (s:=H) (fun _ he => D.floor_price G Q l hx hq hh hk sub he)
  have sel := sub.trans sdiff_subset
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr sel,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr sel] at h
  rw [preSaving]
  linarith only [h]

end OrientedBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.OrientedBlock.floor_total
