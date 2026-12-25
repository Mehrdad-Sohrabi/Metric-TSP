import Reservations.PathAdvanceTurnCount

/-!
# Every reversed receipt fits the chosen capped bond

Each old charge keeps four fifths and moves the other fifth to
the far endpoint of its missed edge. The numerical room is enough
even with the largest associated double charge.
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

namespace MissBatch
open Paths.Price (eps)

theorem turn_values :
    3.4*(Paths.Price.bp:ℝ) ≤ 1 ∧ 3.4*(eps:ℝ) ≤ 1 ∧
    Paths.Global.T*(2*(Column.f:ℝ))+1.6*(eps:ℝ) ≤ (Column.R:ℝ)-1 ∧
    (1+Paths.Global.T)*(2*(Column.f:ℝ))+1.6*(eps:ℝ) ≤ (Column.R:ℝ) := by
  norm_num [Paths.Global.T,Paths.Price.T,Paths.Price.bp,eps,Column.f,
    Column.R,Column.B,Column.v,Column.zeta,Column.mu,Column.rho]

theorem many_solos {z : ℝ} (hz : 0 ≤ z) : 3.4*solo z ≤ min 1 z := by
  have he := min_le_left (eps:ℝ) ((Paths.Price.bp:ℝ)*z)
  have hb := min_le_right (eps:ℝ) ((Paths.Price.bp:ℝ)*z)
  rw [solo]
  exact le_min (by linarith only [he,turn_values.2.1])
    (by linarith only [hb,mul_le_mul_of_nonneg_right turn_values.1 hz])

theorem double_solos {z t : ℝ} (hz : 0 ≤ z) (ht : t ≤ z) (k : ℕ) :
    1.6*solo z + paired k t ≤ min 1 z := by
  refine le_trans (add_le_add le_rfl (paired_le k t)) ?_
  rw [duo]
  rcases max_choice 0 ((1+Paths.Global.T)*min (2*(Column.f:ℝ)) t - ((Column.R:ℝ)-1)) with h|h
  · rw [h,add_zero]
    linarith only [many_solos hz,solo_nn hz]
  rw [h]
  have cap : solo z ≤ (eps:ℝ) := min_le_left _ _
  have low := (min_le_right (2*(Column.f:ℝ)) t).trans ht
  have bound := min_le_left (2*(Column.f:ℝ)) t
  have high := mul_le_mul_of_nonneg_left bound rate_constants.2.2.2
  exact le_min (by linarith only [cap,bound,high,turn_values.2.2.2])
    (by linarith only [cap,low,high,turn_values.2.2.1])

namespace Intervals
variable {M : q.MissBatch H T J} (A : M.Intervals)

def portion (V W : Piece n) :=
  0.8*solo (q.bond q.F V W) + 0.2*solo (q.bond q.F (A.atTip V) W)

def turned (W : Piece n) := ∑ V ∈ M.singles, A.portion V W

def totalDue (W : Piece n) := A.turned W + ∑ U ∈ M.doubles, M.doubleFee U W

theorem tip_off (hv : V ∈ M.singles) : A.atTip V ∈ J \ q.isolates J :=
  mem_sdiff.mpr ⟨(mem_usable.mp (A.arrow hv).usable_link).1,
    fun hi => q.isolate_no_heavy M.path.g.rel.1 M.path.base hi (A.arrow hv).adj.symm⟩

theorem old_off (hv : V ∈ M.singles) : V ∈ J \ q.isolates J := by
  obtain ⟨vj,vo⟩ := mem_inter.mp (M.sub (M.single_sub hv))
  exact mem_sdiff.mpr ⟨vj,fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 vo⟩

theorem solo_peak {z : ℝ} (peak : ∀ U ∈ J \ q.isolates J, q.bond q.F U W ≤ z)
    (hu : U ∈ J \ q.isolates J) : solo (q.bond q.F U W) ≤ solo z :=
  min_le_min le_rfl (mul_le_mul_of_nonneg_left (peak U hu) betaFacts.2.1)

theorem missing_solo (M : q.MissBatch H T J) (hw : W ∈ q.isolates J)
    (no : W ∉ q.neighbors V) : solo (q.bond q.F V W) = 0 := by
  have off : ¬(q.indexed q.F).Adj V W := fun h => no (mem_filter.mpr
    ⟨q.blocks.sub _ (mem_filter.mp M.path.g.rel.1).1 (mem_sdiff.mp (mem_filter.mp hw).1).1,
      q.indexed_le Subset.rfl h⟩)
  rw [solo,bond,ite_eq_right off,mul_zero,min_eq_right betaFacts.1]

theorem receipt_rate (hw : W ∈ q.isolates J) {z r : ℝ}
    (peak : ∀ U ∈ J \ q.isolates J, q.bond q.F U W ≤ z)
    (old : ∀ V ∈ M.senders W, A.portion V W ≤ r*solo z) :
    A.turned W ≤ ((M.senders W).card:ℝ)*(r*solo z) +
      ((A.newcomers W).card:ℝ)*(0.2*solo z) := by
  have each (V) (vs : V ∈ M.singles) :
      A.portion V W ≤ (if W ∈ q.neighbors V then r*solo z else 0) +
        (if W ∉ q.neighbors V ∧ W ∈ q.neighbors (A.atTip V) then 0.2*solo z else 0) := by
    by_cases yes : W ∈ q.neighbors V
    · rw [ite_eq_left yes,ite_eq_right (fun h => h.1 yes),add_zero]
      exact old V (mem_filter.mpr ⟨vs,yes⟩)
    rw [portion,missing_solo M hw yes,mul_zero,zero_add,ite_eq_right yes,zero_add]
    by_cases new : W ∈ q.neighbors (A.atTip V)
    · rw [ite_eq_left (And.intro yes new)]
      exact mul_le_mul_of_nonneg_left (solo_peak peak (A.tip_off vs)) (by norm_num)
    rw [ite_eq_right (fun h => new h.2),missing_solo M hw new,mul_zero]
  have h := sum_le_sum each
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  exact h

theorem receipts_general (hw : W ∈ q.isolates J) {z : ℝ} (hz : 0 ≤ z)
    (peak : ∀ U ∈ J \ q.isolates J, q.bond q.F U W ≤ z) :
    A.turned W ≤ min 1 z := by
  have price := A.receipt_rate hw peak (r:=1) (by
    intro V hv
    have vs := (mem_filter.mp hv).1
    rw [portion]
    linarith only [solo_peak peak (old_off vs),solo_peak peak (A.tip_off vs)])
  have old : ((M.senders W).card:ℝ) ≤ 3 := by
    exact_mod_cast (card_le_card M.senders_crowd).trans (M.crowd_le hw)
  have new : ((A.newcomers W).card:ℝ) ≤ 2 := by exact_mod_cast A.new_count hw
  have nn := solo_nn hz
  linarith only [price,many_solos hz,mul_le_mul_of_nonneg_right old nn,
    mul_le_mul_of_nonneg_right new nn]

theorem receipts_double (hu : U ∈ M.doubles) (uw : W ∈ q.stake H T J U)
    {z : ℝ} (hz : 0 ≤ z) (peak : ∀ U ∈ J \ q.isolates J, q.bond q.F U W ≤ z) :
    A.turned W ≤ 1.6*solo z := by
  have hw := (mem_filter.mp uw).1
  have price := A.receipt_rate hw peak (r:=0.8) (by
    intro V hv
    rw [portion,missing_solo M hw (A.foreign_tip_free hu uw hv),mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left (solo_peak peak (old_off (mem_filter.mp hv).1)) (by norm_num))
  have cnt : 4*(M.senders W).card+(A.newcomers W).card ≤ 8 := by
    have := (card_le_card (M.senders_foreign hu uw)).trans (M.foreign_le hw)
    have := A.new_count hw
    rcases (A.newcomers W).eq_empty_or_nonempty with no|yes
    · rw [no,card_empty]
      omega
    have := A.fewer_old hu uw yes
    omega
  have bound : 4*((M.senders W).card:ℝ)+(A.newcomers W).card ≤ 8 := by exact_mod_cast cnt
  linarith only [price,mul_le_mul_of_nonneg_right bound (solo_nn hz)]

theorem due_peak (hw : W ∈ q.isolates J) {z : ℝ} (hz : 0 ≤ z)
    (peak : ∀ U ∈ J \ q.isolates J, q.bond q.F U W ≤ z) :
    A.totalDue W ≤ min 1 z := by
  rw [totalDue]
  by_cases yes : ∃ U ∈ M.doubles, W ∈ q.stake H T J U
  · obtain ⟨U,hu,uw⟩ := yes
    have eq := M.paired_demand hu uw
    rw [demand] at eq
    have reg := mem_inter.mp (M.sub (M.double_sub hu))
    have off : U ∈ J \ q.isolates J := mem_sdiff.mpr
      ⟨reg.1,fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 reg.2⟩
    linarith only [eq,A.receipts_double hu uw hz peak,double_solos hz (peak U off)
      (q.stake H T J U).card]
  push Not at yes
  rw [sum_eq_zero (fun U hu => show M.doubleFee U W = 0 from ite_eq_right (yes U hu)),add_zero]
  exact A.receipts_general hw hz peak

end Intervals
end MissBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.Intervals.due_peak
