import Reservations.PathCycleTotals

/-! # An unconditional estimate for the realized path cost in terms of terminal ranks -/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Route Region.Schedule
open RecursiveTSP.Pricing
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R S : Region d}
  {U V W A : Piece n} {e : Label n} {w : Vec n} {G : Edges n}

variable {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  {w₀ w₁ : d.Region → Vec n} {P : d.Region → ℝ} {Y : Finset d.Region} {f : d.Region → Dispatch n}
namespace Schedules

open Grid Paths.Search
def priceError (d : Bands c x) (K : Labels n) :=
  (3/2*lpCost c x - tourOpt c + 1.573*Grid.overprice c x d.u - Grid.mergeGap c x K d.u) / balance

def pathFees :=
  1.4334*Nsites L + 0.88068*L.missing + 1.88722*L.QO + 2.30901*L.QC + 1.65101*L.HO

def pathCap (K : Labels n) :=
  priceError d K + L.pathFees + 1.43927*L.termRank +
    0.329*(L.finalExcess + topAllowance d)

theorem contact_nonneg (B : L.BasisList) : 0 ≤ L.contactTotal B :=
  sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le
    (sum_nonneg fun _ _ => (B R).count_nn _)

theorem sites_nonneg : 0 ≤ Nsites L := by
  rw [site_reindex]
  exact sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le (Nat.cast_nonneg _)

theorem missing_nonneg : 0 ≤ L.missing :=
  sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le (le_max_right _ _)

theorem complex_nonneg : 0 ≤ L.QC :=
  sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le (sum_nonneg fun _ hu =>
    (L.localPlan R).loss_nn hx ((L.localPlan R).ordinary_final (mem_filter.mp hu).1))

theorem fee_limit (hn : 3 ≤ n) (hc : IsMetric c) {K : Labels n}
    (ht : IsKruskal (-c) K) (full : ∀ R, (L.localPlan R).Full) {B : L.BasisList}
    (hp : L.FirstPlan B) :
    2*Nsites L + L.missing/2 + L.fixedLoss B + 0.329*(3*L.QC + L.HO) ≤
    priceError d K + L.pathFees + 0.43927*L.contactTotal B := by
  have f := L.fixed_counted hn hc ht full hp
  have eq : balance * priceError d K =
      3/2*lpCost c x - tourOpt c + 1.573*Grid.overprice c x d.u - Grid.mergeGap c x K d.u :=
    mul_div_cancel₀ _ balance_pos.ne'
  apply le_of_mul_le_mul_left _ balance_pos
  conv_rhs => rw [mul_add,mul_add,eq,pathFees]
  rw [drag,residualPrize] at f
  norm_num [balance,rate,Column.rho,toll,Incidence.paperPolicy,Column.f] at f ⊢
  linarith only [f,L.profit_bound,L.contact_nonneg B,L.sites_nonneg,L.missing_nonneg,
    L.complex_nonneg,L.path_nonneg.1,L.path_nonneg.2.2.2.2.1]

theorem path_quote (hn : 3 ≤ n) (hc : IsMetric c) {K : Labels n}
    (ht : IsKruskal (-c) K) (full : ∀ R, (L.localPlan R).Full)
    (A : TreeFamily L) (hp : L.FirstPlan A.block) :
    (A.links hc ht).path + L.roomTotal A.block + 0.329*L.cycleRefund ≤ L.pathCap K := by
  rw [pathCap]
  linarith only [L.fee_limit hn hc ht full hp, L.completion_price A.block,
    L.pressure_price full,L.path_funds hc ht A]

theorem preferred_path (hn : 3 ≤ n) (hc : IsMetric c) {K : Labels n}
    (ht : IsKruskal (-c) K) (full : ∀ R, (L.localPlan R).Full) :
    (L.preferred.links hc ht).path ≤ L.pathCap K := by
  linarith only [L.path_quote hn hc ht full L.preferred L.firstPlan_preferred,
    L.room_nonneg L.preferred.block,L.refund_nn]

end Schedules

end Reservations.Bands
