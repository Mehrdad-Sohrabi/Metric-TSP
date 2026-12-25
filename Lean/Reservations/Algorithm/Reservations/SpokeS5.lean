import Reservations.SpokePriceTour
import Reservations.SpokeCert

/-!
# A single (S5) tour for the selected levels together

Network charges, prices and times are computed separately at each
level. Their contributions on the right are simultaneous, because
all the switches are made on one multilevel plan.
-/

noncomputable section
namespace Reservations.Bands.Schedules.ContactFamily
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Spokes.Windows
open Incidence Incidence.Plan Incidence.Plan.Interleaved Spokes
set_option maxHeartbeats 2200000
variable {n m k : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {K₀ T : Labels n}
    {Q : Plan n m} {E : Interleaved Q k} (F : ContactFamily P T)

/-- Networks indexed by actual levels. Their numbers of scheduled
pieces, times and prices need not be the same. -/
structure Networks where
  net : ∀ j : ↥F.levels, Network (Fin P.m × Piece n) (Piece n) (F.pieces j).card (F.h j)
  rows : ∀ j, Rows P (net j) (floorPrice d j)
  index : ∀ j : ↥F.levels, ↥(F.pieces j) ≃ Fin (F.pieces j).card
  schedule : ∀ j K, (net j).scheduled (index j K) = K.val
  timely : ∀ j, (net j).Timely
  bounded : ∀ j, (net j).Bounded
  removed : ↥F.levels → ℕ
  represented : ↥F.levels → ℕ
  count : ∀ j, removed j + represented j = (net j).forest.card
  smaller : ∀ j, represented j ≤ (rows j).sites.card

namespace Networks
variable {F} (B : Networks F)

def atTime (r : F.Index) := (B.net r.1).time (B.index r.1 r.2)

def total := ∑ j : ↥F.levels, floorPrice d j.val *
  (B.net j).contribution (B.rows j).sites.card (B.rows j).charges

def forestPrice := ∑ j : ↥F.levels, floorPrice d j.val *
  (∑ f ∈ (B.net j).forest, (1 + (B.net j).premium f))

def reductions := ∑ j : ↥F.levels, floorPrice d j.val *
  (B.removed j*(1+F.h j) + B.represented j - (B.rows j).charges)

theorem bonus_eq (e : Fin k ≃ F.Index) :
    switchBonus (F.units e) (F.widthsAt e) (B.atTime ∘ e) =
      ∑ j : ↥F.levels, floorPrice d j.val * (B.net j).bonus := by
  let f (r : F.Index) :=
    floorPrice d r.1 * ((2-0.734)*(F.h r.1-B.atTime r)/0.734)
  change (∑ i, f (e i)) = _
  rw [Equiv.sum_comp e f,Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  have eq := Equiv.sum_comp (B.index j)
    (fun i => (2-0.734)*(F.h j - (B.net j).time i)/0.734)
  rw [Network.bonus,← eq,mul_sum]
  rfl

theorem comparison (e : Fin k ≃ F.Index) :
    B.forestPrice + B.total ≤ B.reductions + switchBonus (F.units e) (F.widthsAt e)
      (B.atTime ∘ e) := by
  rw [forestPrice,total,reductions,B.bonus_eq,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (floor_pos d j).le
  have nd := (B.net j).schedule_bound (B.timely j) (B.bounded j)
  have cnt : (B.removed j:ℝ) + B.represented j = (B.net j).forest.card := by
    exact_mod_cast B.count j
  have sn : (B.represented j:ℝ) ≤ (B.rows j).sites.card := by exact_mod_cast B.smaller j
  have small := mul_le_mul_of_nonneg_right sn (B.net j).width
  have widths : (∑ f ∈ (B.net j).forest, (1+(B.net j).premium f)) + (B.net j).room =
      ((B.net j).forest.card:ℝ)*(1+F.h j) := by
    rw [Network.room,← sum_add_distrib]
    rw [show (∑ f ∈ (B.net j).forest, (1+(B.net j).premium f+(F.h j-(B.net j).premium f))) =
        ∑ _ ∈ (B.net j).forest, (1+F.h j) by exact sum_congr rfl fun _ _ => by ring]
    rw [sum_const,nsmul_eq_mul]
  rw [← cnt] at widths
  unfold Network.contribution
  linarith only [small,nd,widths]

/-- Completion may recover the omitted-edge cost either directly or
through the improved reservation savings in a contracted class. -/
theorem improvement_ge (W : Realized P T) (Q : Plan n m)
    (e : Fin k ≃ F.Index) (added omitted : Edges n)
    (added_le : cost (clipped d) added ≤ B.forestPrice)
    (recovered : B.reductions ≤ cost (clipped d) omitted +
      ordinarySavings Q x (clipped d) - ordinarySavings W.plan x (clipped d)) :
    B.total ≤ F.improvement W Q e (B.atTime ∘ e) added omitted := by
  unfold improvement
  linarith only [B.comparison e, added_le, recovered]

end Networks

/-- Simultaneous (S5) comparison. `recovered` isolates the combinatorial
price comparison at completion. There is no extra allowance on the
total cost of the new internal trees. -/
theorem s5_tour (W : Realized P T)
    (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hK : IsKruskal (-c) K₀) (hT : Greedy P.priorityKey T) :
    ∃ Y : ℤ → Piece n → Labels n,
      (∀ j ∈ F.levels, ∀ K ∈ F.pieces j, F.validTree j K (Y j K)) ∧
      ∀ {m k : ℕ} {Q : Plan n m} {E : Interleaved Q k} (D : MultilevelSchedule E)
        (B : Networks F) (e : Fin k ≃ F.Index) (added omitted : Edges n),
        F.Matches D e →
        (∀ i, D.Budget x (clipped d) i (F.units e i) (F.widthsAt e i) (B.atTime (e i))) →
        D.Restoration → beforeRepairs E + omitted = F.edited Y + added →
        cost (clipped d) added ≤ B.forestPrice →
        B.reductions ≤ cost (clipped d) omitted +
          ordinarySavings Q x (clipped d) - ordinarySavings W.plan x (clipped d) →
        TourAt c (3/2 + (Grid.metricData hn hc hx unit hK).D d.u -
          (Column.u:ℝ) * (Grid.metricData hn hc hx unit hK).H d.u -
          (∑ i, W.gain i) - W.bonus - B.total) := by
  obtain ⟨Y,hY,t⟩ := F.tour W hn hc unit hK hT
  refine ⟨Y,hY,?_⟩
  intro m k Q E D B e added omitted agree budget restore complete le recov
  exact (t D e (B.atTime ∘ e) added omitted agree budget restore complete).mono
    (sub_le_sub_left (B.improvement_ge W Q e added omitted le recov) _)

end Reservations.Bands.Schedules.ContactFamily
