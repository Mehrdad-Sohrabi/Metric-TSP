import Reservations.SpokeAcross
import Reservations.PaymentSplit

/-!
# Spoke input to the priced pair row

In the scalar credit the positive-list surplus and the unchanged-cell
term are subtracted explicitly. No credit is taken twice. The resulting
number is independent of the auxiliary clipping and defect numbers.
-/

noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price
open PriceIntervals Grid Bands.Schedules Laminar
set_option maxHeartbeats 650000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : D.Schedules hx} {T K₀ : Finset (Label (n+1))} (W : Realized L T)

/-- The remaining graph and local accounting hypotheses for the
spoke comparison. There is no tour or weighted tour bound in the data. -/
structure SpokeInputs where
  levels : Finset ℤ
  events : Finset ℝ
  partition : Spokes.Partition events
  v : ℤ → ℝ
  b : ℤ → ℝ
  loss : ℤ → PriceIntervals.Cell → ℝ
  sites : ℤ → Finset (Fin L.m)
  weights : ℤ → Fin L.m → ℝ
  released : ℝ
  vnn : ∀ j ∈ levels, 0 ≤ v j
  lnn : ∀ j ∈ levels, ∀ a ∈ partition.cells, 0 ≤ loss j a
  cover : ∀ j ∈ levels, (∑ a ∈ partition.cells, width a * loss j a)/2 ≤ b j
  complete : ∀ a ∈ partition.cells,
    ContactFamily.Available W levels v loss sites weights released a

namespace SpokeInputs
variable {W} (B : SpokeInputs W)

/-- Explicit lower bound on the gain in the third tour slot. -/
def gain (hc : IsMetric c) := max 0
  (W.bonus - B.released - freed W - L.joint hc +
    ((∑ j ∈ B.levels, ∑ i ∈ B.sites j, Spokes.s7 L (D.s j) (B.weights j) i) -
      (∑ j ∈ B.levels, ∑ i ∈ B.sites j, spendable W i) -
      (∑ j ∈ B.levels, Spokes.budget (D.s j) (B.v j) (B.b j)))/2.70)

private theorem scalar {p a b c : ℝ} (bonus released full pos joint D h : ℝ)
    (hp : a ≤ 2.70*p + b + c) :
    max 0 (bonus - released - (pos-full) - joint + (a-b-c)/2.70) ≤
      max 0 (3/2 + D - (3/2 + D - h - full - bonus + released - p) -
        (h + pos + joint)) := by
  apply max_le_max le_rfl
  have h₁ : (a-b-c)/2.70 ≤ p := (div_le_iff₀ (by norm_num)).mpr (by linarith only [hp])
  linarith only [h₁]

theorem gain_le (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (hT : Bands.Greedy L.priorityKey T) :
    let g := metricData hn hc hx unit ht
    ∃ Bp, TourAt c Bp ∧ B.gain hc ≤ tourGain hc W (g.H D.u) (g.D D.u) Bp := by
  intro g
  obtain ⟨p,tp,paid⟩ := ContactFamily.across W B.levels B.v B.b B.loss B.sites B.weights
    B.partition hn hc unit ht hT B.vnn B.lnn B.cover B.complete
  refine ⟨_,tp,?_⟩
  unfold gain tourGain totalScore LinkReduction.score freed
  exact scalar W.bonus B.released (∑ i, W.gain i) (∑ i, max 0 (W.gain i))
    (L.joint hc) (g.D D.u) ((Column.u:ℝ)*g.H D.u) paid

end SpokeInputs
end Reservations.Assembly
