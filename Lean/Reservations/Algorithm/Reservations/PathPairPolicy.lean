import Reservations.PathPairBlend

/-!
# Section 6.3, a tracked choice on actual pair labels

The adjusted minimum gives the cheaper of the least tracked mate
minus B and the cheapest untracked mate. Its charge includes the
tracking fee in the first case. Both bounds retain the same capped
premium credit on the mate labels.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Region Region.Step Region.Schedule Grid Paths.Global Route Paths.Pairs
set_option maxHeartbeats 2900000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  (L : d.Schedules hx) (R : d.Region) (s : Region.Step n)

def pairFee (e : Label n) := R.price*((Column.B:ℝ)*L.belowCharge R e)

def mateCost (s : Region.Step n) (c : Vec n) := Bands.least c (betweenEdges s.U s.V)

def mateTracked := mateCost s (fun e => c e + L.pairFee R e)

def adjustedMate := min (L.mateTracked R s - (Column.B:ℝ)*R.price) (mateCost s c)

def mateShare (s : Region.Step n) (x : Vec n) := min 1 ((s.trial x).x/Paths.Search.threshold)

def mateCredit (R : d.Region) (s : Region.Step n) :=
  (s.trial x).x * (mateCost s c - R.price)

def mateBudget (s : Region.Step n) :=
  ∑ e ∈ betweenEdges s.U s.V, L.exactFunds e

variable {R s} {e : Label n}

theorem mate_ceiling (a : s.Available R) :
    mateCost s c ≤ (Column.mu:ℝ)*R.price := by
  obtain ⟨b,hb,hc⟩ := find_label a.adj
  exact (least_le hb).trans hc

theorem mate_bounds (hc : IsMetric c) (a : s.Available R)
    (he : e ∈ betweenEdges s.U s.V) :
    (mateCost s c-R.price)*x e ≤ L.exactFunds e ∧
    (L.adjustedMate R s - (Column.mu:ℝ)*R.price + (Column.B:ℝ)*R.price)*x e ≤
      Paths.Search.threshold * (L.exactFunds e - (mateCost s c-R.price)*x e) := by
  have hi : Internal R.children e := ⟨_,a.sub a.left,_,a.sub a.right,a.adj.ne,he⟩
  have eq : L.exactPremium e = c e-R.price +
      (1/Paths.Search.threshold-1)*max 0 (c e-(Column.mu:ℝ)*R.price) +
      (1/Paths.Search.threshold)*L.incidenceFee e := by
    rw [exactPremium,(mem_filter.mp (Schedules.owner hc hi)).2.1]
  have hh : L.adjustedMate R s ≤ c e + L.pairFee R e - (Column.B:ℝ)*R.price :=
    (min_le_left _ _).trans (sub_le_sub (least_le (c := fun e => c e + L.pairFee R e) he) le_rfl)
  obtain ⟨h₁,h₂⟩ := price_split eq (L.incidenceFee_nn _) (least_le he)
    (mate_ceiling a) (L.descendant_limit hi) hh
  refine ⟨mul_le_mul_of_nonneg_right h₁ (hx.1 _),?_⟩
  rw [exactFunds,← sub_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂ (hx.1 _)

theorem mate_budget (hc : IsMetric c) (a : s.Available R) :
    L.adjustedMate R s + mateShare s x*((Column.B:ℝ)*R.price) + mateCredit R s ≤
      (Column.mu:ℝ)*R.price + L.mateBudget s := by
  have h₀ := sum_le_sum (s := betweenEdges s.U s.V) fun _ h => (L.mate_bounds hc a h).1
  have h₁ := sum_le_sum (s := betweenEdges s.U s.V) fun _ h => (L.mate_bounds hc a h).2
  have hm : (s.trial x).x = ∑ e ∈ betweenEdges s.U s.V, x e := a.trial_fields.1
  rw [← mul_sum,← hm,mul_comm] at h₀
  rw [← mul_sum,← hm,← mul_sum,sum_sub_distrib,← mul_sum,← hm,
    mul_comm _ (s.trial x).x,mul_comm _ (s.trial x).x] at h₁
  exact mix ((min_le_right _ _).trans (mate_ceiling a)) h₀ h₁

end Reservations.Bands.Schedules
