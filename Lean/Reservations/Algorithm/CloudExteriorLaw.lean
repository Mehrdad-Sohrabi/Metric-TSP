import CloudExteriorQueries
import Reservations.CloudExteriorChoice

/-! Exact rational mass of each joint outcome. An arbitrary binary
decision prefix restricts this same law. The two root labels remain
independent of both each other and the fitted tree. -/
noncomputable section
namespace Reservations.Exterior.Code
open Finset TSPGap Trees
open MetricTSP (edgePairs edgeEntry edgeVec)
set_option maxHeartbeats 1600000
variable {n : ℕ}

def rootMass (xs : List ℚ) (e : RootLabel n) :=
  edgeEntry (n+1) xs (code e.val).1 (code e.val).2 / 2

def probability (l : List (Edge n)) (xs : List ℚ) (o : Outcome n) :=
  (Trees.treeWeight l o.1 / ∑ T : Sample n, Trees.treeWeight l T) *
    rootMass xs o.2.1 * rootMass xs o.2.2

theorem root_cast {xs : List ℚ} (hx : edgeVec (n+1) xs ∈ subtourLP (n+1)) (e : RootLabel n) :
    (rootMass xs e:ℝ) = (rootLaw hx).mass e := by
  change (rootMass xs e:ℝ) = edgeVec (n+1) xs e.val / 2
  unfold rootMass
  push_cast
  congr 1
  generalize e.val = a
  induction a using Sym2.ind with
  | _ u v =>
    rw [code_mk,MetricTSP.edgeVec_mk]
    rcases le_total u.val v.val with h | h
    · simp [min_eq_left h,max_eq_right h]
    · simp only [min_eq_right h,max_eq_left h]
      rw [MetricTSP.edgeEntry_comm]

theorem probability_cast (hn : 2 ≤ n) {xs : List ℚ} (hx : edgeVec (n+1) xs ∈ subtourLP (n+1))
    (find : List (Edge n) → Option (Edge n)) (o : Outcome n) :
    (probability (history find) xs o:ℝ) =
    (fitted hn find).mass o.1 * (rootLaw hx).mass o.2.1 * (rootLaw hx).mass o.2.2 := by
  unfold probability
  push_cast
  simp only [root_cast hx,cast_weight,fitted,Law.gibbs,Law.partition]

theorem probability_nn (hn : 2 ≤ n) {xs : List ℚ} (hx : edgeVec (n+1) xs ∈ subtourLP (n+1))
    (find : List (Edge n) → Option (Edge n)) (o : Outcome n) :
    0 ≤ probability (history find) xs o := by
  apply Rat.cast_nonneg (K:=ℝ) |>.mp
  rw [probability_cast hn hx]
  exact mul_nonneg (mul_nonneg ((fitted hn find).nonneg _) ((rootLaw hx).nonneg _))
    ((rootLaw hx).nonneg _)

theorem expected (hn : 2 ≤ n) {xs : List ℚ} (hx : edgeVec (n+1) xs ∈ subtourLP (n+1))
    (find : List (Edge n) → Option (Edge n))
    (f : Sample n → RootLabel n → RootLabel n → ℝ) :
    (∑ o : Outcome n, (probability (history find) xs o:ℝ) * f o.1 o.2.1 o.2.2) =
      splitMean hx (fitted hn find) f := by
  simp only [Fintype.sum_prod_type,probability_cast hn hx,splitMean,Law.avg,
    mul_sum,mul_assoc]

theorem probability_total (hn : 2 ≤ n) {xs : List ℚ} (hx : edgeVec (n+1) xs ∈ subtourLP (n+1))
    (find : List (Edge n) → Option (Edge n)) :
    (∑ o, probability (history find) xs o) = 1 := by
  apply Rat.cast_injective (α:=ℝ)
  push_cast
  simpa only [mul_one,splitMean,Law.avg_const] using expected hn hx find (fun _ _ _ => 1)

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.probability_total
