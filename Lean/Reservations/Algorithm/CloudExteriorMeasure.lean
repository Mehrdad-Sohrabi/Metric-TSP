import CloudExteriorExpense
import CloudExteriorCountTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The two rational fields for an arbitrary decision prefix are
obtained by a double sum over the n possible labels at the root. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Paper.Proposals
open MetricTSP (edgeVec)
set_option maxHeartbeats 1450000
set_option maxRecDepth 8000

abbrev Reward := Pair → Pair → ℚ

def rootSum (n : ℕ) (f : Reward) : ℚ :=
  ((roots n).map fun a => ((roots n).map (f a)).sum).sum

def factorRoot (n : ℕ) (xs : List ℚ) (a b : Pair) : ℚ :=
  (entry n xs a / 2) * (entry n xs b / 2)

def evaluatePrefix (counter : Counter) (n : ℕ) (xs costs : List ℚ) (l : List Pair)
    (s : List Bool) (reward : Reward) : ℚ × ℚ :=
  (rootSum n fun a b => factorRoot n xs a b * (prefixEvent n a b s).mass counter n l,
   rootSum n fun a b => factorRoot n xs a b *
      (expense counter n costs l (prefixEvent n a b s) a b - reward a b))

abbrev Ticket := Input × List ℚ × List Scored

def proposalMoment (counter : Counter) (p : (Ticket × List Pair) × List Bool) :=
  let n := p.1.1.1.1
  let xs := p.1.1.1.2
  let costs := p.1.1.2.1
  let L := p.1.1.2.2
  let l := p.1.2
  let s := p.2
  evaluatePrefix counter n xs costs l s fun a b =>
    proposalBonus counter n xs l (prefixEvent n a b s) a b L

variable {n : ℕ} {counter : Counter}

theorem rootSum_eq (n : ℕ) (f : Reward) :
    rootSum n f = ∑ a : RootLabel n, ∑ b : RootLabel n, f (code a.val) (code b.val) := by
  simp only [rootSum,sum_roots]

theorem factorRoot_eq (xs : List ℚ) (a b : RootLabel n) :
    factorRoot n xs (code a.val) (code b.val) = rootMass xs a * rootMass xs b := rfl

open scoped Classical in
theorem evaluatePrefix_first (spec : Counts counter) (xs costs : List ℚ)
    (l : List (Edge n)) (s : List Bool) (reward : Reward) :
    (evaluatePrefix counter n xs costs (l.map code) s reward).1 =
      ∑ o : Outcome n, if (prefixEvent n (code o.2.1.val) (code o.2.2.val) s).Holds o.1
        then probability l xs o else 0 := by
  simp only [evaluatePrefix,rootSum_eq,factorRoot_eq,Event.mass_eq spec,mul_sum,
    Fintype.sum_prod_type]
  rw [sum_comm (s := (univ : Finset (Sample n)))]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (s := (univ : Finset (Sample n)))]
  refine sum_congr rfl fun b _ => sum_congr rfl fun T _ => ?_
  split <;> simp [probability] <;> ring

open scoped Classical in
theorem evaluatePrefix_second (spec : Counts counter) (hn : 2 ≤ n) (xs costs : List ℚ)
    (l : List (Edge n)) (s : List Bool) (reward : Reward)
    (f : Sample n → RootLabel n → RootLabel n → ℝ)
    (ok : ∀ a b : RootLabel n, (reward (code a.val) (code b.val):ℝ) =
      treeMean l (prefixEvent n (code a.val) (code b.val) s) (fun T => f T a b)) :
    ((evaluatePrefix counter n xs costs (l.map code) s reward).2:ℝ) =
      ∑ o : Outcome n, if (prefixEvent n (code o.2.1.val) (code o.2.2.val) s).Holds o.1
        then (probability l xs o:ℝ) *
          (sampleCost (edgeVec (n+1) costs) o.1 o.2.1 o.2.2 + 1/2 - f o.1 o.2.1 o.2.2)
        else 0 := by
  simp only [evaluatePrefix,rootSum_eq,factorRoot_eq,Rat.cast_sum,Rat.cast_mul,Rat.cast_sub,
    expense_eq spec hn,ok,treeMean.sub,Fintype.sum_prod_type]
  simp only [treeMean,mul_sum]
  rw [sum_comm (s := (univ : Finset (Sample n)))]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (s := (univ : Finset (Sample n)))]
  refine sum_congr rfl fun b _ => sum_congr rfl fun T _ => ?_
  split <;> simp [probability,treeProb,Rat.cast_mul] <;> ring

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.evaluatePrefix_second
