import CloudJointReplay
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Recovering each retained ordinary label by array position

The fold takes rows in descending order and prepends each retained
edge. Hence the final list is in ascending index order. -/
namespace Reservations.Paper.Cable
open Finset TSPGap RecursiveTSP.Pricing Incidence.Plan
set_option maxHeartbeats 768000
set_option maxRecDepth 8500
variable {n m : ℕ} {G : Edges n} {a b : Fin m → Label n}
    {U : Fin m → Finset (Fin n)} {p : Fin m → PairRow} {L : Rows} {D : Ordinary}

theorem replay_lookup_prefix (core : Copies G L) (rows : ValidRows a b U p)
    (k : ℕ) (le : k ≤ m) (i : Fin m) (inRange : m ≤ i.val + k) :
    Names (causalPairs G a b U i)
      ((((descending m k).map p).foldl (retain L) []).getD (i.val + k - m) (0,0)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have lt : k < m := le
    let j : Fin m := ⟨m-(k+1),by omega⟩
    let old := ((descending m k).map p).foldl (retain L) []
    have prev : suffixSet m k = univ.filter fun l : Fin m => j < l := by
      ext l
      simp only [suffixSet,mem_filter,mem_univ,true_and,Fin.lt_def,j]
      omega
    have known := replay_prefix core rows k lt.le
    have parity := (core.append known).odd_iff (rows.side j)
    rw [prev] at parity
    rw [descending,dite_eq_left lt,List.map_append,List.foldl_append]
    change Names _ ((retain L old (p j)).getD _ _)
    have rank : j.val = m - (k+1) := rfl
    by_cases same : i = j
    · rw [same]
      rw [show j.val + (k+1) - m = 0 by omega,retain]
      change Names (causalPairs G a b U j) (if odd (p j).1 (L ++ old) then (p j).2.2 else (p j).2.1)
      rw [causalPairs_eq,if_congr parity rfl rfl]
      split
      · exact rows.second j
      exact rows.first j
    have less : j.val < i.val := by
      have neq : i.val ≠ j.val := fun eq => same (Fin.ext eq)
      omega
    rw [show i.val + (k+1) - m = (i.val + k - m) + 1 by omega]
    exact ih lt.le (by omega)

theorem replay_lookup (core : Copies G D.1) (rows : ValidRows a b U p)
    (list : D.2 = (descending m m).map p) (i : Fin m) :
    Names (causalPairs G a b U i) ((replay D).getD i.val (0,0)) := by
  rw [replay,list]
  simpa only [Nat.add_sub_cancel] using replay_lookup_prefix core rows m le_rfl i (by omega)

end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.replay_lookup
