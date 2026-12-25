import CloudJointParity
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The descending fold computes every ordinary pair choice -/

namespace Reservations.Paper.Cable
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Incidence.Plan
set_option maxHeartbeats 1400000
set_option maxRecDepth 7300

def descending (m : ℕ) : ℕ → List (Fin m)
  | 0 => []
  | k+1 =>
    if h : k < m then descending m k ++ [⟨m-(k+1),by omega⟩] else descending m k

variable {n m : ℕ} {G : Edges n} {a b : Fin m → Label n}
  {U : Fin m → Finset (Fin n)} {p : Fin m → PairRow} {L : Rows} {D : Ordinary}

structure ValidRows (a b : Fin m → Label n) (U : Fin m → Finset (Fin n))
    (p : Fin m → PairRow) : Prop where
  side : ∀ i, Side (U i) (p i).1
  first : ∀ i, Names (a i) (p i).2.1
  second : ∀ i, Names (b i) (p i).2.2

def suffixSet (m k : ℕ) := univ.filter fun i : Fin m => m ≤ k + i.val

theorem replay_prefix (core : Copies G L) (rows : ValidRows a b U p) (k : ℕ) (le : k ≤ m) :
    Copies (copies (suffixSet m k) (causalPairs G a b U))
      (((descending m k).map p).foldl (retain L) []) := by
  induction k with
  | zero =>
    have eq : suffixSet m 0 = ∅ := by
      ext i
      simp [suffixSet]
    rw [eq,descending,copies,empty_val,Multiset.map_zero]
    exact .nil
  | succ k ih =>
    have lt : k < m := le
    let i : Fin m := ⟨m-(k+1),by omega⟩
    have prev : suffixSet m k = univ.filter fun j : Fin m => i < j := by
      ext j
      simp only [suffixSet,mem_filter,mem_univ,true_and,Fin.lt_def,i]
      omega
    have miss : i ∉ suffixSet m k := by rw [prev];simp
    have step : suffixSet m (k+1) = insert i (suffixSet m k) := by
      ext j
      simp only [suffixSet,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff,i]
      omega
    let old := ((descending m k).map p).foldl (retain L) []
    let q := causalPairs G a b U
    have known : Copies (copies (suffixSet m k) q) old := ih lt.le
    have eq : copies (suffixSet m (k+1)) q =
        q i ::ₘ copies (suffixSet m k) q := by
      rw [step,copies,insert_val_of_notMem miss,Multiset.map_cons]
      rfl
    rw [eq,descending,dif_pos lt,List.map_append,List.foldl_append]
    change Copies (q i ::ₘ _) (retain L old (p i))
    apply Copies.add _ known
    have parity := (core.append known).odd_iff (rows.side i)
    rw [prev] at parity
    have test : q i =
        if odd (p i).1 (L ++ old) then b i else a i := by
      rw [if_congr parity rfl rfl]
      exact causalPairs_eq .. 
    rw [test]
    split
    · exact rows.second i
    exact rows.first i

theorem replay_spec (core : Copies G D.1) (rows : ValidRows a b U p)
    (list : D.2 = (descending m m).map p) :
    Copies (copies univ (causalPairs G a b U)) (replay D) := by
  have eq : suffixSet m m = univ := by ext i; simp [suffixSet]
  rw [replay,list,←eq]
  exact replay_prefix core rows m le_rfl

end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.replay_spec
