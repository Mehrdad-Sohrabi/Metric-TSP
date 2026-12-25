import CloudSoftSolve
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The interval table

States 0 and n+1 are the two sentinel positions. Intermediate
states can represent any explicitly supplied finite menus. -/
namespace Reservations.Paper.Polygon
open Finset
set_option maxHeartbeats 1250000

def keys (A : Choice) : List Key := A.flatMap fun u => A.map (Prod.mk u)
def refresh (A : Choice) (E : Scores) (T : Table) : Table :=
  (keys A).map fun k => (k,update A E T k)
def table (A : Choice) (E : Scores) (t : ℕ) := (refresh A E)^[t] []
def solve (w : Engine) := read (table w.2.1 w.2.2 (w.1+1)) ((0,0),(w.1+1,0))

structure Domain (n : ℕ) (A : Choice) : Prop where
  first : (0,0) ∈ A
  last : (n+1,0) ∈ A
  all : ∀ k, 0 < k → k < n+1 → ∃ s ∈ A, s.1 = k
  bound : ∀ s ∈ A, s.1 ≤ n+1

variable {n : ℕ} {A : Choice} {a b : State} {E : Scores} {T : Table} {d : ℕ}

theorem read_map (K : List Key) (f : Key → Choice) (k : Key) (hk : k ∈ K) :
    read (K.map fun u => (u,f u)) k = f k := by
  induction K with
  | nil => contradiction
  | cons u K ih =>
    by_cases eq : u = k
    · subst u
      simp [read,List.getD_eq_getElem?_getD]
    rw [read,List.map_cons,List.filter_cons_of_neg (by simp [eq])]
    exact ih ((List.mem_cons.mp hk).resolve_left (Ne.symm eq))

theorem read_refresh (ha : a ∈ A) (hb : b ∈ A) :
    read (refresh A E T) (a,b) = update A E T (a,b) :=
  read_map _ _ _ (List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩)

theorem valid_table (domain : Domain n A) (ordered : Ordered E) (planar : Planar E) (t : ℕ) :
    Valid A E (table A E t) t := by
  induction t with
  | zero => intro a ha b hb h k; omega
  | succ t ih =>
    intro a ha b hb lt hi
    rw [table,Function.iterate_succ_apply',read_refresh ha hb]
    exact update_wins ordered planar (fun i l r => domain.all i (by omega)
      (r.trans_le (domain.bound b hb))) ih ha hb lt hi

theorem solve_spec (domain : Domain n A) (ordered : Ordered E) (planar : Planar E) :
    Wins A E (0,0) (n+1,0) (solve (n,A,E)) :=
  valid_table domain ordered planar (n+1) _ domain.first _ domain.last
    (Nat.zero_lt_succ _) (by simp)

end Reservations.Paper.Polygon
#print axioms Reservations.Paper.Polygon.solve_spec
