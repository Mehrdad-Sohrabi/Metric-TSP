import CloudSecondDivision
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Binary elimination for the bridge tests
Rows are lists of variable names. A name occurring more than once is read once.
The distinguished variable is fixed to one, so the rows can express affine constraints.
-/
namespace Reservations.Paper.Fair.Search.Affine
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 1700000
set_option maxRecDepth 8500
abbrev Key := ℕ × Bits
abbrev EqRow := List Key
abbrev Table := List EqRow

def one : Key := (0,[])
def allKeys (t : Table) := t.flatMap id
def free (t : Table) := (allKeys t).filter (· != one)
def cross (u s t : EqRow) := u.filter (fun k => s.contains k ^^ t.contains k)
def pivotRow (t : Table) (k : Key) := (t.filter (·.contains k)).headD []
def adjust (u p : EqRow) (k : Key) (s : EqRow) :=
  if s.contains k then cross u s p else s
def sweep (u : EqRow) (t : Table) (k : Key) := t.map (adjust u (pivotRow t k) k)
def step (base t : Table) (k : Key) :=
  if t.length ≤ base.length then sweep (allKeys base) t k else []
def feasible (t : Table) := ((free t).foldl (step t) t).all (fun r => !(r.contains one))

noncomputable section
open scoped Classical
def cost (v : Key → F) (s : EqRow) := ∑ k ∈ s.toFinset, v k
def Valid (t : Table) := ∃ v : Key → F, v one = 1 ∧ ∀ s ∈ t, cost v s = 0

variable {u s t : EqRow} {v : Key → F} {k : Key}

theorem cross_mem : k ∈ cross u s t ↔
    k ∈ u ∧ ((k ∈ s ∧ k ∉ t) ∨ (k ∉ s ∧ k ∈ t)) := by
  rw [cross,List.mem_filter]
  simp only [← List.contains_iff_mem]
  cases s.contains k <;> cases t.contains k <;> simp

theorem charge_on (v : Key → F) (h : s ⊆ u) :
    cost v s = ∑ k ∈ u.toFinset, if k ∈ s then v k else 0 := by
  rw [← sum_filter]
  unfold cost
  apply sum_congr _ (fun _ _ => rfl)
  ext k
  simp only [mem_filter,List.mem_toFinset]
  exact ⟨fun m => ⟨h m,m⟩,And.right⟩

theorem cross_cost (hs : s ⊆ u) (ht : t ⊆ u) :
    cost v (cross u s t) = cost v s + cost v t := by
  rw [charge_on v (u:=u) (s:=cross u s t) (fun _ h => (cross_mem.mp h).1),
    charge_on v hs,charge_on v ht,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h := List.mem_toFinset.mp hi
  by_cases a : i ∈ s <;> by_cases b : i ∈ t <;> simp [cross_mem,h,a,b,double_zero]

theorem cost_change (h : k ∉ s) (a : F) :
    cost (Function.update v k a) s = cost v s := by
  apply sum_congr rfl
  intro i hi
  exact Function.update_of_ne (show i ≠ k from fun eq => h (eq ▸ List.mem_toFinset.mp hi)) ..

theorem cost_flip (h : k ∈ s) :
    cost (Function.update v k (v k + cost v s)) s = 0 := by
  have hm := List.mem_toFinset.mpr h
  have rest : ∑ i ∈ s.toFinset.erase k, Function.update v k (v k + cost v s) i =
      ∑ i ∈ s.toFinset.erase k, v i := by
    exact sum_congr rfl fun i hi => Function.update_of_ne (mem_erase.mp hi).1 ..
  unfold cost at *
  rw [← add_sum_erase _ _ hm,rest,Function.update_self]
  conv => lhs; arg 1; arg 2; rw [← add_sum_erase _ _ hm]
  rw [← add_assoc, double_zero,zero_add,double_zero]

theorem pivot_good {M : Table} (h : s ∈ M) (hk : k ∈ s) :
    pivotRow M k ∈ M ∧ k ∈ pivotRow M k := by
  have mem : s ∈ M.filter (·.contains k) := List.mem_filter.mpr ⟨h,List.contains_iff_mem.mpr hk⟩
  have hit : pivotRow M k ∈ M.filter (·.contains k) := by
    unfold pivotRow
    generalize M.filter _ = L at *
    cases L with
    | nil => simp at mem
    | cons => exact List.mem_cons_self
  exact ⟨(List.mem_filter.mp hit).1,List.contains_iff_mem.mp (List.mem_filter.mp hit).2⟩

end
end Reservations.Paper.Fair.Search.Affine
#print axioms Reservations.Paper.Fair.Search.Affine.cross_cost
#print axioms Reservations.Paper.Fair.Search.Affine.cost_flip
