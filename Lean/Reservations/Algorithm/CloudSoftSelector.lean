import CloudSoftArc
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Selecting an interval split from the explicit interaction list -/
namespace Reservations.Paper.Polygon
open Finset
open Reservations.Exterior.Code (choose choose_spec)
set_option maxHeartbeats 990000

def inner (i j : ℕ) (e : Arc) :=
  decide (e.1.1 = i) && decide (i < e.2.1.1) && decide (e.2.1.1 < j)

def pivots (E : Scores) (i j : ℕ) :=
  (i+1) :: (E.filter (inner i j)).map (fun e => e.2.1.1)

def pivot (E : Scores) (i j : ℕ) :=
  choose (fun k : ℕ => (k : ℚ)) (pivots E i j) 0

theorem separates {E : Scores} (planar : Planar E) {i j : ℕ} (step : i+1 < j) :
    i < pivot E i j ∧ pivot E i j < j ∧ Split E i (pivot E i j) j := by
  obtain ⟨picked,best⟩ := choose_spec (fun k : ℕ => (k : ℚ)) (pivots E i j) 0
    (by simp [pivots])
  have info : pivot E i j = i+1 ∨ ∃ e ∈ E, inner i j e = true ∧ e.2.1.1 = pivot E i j := by
    rcases List.mem_cons.mp picked with eq|inTail
    · exact .inl eq
    obtain ⟨e,he,v⟩ := List.mem_map.mp inTail
    exact .inr ⟨e,(List.mem_filter.mp he).1,(List.mem_filter.mp he).2,v⟩
  have valid : i < pivot E i j ∧ pivot E i j < j := by
    rcases info with eq|⟨e,_,h,r⟩
    · rw [eq]; exact ⟨Nat.lt_succ_self _,step⟩
    simp only [inner,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [←r]
    exact ⟨h.1.2,h.2⟩
  refine ⟨valid.1,valid.2,?_⟩
  intro e he a b c d
  have left : e.1.1 = i := by
    rcases info with eq|⟨f,hf,h,r⟩
    · omega
    simp only [inner,Bool.and_eq_true,decide_eq_true_eq] at h
    by_contra ne
    exact planar _ hf _ he (by omega) (by omega) (by omega)
  refine ⟨left,?_⟩
  by_contra ne
  have lt : e.2.1.1 < j := by omega
  have mem : e.2.1.1 ∈ pivots E i j :=
    List.mem_cons.mpr (.inr (List.mem_map.mpr
      ⟨e,List.mem_filter.mpr ⟨he,by simp [inner,left,valid.1.trans c,lt]⟩,rfl⟩))
  have max : e.2.1.1 ≤ pivot E i j := by
    unfold pivot
    exact_mod_cast best _ mem
  omega

end Reservations.Paper.Polygon
#print axioms Reservations.Paper.Polygon.separates
