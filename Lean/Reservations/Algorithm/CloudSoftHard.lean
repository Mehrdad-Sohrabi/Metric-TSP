import CloudSoftTable
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Hard conflicts amid soft costs

A fixed rational penalty dominates any difference in the remaining
score. It applies also to negative unary and pair weights. -/
namespace Reservations.Paper.Polygon
open Finset
set_option maxHeartbeats 1100000

abbrev Instance := ℕ × Choice × Scores × List Key

def volume (E : Scores) : ℚ := (E.map fun e => |e.2.2|).sum
def fine (E : Scores) : ℚ := 2*volume E + 1
def strikes (p : ℚ) (F : List Key) : Scores := F.map fun f => (f.1,f.2,0-p)
def adjusted (E : Scores) (F : List Key) := E ++ strikes (fine E) F

def optimize (p : Instance) :=
  solve (p.1,p.2.1,adjusted p.2.2.1 p.2.2.2)

def Free (F : List Key) (X : Finset State) : Prop :=
  ∀ f ∈ F, ¬ (f.1 ∈ X ∧ f.2 ∈ X)

def Eligible (n : ℕ) (A : Choice) (F : List Key) (X : Finset State) :=
  Window A (0,0) (n+1,0) X ∧ Free F X

variable {n : ℕ} {A : Choice} {E : Scores} {X : Finset State} {F : List Key}

theorem volume_bound (E : Scores) (X : Finset State) : |score E X| ≤ volume E := by
  induction E with
  | nil => simp [score,volume]
  | cons e E ih =>
    simp only [score,volume,List.map_cons,List.sum_cons] at ih ⊢
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    unfold earn
    split <;> simp

theorem discount (E : Scores) (F : List Key) (X : Finset State) :
    (Free F X ∧ score (strikes (fine E) F) X = 0) ∨
      score (strikes (fine E) F) X ≤ -fine E := by
  have hp : 0 ≤ fine E := by
    have := (abs_nonneg _).trans (volume_bound E X)
    unfold fine
    positivity
  induction F with
  | nil => exact .inl ⟨by simp [Free],by simp [score,strikes]⟩
  | cons f F ih =>
    have eq : score (strikes (fine E) (f::F)) X =
        (if f.1 ∈ X ∧ f.2 ∈ X then 0 - fine E else 0) + score (strikes (fine E) F) X := by
      simp only [score,strikes,earn,List.map_cons,List.sum_cons]
    rw [eq]
    split
    · right
      rcases ih with h|h
      · simp [h.2]
      linarith
    rename_i no
    rw [zero_add]
    exact ih.imp_left (fun h => ⟨fun k hk => by
      rcases List.mem_cons.mp hk with rfl|hk
      · exact no
      exact h.1 k hk,h.2⟩)

theorem unrestricted (h : Free F X) (E : Scores) :
    score (adjusted E F) X = score E X := by
  unfold adjusted score
  rw [List.map_append,List.sum_append,add_eq_left]
  induction F with
  | nil => simp [strikes]
  | cons f F ih =>
    simp only [strikes,List.map_cons,List.sum_cons,earn,ite_eq_right (h f (List.mem_cons_self ..)),
      zero_add]
    exact ih (fun k hk => h k (List.mem_cons.mpr (.inr hk)))

theorem optimize_spec (dom : Domain n A) (ord : Ordered (adjusted E F))
    (planar : Planar (adjusted E F)) (ok : ∃ X, Eligible n A F X) :
    let W := optimize (n,A,E,F)
    Eligible n A F W.toFinset ∧ ∀ X, Eligible n A F X → score E X ≤ value E W := by
  let W := optimize (n,A,E,F)
  have win : Wins A (adjusted E F) (0,0) (n+1,0) W := solve_spec dom ord planar
  have dominates (X) (h : Eligible n A F X) : score E X ≤ score (adjusted E F) W.toFinset := by
    rw [←unrestricted h.2 E,←value_eq]
    exact win.2 X h.1
  have free : Free F W.toFinset := by
    rcases discount E F W.toFinset with h|h
    · exact h.1
    obtain ⟨X,hX⟩ := ok
    have lower := dominates X hX
    have eq : score (adjusted E F) W.toFinset =
        score E W.toFinset + score (strikes (fine E) F) W.toFinset := by
      simp only [score,adjusted,List.map_append,List.sum_append]
    have upper := (abs_le.mp (volume_bound E W.toFinset)).2
    have small := (abs_le.mp (volume_bound E X)).1
    unfold fine at h eq
    linarith only [lower,upper,eq,small,h]
  refine ⟨⟨win.1,free⟩,fun X hX => ?_⟩
  change score E X ≤ value E W
  rw [value_eq,←unrestricted free E]
  exact dominates X hX

end Reservations.Paper.Polygon
#print axioms Reservations.Paper.Polygon.optimize_spec
