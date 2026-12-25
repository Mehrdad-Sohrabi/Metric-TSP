import Reservations.PaperZeroCount

/-!
# Adjusted interior costs in the type-zero feasibility check

Charge the deficit at an endpoint to every incident interior edge.
Two such endpoints cannot be adjacent. At a high E edge we instead
use a quarter from the last-row neighbor. This choice avoids selecting
a particular edge at a deficient vertex and gives the same upper bounds.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 2700000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} (T : ZeroData Z)
    {j k M : J} {r : J × Bool} {K N S : Finset J}

def unusual (j : J) := T.scale j < 5/2 ∨ T.room j < 2

def Eentry (j : J) := T.scale j = 2 ∨ T.room j = 19/10

def penalty (j : J) := max (2 - T.room j) 0

def jump (j k : J) := adj D j k ∧ T.room j = 8/3 ∧ T.Eentry k ∧
    5/4 < T.bill j k + T.penalty k

def shiftCost (j k : J) := ind (adj D j k) * T.penalty j - ind (T.jump j k) / 4

def adjusted (j k : J) := T.bill j k + T.shiftCost j k + T.shiftCost k j

def extra (j : J) := 25/12 ≤ T.room j

/-- The four possible scale/capacity pairs outside the ordinary range. -/
def row (j : J) : Prop :=
  (T.scale j = 2 ∧ 2 ≤ T.room j) ∨
  (T.scale j = 5/2 ∧ T.room j = 19/10) ∨
  (T.scale j = 3 ∧ 47/24 ≤ T.room j) ∨
  (19/8 ≤ T.scale j ∧ 2 ≤ T.room j) ∨
  (T.scale j = 9/4 ∧ 2 ≤ T.room j)

structure Edges : Prop where
  rows : ∀ j, zeroOwner D j → T.row j
  low : ∀ j k, zeroOwner D j → zeroOwner D k → adj D j k →
    T.unusual j → T.scale k = 3 ∧ T.extra k
  eHigh : ∀ j k r, zeroOwner D j → zeroOwner D k → siteEdge D j k r →
    T.Eentry j → 5/2 < cost Z j k r → T.room k = 8/3
  eCount : ∀ j, zeroOwner D j →
    (univ.filter fun k => zeroOwner D k ∧ T.jump j k).card ≤ 2
  star : ∀ j k r, zeroOwner D j → zeroOwner D k → siteEdge D j k r →
    T.scale j = 9/4 → ¬ doubleSide D j → cost Z j k r ≤ 11/4

theorem cap_min (H : T.Edges) (z : zeroOwner D j) : 19/10 ≤ T.room j := by
  rcases H.rows j z with h|h|h|h|h <;> linarith only [h.2]

theorem pen_off (h : 2 ≤ T.room j) : T.penalty j = 0 :=
  max_eq_right (sub_nonpos.mpr h)

theorem jump_nonneg (j k : J) : 0 ≤ ind (T.jump j k) := ind_nonneg _

theorem adjusted_symm (j k : J) : T.adjusted j k = T.adjusted k j := by
  rw [adjusted,adjusted,T.bill_symm j k]
  ring

theorem adjusted_off (h : ¬adj D j k) : T.adjusted j k = 0 := by
  have g : ¬adj D k j := fun u => h (adj_symm u)
  have no : ¬T.jump j k := fun u => h u.1
  have ne : ¬T.jump k j := fun u => g u.1
  simp [adjusted,T.bill_off h,shiftCost,ind_zeroP h,ind_zeroP g,ind_zeroP no,ind_zeroP ne]

theorem adjusted_on (e : adj D j k) :
    T.adjusted j k ≤ T.bill j k + T.penalty j + T.penalty k - ind (T.jump k j)/4 := by
  rw [adjusted,shiftCost,shiftCost,ind_oneP e,ind_oneP (adj_symm e)]
  linarith only [T.jump_nonneg j k]

theorem edge_bounds (H : T.Edges) (z : zeroOwner D j) : 2 ≤ T.scale j :=
  by rcases H.rows j z with h|h|h|h|h <;> linarith only [h.1]

theorem high_bound (reg : D.Regular) (hh : D.Distinct) (H : T.Edges)
    (z : zeroOwner D j) (y : zeroOwner D k) (e : siteEdge D j k r)
    (u : T.unusual j) :
    T.adjusted j k ≤ 4/3 ∧ (¬doubleSide D j → T.adjusted j k ≤ 24/19) ∧ T.extra k := by
  have a : adj D j k := ⟨r,e⟩
  obtain ⟨sk,extra⟩ := H.low j k z y a u
  have p := T.adjusted_on a
  have low : 2 ≤ T.room k := by change 25/12 ≤ T.room k at extra; linarith only [extra]
  rw [T.pen_off low,add_zero] at p
  have b := T.internal_at hh z y e
  rw [sk] at b
  have cap := cap_three reg hh Z z k r
  have nn := T.jump_nonneg k j
  have standard (bd : T.adjusted j k ≤ 5/4) :
      T.adjusted j k ≤ 4/3 ∧ (¬doubleSide D j → T.adjusted j k ≤ 24/19) ∧ T.extra k :=
    ⟨by linarith only [bd],fun _ => by linarith only [bd],extra⟩
  by_cases main : T.Eentry j
  · apply standard
    by_cases exceed : 5/4 < T.bill j k + T.penalty j
    swap
    · linarith only [exceed,p,nn]
    have high : 5/2 < cost Z j k r := by
      by_contra! le
      rw [b] at exceed
      rcases H.rows j z with h|h|h|h|h
      · rw [T.pen_off h.2,h.1] at exceed
        rcases max_choice (cost Z j k r / 2) (cost Z j k r / 3) with eq|eq <;>
          rw [eq] at exceed <;> linarith
      · have pen : T.penalty j = 1/10 := by rw [penalty,h.2]; norm_num
        rw [pen,h.1] at exceed
        rcases max_choice (cost Z j k r / (5/2)) (cost Z j k r / 3) with eq|eq <;>
          rw [eq] at exceed <;> linarith
      all_goals rcases main with d|d <;> linarith only [h.1,h.2,d]
    have jump : T.jump k j := ⟨adj_symm a,H.eHigh j k r z y e main high,main,
      by rw [T.bill_symm k j]; exact exceed⟩
    rw [ind_oneP jump] at p
    rw [b] at p
    rcases H.rows j z with h|h|h|h|h
    · rw [T.pen_off h.2,h.1] at p
      rcases max_choice (cost Z j k r / 2) (cost Z j k r / 3) with eq|eq <;>
        rw [eq] at p <;> linarith
    · have pen : T.penalty j = 1/10 := by rw [penalty,h.2]; norm_num
      rw [pen,h.1] at p
      rcases max_choice (cost Z j k r / (5/2)) (cost Z j k r / 3) with eq|eq <;>
        rw [eq] at p <;> linarith
    all_goals rcases main with d|d <;> linarith only [h.1,h.2,d]
  rcases H.rows j z with h|h|h|h|h
  · exact (main (.inl h.1)).elim
  · exact (main (.inr h.2)).elim
  · apply standard
    have t : T.penalty j ≤ 1/24 := max_le (by linarith only [h.2]) (by norm_num)
    rw [b,h.1,max_self] at p
    linarith only [p,nn,t,cap]
  · have t : T.bill j k ≤ 24/19 := by
      rw [b]
      exact max_le ((div_le_iff₀ (T.pos _)).mpr (by linarith only [h.1,cap])) (by linarith)
    rw [T.pen_off h.2] at p
    exact ⟨by linarith only [t,p,nn],fun _ => by linarith only [p,t,nn],extra⟩
  rw [T.pen_off h.2] at p
  rw [h.1] at b
  have t : T.bill j k ≤ 4/3 := by rw [b]; exact max_le (by linarith) (by linarith)
  refine ⟨by linarith only [p,nn,t],fun no => ?_,extra⟩
  have c := H.star j k r z y e h.1 no
  have t : T.bill j k ≤ 5/4 := by rw [b]; exact max_le (by linarith) (by linarith)
  linarith only [p,t,nn]

theorem pair_bound (reg : D.Regular) (hh : D.Distinct) (H : T.Edges)
    (z : zeroOwner D j) (y : zeroOwner D k) (e : adj D j k) :
    T.adjusted j k ≤ 4/3 ∧ (¬doubleSide D j → ¬doubleSide D k → T.adjusted j k ≤ 24/19) ∧
    (5/4 < T.adjusted j k → T.extra j ∨ T.extra k) := by
  obtain ⟨r,h⟩ := e
  by_cases u : T.unusual j
  · obtain ⟨a,b,c⟩ := T.high_bound reg hh H z y h u
    exact ⟨a,fun n _ => b n,fun _ => .inr c⟩
  by_cases v : T.unusual k
  · obtain ⟨a,b,c⟩ := T.high_bound reg hh H y z ((siteEdge_symm _ _ _ _).mp h) v
    rw [T.adjusted_symm]
    exact ⟨a,fun _ n => b n,fun _ => .inl c⟩
  have hu := not_or.mp u
  have hv := not_or.mp v
  have bd := cap_three reg hh Z z k r
  have t : T.bill j k ≤ 6/5 := by
    rw [T.internal_at hh z y h]
    exact max_le ((div_le_iff₀ (T.pos _)).mpr (by linarith only [bd,hu.1]))
      ((div_le_iff₀ (T.pos _)).mpr (by linarith only [bd,hv.1]))
  have a := T.adjusted_on (show adj D j k from ⟨r,h⟩)
  rw [T.pen_off (le_of_not_gt hu.2),T.pen_off (le_of_not_gt hv.2)] at a
  have b : T.adjusted j k ≤ 6/5 := by linarith only [a,t,T.jump_nonneg k j]
  exact ⟨by linarith,fun _ _ => by linarith,fun h => by linarith⟩

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.pair_bound
