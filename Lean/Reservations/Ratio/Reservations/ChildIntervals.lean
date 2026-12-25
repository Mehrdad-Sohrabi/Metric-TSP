import Reservations.ChildMiddle
import Reservations.ChildHigh
import Reservations.ChildSmall

/-!
# All real excess values and the 76-row head lookup

Use the first upper endpoint at least as large as the excess. The
boundary at 0.093 uses the following closed formula. The open interval
choices and the two sides at a knot are covered by the endpoint bounds.
-/
noncomputable section
namespace Reservations.Child
open Column Envelope
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

def lookup (e : ℝ) : ℚ → List (ℚ × ℚ) → ℚ
  | _, [] => 0
  | l, (r,q)::rest =>
    if e ≤ (r:ℝ) then 1.5+(1-K/q)*(1/(2*l)-1) else lookup e r rest

def coeff (e : ℝ) : ℝ := lookup e y0 headData

variable {e : ℝ}

theorem fine_bound (lo : (y0:ℝ) < e) (up : e < 0.093)
    (l : ℚ) (rows : List (ℚ × ℚ)) (ht : testHeads l rows = true)
    (h : (l:ℝ) ≤ e) :
    ∃ z ∈ fine l rows, (z.l:ℝ) ≤ e ∧ e ≤ (z.r:ℝ) ∧
      net (lookup e l rows) e ≤ value z.form e := by
  induction rows generalizing l with
  | nil =>
    simp [testHeads] at ht
    rw [ht] at h
    norm_num at h
    linarith
  | cons t rest ih =>
    obtain ⟨r,q⟩ := t
    rw [testHeads,Bool.and_eq_true] at ht
    rw [fine,lookup]
    by_cases hr : e ≤ (r:ℝ)
    · rw [ite_eq_left hr]
      refine ⟨_,List.mem_cons_self,h,hr,?_⟩
      apply middle_price _ _ 0 _ _ _ lo (by exact up.le.trans (by norm_num [y]))
      · intro h
        exact hr.trans (by exact ((Rat.cast_le (K:=ℝ)).mpr (of_decide_eq_true h : r ≤ 0.020)).trans (by norm_num))
      · intro gt
        exfalso
        linarith
      · intro h
        exact hr.trans (by exact ((Rat.cast_le (K:=ℝ)).mpr (of_decide_eq_true h : r ≤ 0.0091)).trans (by norm_num))
      · rw [loss,ite_eq_left up,max_eq_right (by linarith : 0 ≤ 2-e)]
        push_cast
        ring
    rw [ite_eq_right hr]
    obtain ⟨z,hz,hl,hr',hc⟩ := ih r ht.2 (le_of_not_ge hr)
    exact ⟨z,List.mem_cons_of_mem _ hz,hl,hr',hc⟩

theorem plain (a : ℝ) (lo : 0.093 ≤ e) (hi : e ≤ (y:ℝ)) :
    Majorized e (net a e) := by
  have h0 : (y0:ℝ) < e := lt_of_lt_of_le (by norm_num [y0]) lo
  have h1 : e < 2 := hi.trans_lt (by norm_num [y])
  have eq : loss a e = ((0.5:ℚ):ℝ)*e + ((0.5:ℚ):ℝ) + e/2 - (2-e)/1272 := by
    rw [loss,ite_eq_right lo.not_gt,ite_eq_left hi,max_eq_right (sub_nonneg.mpr h1.le)]
    push_cast
    ring
  have ub (m : Bool) (mix : 0.24 < e → m = true) :=
    middle_price a 0.5 0.5 false false m h0 hi (by simp) mix (by simp) eq
  by_cases h : e ≤ 0.2
  · exact at_panel (i:=78) (l:=0.093) (r:=0.2) (cap:=6.502487020) (by decide) rfl
      (le_trans (by norm_num : ((0.093:ℚ):ℝ) ≤ 0.093) lo) (h.trans (by norm_num))
      (ub false (fun ht => by exfalso; linarith))
  have lo' : ((0.2:ℚ):ℝ) ≤ e := (by norm_num : ((0.2:ℚ):ℝ) ≤ 0.2).trans (le_of_not_ge h)
  have price := ub true (by simp)
  rcases le_total e ((0.24:ℚ):ℝ) with le|le
  · exact at_panel (i:=79) (cap:=6.502487020) (by decide) rfl lo' le price
  exact at_panel (i:=80) (cap:=6.502487020) (by decide) rfl le hi price

theorem all (he : 0 ≤ e) : Majorized e (net (coeff e) e) := by
  rcases le_or_gt e (y0:ℝ) with le|gt
  · exact small _ he le
  rcases lt_or_ge e 0.093 with lt|ge
  · obtain ⟨z,hz,hs⟩ := fine_bound gt lt y0 headData secondPrice.2.1 gt.le
    refine .inl ⟨z,?_,hs⟩
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hz)))
  rcases le_or_gt e (y:ℝ) with le|gt
  · exact plain _ ge le
  rcases lt_or_ge e 0.4 with lt|ge
  · exact large_charge _ gt lt
  exact high_charge _ ge

end Reservations.Child
