import Reservations.ZeroTodayNoTilt

/-!
# §13. No isolated vertex on the lower side of the pairing graph

The higher mark alone has already been excluded. Simultaneously shifted
companion marks force the third seven-point corner. Shifting both sums
of marks would shift the higher mark as well.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3600000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j M : J} {p : Bool}
    [Fintype I] {l : I → V × V} (reg : D.Regular) (hh : D.Distinct)
    (hg : Represents l D.raw univ)
include reg hh hg

theorem shifted_companions (h : Higher D j M p)
    (B C : Arm D j M p) (W X : Arm D j M (!p)) (wx : W.t ≠ X.t)
    (b : D.mark B.t = D.value W.u W.a + D.value W.t (!W.b))
    (c : D.mark C.t = D.value W.u (!W.a) + D.value W.t (!W.b)) : False := by
  let d := fun z => if z = C.u then C.a else !C.b
  let n := D.ht W.u
  let π := D.iso_project d n
  have mt := arm_lt h.top W
  have ut := arm_lt h.top C
  have wu := ordered_lower reg hh h.low C W
  have bt : D.Top n (D.mark B.t) := D.repr_top _ _ W.lt b
  have ct : D.Top n (D.mark C.t) := D.repr_top _ _ W.lt c
  have wc := D.lower_top ct (D.mark_lower _)
  have u : π (D.value C.u C.a) = 0 := by simpa [d,π,n] using D.iso_project_kill d wu
  have f : π (D.value C.t C.b) = D.mark C.t := by
    have a : π (D.value C.t (!C.b)) = 0 := by
      simpa [d,π,ht_ne C.lt] using D.iso_project_kill d wc
    have t : π (D.mark C.t) = D.mark C.t := D.iso_project_fix d ct.1
    rw [←D.partner C.t C.b,map_add,a,add_zero] at t
    exact t.trans (D.partner C.t C.b)
  have r : π (remRow D j M p) = D.mark C.t := by
    have a := congrArg π C.eq
    rw [map_add,u,zero_add,f] at a
    exact a
  have t : π (remRow D j M (!p)) = remRow D j M (!p) := D.iso_project_fix d (arm_top W).1
  apply third_corner hg hh W X wx (d:=d)
  · rw [←b];exact D.iso_mark_present d (D.lower_top bt (D.mark_lower _)) bt.1
  · rw [←c];exact D.iso_mark_present d wc ct.1
  apply projected_mark mt
  change π (D.mark M) = _
  have e := congrArg π (rem_sum D j M p)
  rw [map_add,r,t,c] at e
  exact e.symm

theorem companions_ne (h : Higher D j M p)
    (B C : Arm D j M p) (W X : Arm D j M (!p)) (bc : B.t ≠ C.t) (wx : W.t ≠ X.t)
    (b : shiftedPair W (D.mark B.t)) (c : shiftedPair W (D.mark C.t)) : False := by
  obtain ⟨a,t⟩ := b
  obtain ⟨d,g⟩ := c
  have ne : d ≠ a := by
    intro eq
    rw [eq] at g
    exact bc (hh.inj (t.trans g.symm))
  rw [bool_neP ne] at g
  by_cases e : a = W.a
  · rw [e] at t g
    exact shifted_companions reg hh hg h B C W X wx t g
  rw [bool_neP e] at t g
  rw [Bool.not_not] at g
  exact shifted_companions reg hh hg h C B W X wx g t

theorem lower_neighbor (h : Higher D j M p) (ok : ¬fault D j M p)
    (ns : ¬starShape D j) (B C : Arm D j M p) (W X : Arm D j M (!p))
    (bc : B.t ≠ C.t) (wx : W.t ≠ X.t) : possibleAcross B W ∨ possibleAcross C W := by
  by_contra! bad
  obtain ⟨v,v',a⟩ := shift_failure reg hh hg h ok ns B C W X bc wx bad.1
  obtain ⟨w,w',b⟩ := shift_failure reg hh hg h ok ns C B W X bc.symm wx bad.2
  have n₁ := forbid_upper_tilt reg hh hg h ok ns B C W X bc wx
  have n₂ := forbid_upper_tilt reg hh hg h ok ns C B W X bc.symm wx
  have ht := shifted_top a
  have ht' := shifted_top b
  rcases v' with rfl|rfl|rfl
  · exact n₁ a
  · rcases w' with rfl|rfl|rfl
    · exact n₂ b
    · exact companions_ne reg hh hg h B C W X bc wx a b
    exact separate_top bc ((alt_mark hh C B bc.symm).trans (add_comm _ _)) ht ht'
  rcases w' with rfl|rfl|rfl
  · exact n₂ b
  · exact separate_top bc.symm ((alt_mark hh B C bc).trans (add_comm _ _)) ht' ht
  rcases sum_top_owner bc (alt_mark hh B C bc) ht with e|e
  · have z := shifted_flip W a
    rw [←e,add_assoc,double_zero,add_zero] at z
    exact n₁ z
  have z := shifted_flip W b
  rw [←e,add_assoc,double_zero,add_zero] at z
  exact n₂ z

theorem cycle_exists (h : Higher D j M p) (ok : ¬fault D j M p)
    (ns : ¬starShape D j) (B C : Arm D j M p) (W X : Arm D j M (!p))
    (bc : B.t ≠ C.t) (wx : W.t ≠ X.t) : maskCycle B C W X := by
  refine ⟨above_possible reg hh hg h ok ns B C W X bc wx,?_⟩
  have b := higher_neighbor reg hh hg h ok ns B C W X bc wx
  have c := higher_neighbor reg hh hg h ok ns C B W X bc.symm wx
  have w := lower_neighbor reg hh hg h ok ns B C W X bc wx
  have x := lower_neighbor reg hh hg h ok ns B C X W bc wx.symm
  tauto

theorem unmatched_rate (h : Higher D j M p) (ns : band D j ≠ .star)
    (ok : ¬fault D j M p) (B C : Arm D j M p) (W X : Arm D j M (!p))
    (bc : B.t ≠ C.t) (wx : W.t ≠ X.t) (off : ¬maskCycle B C W X) :
    tripleRate D j ≤ 13/32 := by
  by_contra! hi
  exact off (cycle_exists reg hh hg h ok (high_not_star h hi ns) B C W X bc wx)

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.unmatched_rate
