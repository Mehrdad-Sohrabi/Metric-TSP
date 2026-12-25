import Reservations.ZeroNextLastPeer
/-!
# §13. Special rows in the last shift

A tight partner forces all represented neighbors onto the same
side. If the exceptional slot occurs, every other contact on that
side is paid at price two. In its absence 9/4 suffices throughout.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical Paths
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i : J} {p q d : Bool}


theorem last_used (top : D.Top (D.ht M) (D.mark j)) (B : Arm D j M p)
    (e : siteEdge D k j (lowerSlot B)) : Paths.Uses D M k p := by
  refine ⟨B.u,B.a,arm_lt top B,?_⟩
  have eq : D.mark k = D.mark j + D.value B.t B.b := e.2
  have r : D.mark j = D.value M p + (D.value B.u B.a + D.value B.t B.b) := from_row B.eq
  rw [eq,r,add_assoc,add_assoc,double_zero,add_zero]

variable [Fintype I] {l : I → V × V} (reg : D.Regular) (hh : D.Distinct)
    (hg : Represents l D.raw univ) (ex : TopExclusion D)
include reg hh hg ex

theorem last_others (h : Higher D j M p) {B : Arm D j M p} (s : lastShift B)
    (sp : (seed Z).specialNode j) (there : ∃ k, expensive Z j M k)
    {w : J} {r : J × Bool} (edge : boundary D w j r) (off : ¬expensive Z j M w) :
    cost Z j w r ≤ 2 := by
  obtain ⟨k,hk⟩ := there
  obtain ⟨one,v,ek,high⟩ := hk
  obtain rfl := last_location hh reg ex h s ek one high
  have used := last_used h.top B ek.2.2
  have other : r ≠ lowerSlot B := by
    intro eq
    subst r
    have wk : w = k := hh.inj (edge.2.2.2.trans ek.2.2.2.symm)
    exact off (wk.symm ▸ (show expensive Z j M k from ⟨one,_,ek,high⟩))
  obtain ⟨a,tight⟩ := sp
  obtain ⟨_,_,ch⟩ := chart_full reg hh hg M
  have lev : level D j = D.ht M := D.unique_top (D.height_top reg (hh.nz _)) h.top
  have no := (seed Z).orientation reg hh hg ex (seed_ready Z) ch tight lev
    (adj_symm ⟨_,ek.2.2⟩) used (adj_symm ⟨_,edge.2.2⟩)
  obtain ⟨q,y⟩ := endpoint_used reg hh h.top edge
  have qp : q = p := by
    by_contra n
    exact no ((bool_neP n) ▸ y)
  subst q
  obtain ⟨K⟩ := contact_of_arm hh Z (touched_at edge) y no
  obtain rfl := edge_index hh edge.2.2 K.edge
  exact last_peer reg hh ex h s (last_shape reg hh hg h s).1 K other

theorem last_margin (h : Higher D j M p) {B : Arm D j M p} (s : lastShift B)
    (η : J → ℝ) (sp : (seed Z).specialNode j) (d : (chart Z η).scale j = 3) :
    (chart Z η).margin j ≤ -(5/8) := by
  have u : uniqueExpense Z j M := expense_at hh
    (fun _ _ e one hi => last_location hh reg ex h s e one hi)
  by_cases expensive' : ∃ k, expensive Z j M k
  · refine (special_shift reg hh hg ex h η u (by norm_num : (2:ℝ) ≤ 23/8)
      (by norm_num) (fun _ _ edge one => last_single reg hh hg ex h s edge one)
      sp d (fun _ _ edge off => last_others reg hh hg ex h s sp expensive' edge off)).trans ?_
    norm_num
  have fee : ∀ k r, boundary D k j r → ¬twoSides D M k → cost Z j k r ≤ 9/4 :=
    fun k r e one => le_of_not_gt (fun hi => expensive' ⟨k,one,r,e,hi⟩)
  refine (special_shift reg hh hg ex h η u le_rfl (by norm_num : (9:ℝ)/4 ≤ 3)
    fee sp d (fun k r e _ => fee k r e
      (special_one_side reg hh hg ex h.top sp (adj_symm ⟨_,e.2.2⟩)))).trans ?_
  norm_num

end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.last_margin
