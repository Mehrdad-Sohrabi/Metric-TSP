import Reservations.TransferPathChart

/-!
# The represented support consists of short paths

Degree three and a four-cycle each produce two rows with three
common neighbors. A path of five marks would produce the forbidden
chain with two additional rows, the pivot slots. All these obstructions
are inside the cographic display at the common mark top.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares
open Finset Parity LocalBits Paths Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {V I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j a b c d e : J}

theorem no_triangle (hh : D.Distinct) (ab : Adj Z a b) (bc : Adj Z b c) (ca : Adj Z c a) : False := by
  obtain ⟨i,x,l⟩ := ab.link
  obtain ⟨k,y,m⟩ := bc.link
  obtain ⟨t,z,n⟩ := ca.symm.link
  exact slot_add_slot_ne hh i k t x y z
    (by rw [← l,← m,← n,add_assoc,← add_assoc (D.mark b),double_zero,zero_add])

theorem slot_separate (hh : D.Distinct) (j : J) (b : Bool) :
    D.value j b ≠ D.value j (!b) := by
  intro h
  have m := (D.slot_unique hh h).2
  cases b <;> contradiction

variable [Fintype I] (reg : D.Regular) (hh : D.Distinct)
    {l : I → V × V} (hg : Represents l D.raw univ)
include reg hh hg

theorem degree_two (ja : Adj Z j a) (jb : Adj Z j b) (jc : Adj Z j c)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) : False := by
  obtain ⟨M,s,hj⟩ := ja.first
  obtain ⟨W,R,ch⟩ := chart_full reg hh hg M
  have ha := ja.next reg hh hj
  have hb := jb.next reg hh hj
  have hc := jc.next reg hh hj
  exact common ch.clean (ch.edge reg hh hj ha ja.link) (ch.edge reg hh hj hb jb.link)
    (ch.edge reg hh hj hc jc.link) (ch.spoke reg hh ha) (ch.spoke reg hh hb)
    (ch.spoke reg hh hc) (hh.sep _ _ _) (hh.inj.ne ab) (hh.inj.ne bc) (hh.inj.ne ac)

theorem no_square (ab : Adj Z a b) (bc : Adj Z b c) (cd : Adj Z c d)
    (da : Adj Z d a) (ac : a ≠ c) (bd : b ≠ d) : False := by
  obtain ⟨M,s,ha⟩ := ab.first
  obtain ⟨W,R,ch⟩ := chart_full reg hh hg M
  have hb := ab.next reg hh ha
  have hd := da.symm.next reg hh ha
  have hc := bc.next reg hh hb
  rw [Bool.not_not] at hc
  exact common ch.clean (ch.edge reg hh ha hb ab.link) (ch.edge reg hh ha hd da.symm.link)
    (ch.spoke reg hh ha).reverse (ch.edge reg hh hc hb bc.symm.link)
    (ch.edge reg hh hc hd cd.link) (ch.spoke reg hh hc).reverse (hh.inj.ne ac)
    (hh.inj.ne bd) (hh.sep _ _ _) (hh.sep _ _ _)

theorem no_five (ab : Adj Z a b) (bc : Adj Z b c) (cd : Adj Z c d) (de : Adj Z d e)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) (_ae : a ≠ e) : False := by
  obtain ⟨M,s,ha⟩ := ab.first
  obtain ⟨W,R,ch⟩ := chart_full reg hh hg M
  have hb := ab.next reg hh ha
  have hc := bc.next reg hh hb
  rw [Bool.not_not] at hc
  have hd := cd.next reg hh hc
  have he := de.next reg hh hd
  rw [Bool.not_not] at he
  have da : d ≠ a := fun e => no_triangle hh ab bc (e ▸ cd)
  have eb : e ≠ b := fun f => no_triangle hh bc cd (f ▸ de)
  exact chain ch.clean (ch.edge reg hh ha hb ab.link) (ch.edge reg hh hb hc bc.link)
    (ch.edge reg hh hc hd cd.link) (ch.edge reg hh hd he de.link)
    (ch.spoke reg hh ha) (ch.spoke reg hh hc) (ch.spoke reg hh he)
    (ch.spoke reg hh hb) (ch.spoke reg hh hd)
    (hh.inj.ne ac) (hh.inj.ne bd) (hh.sep _ _ _) (hh.sep _ _ _)
    (hh.sep _ _ _).symm (slot_separate hh M s)
    (hh.inj.ne da) (hh.inj.ne eb) (hh.inj.ne ce.symm)

theorem pathFacts (Z : D.Family) : PathFacts Z where
  symm := fun h => h.symm
  loopless _ e := e.ne rfl
  degree_two := degree_two reg hh hg
  no_triangle := no_triangle hh
  no_square := no_square reg hh hg
  no_five := no_five reg hh hg

end Reservations.Selection.System.Transfer.FixedShares
#print axioms Reservations.Selection.System.Transfer.FixedShares.pathFacts
