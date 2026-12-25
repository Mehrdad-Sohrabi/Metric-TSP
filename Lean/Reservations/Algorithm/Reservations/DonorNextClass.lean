import Reservations.DonorNextCatalogue

/-! # §13. The physical class, deletion debit and nominal primary charge -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)


namespace Paired

def style (p : D.SinglePair j) : Style :=
  if low p then
    if D.Represented (D.mark p.k) then
      if D.Represented (D.mark p.i) then .low11 else .low10
    else if D.Represented (D.mark p.i) then .low01 else .low00
  else if D.Represented (D.mark p.k) then
    if D.Represented (D.mark p.i) then
      if D.height (D.mark p.k) = D.height (D.mark p.i) then
        if partners p then
          if incidence p then .partnerOn else .partnerOff
        else if incidence p then .tieOn else .tieOff
      else .split
    else .one10
  else if D.Represented (D.mark p.i) then .one01 else .one00

structure Codes (p : D.SinglePair j) (c : Data) (n : ℕ) : Prop where
  col : c.col = EmptyRow.col p
  flag : c.flag = decide (D.Represented (D.mark p.i))
  cat : c.cat = category p
  off : c.offset = offset p
  deb : debit p = c.debit
  name : designation p = c.designation
  alpha : category p = 2 → c.alpha = if partners p then 160 else 208
  active : incidence p → c.showP = true
  source : base p n = n - debit p - c.source

set_option maxHeartbeats 5500000 in
theorem codes_low (r : D.Represented (row p)) (pair : paired p) (lo : low p) (n : ℕ) :
    Codes p (style p).data n := by
  unfold low at lo
  by_cases t : D.Represented (D.mark p.k) <;> by_cases f : D.Represented (D.mark p.i) <;>
    constructor <;>
    norm_num [style,low,high,lo,lo.not_gt,lo.ne,lo.ne',lo.le,t,f,Style.data,Data.offset,
      EmptyRow.col,category,r,offset,Data.debit,debit,designation,pair,base,sourceTarget,targets]

set_option maxHeartbeats 9000000 in
theorem codes_main (r : D.Represented (row p)) (pair : paired p)
    (hi : D.height (D.mark p.k) < D.ht p.i) (n : ℕ) :
    Codes p (style p).data n := by
  by_cases t : D.Represented (D.mark p.k)
  · by_cases f : D.Represented (D.mark p.i)
    · by_cases tie : D.height (D.mark p.k) = D.height (D.mark p.i)
      · have hi₂ : D.height (D.mark p.i) < D.ht p.i := by rw [←tie];exact hi
        by_cases x : partners p <;> by_cases y : incidence p <;>
          constructor <;>
          norm_num [style,low,high,hi,hi.not_gt,hi.ne,hi.ne',hi.not_ge,hi₂,hi₂.not_gt,hi₂.ne,hi₂.ne',hi₂.not_ge,t,f,tie,x,y,Style.data,
            Data.offset,EmptyRow.col,category,r,offset,Data.debit,debit,designation,pair,base,
            sourceTarget,targets]
      constructor <;>
        norm_num [style,low,high,hi,hi.not_gt,hi.ne,hi.ne',hi.not_ge,t,f,tie,Style.data,Data.offset,
          EmptyRow.col,category,r,offset,Data.debit,debit,designation,pair,base,sourceTarget,targets]
    constructor <;>
      norm_num [style,low,high,hi,hi.not_gt,hi.ne,hi.ne',hi.not_ge,t,f,Style.data,Data.offset,
        EmptyRow.col,category,r,offset,Data.debit,debit,designation,pair,base]
  by_cases f : D.Represented (D.mark p.i) <;> constructor <;>
    norm_num [style,low,high,hi,hi.not_gt,hi.ne,hi.ne',hi.not_ge,t,f,Style.data,Data.offset,
      EmptyRow.col,category,r,offset,Data.debit,debit,designation,pair,base]

theorem separated (hh : D.Distinct) (pair : paired p) (reg : D.Regular) :
    low p ∨ D.height (D.mark p.k) < D.ht p.i := by
  obtain ⟨M,d,e⟩ := pair
  have lt : D.height (D.mark p.i) < D.ht p.i := top_le reg hh _
  by_cases h : D.height (D.mark p.k) = D.ht p.i
  · have u := D.height_top reg (hh.nz p.k)
    rw [h] at u
    have top := top_add_below u (D.mark_lower p.i)
    rw [e] at top
    have same := D.inj (D.unique_top top (D.top M d))
    rw [←same] at e
    have g := cancel_right e.symm
    rw [D.mark_partner] at g
    exact (hh.sep _ _ _ g.symm).elim
  exact lt_or_gt_of_ne (Ne.symm h)

theorem codes (reg : D.Regular) (hh : D.Distinct)
    (r : D.Represented (row p)) (pair : paired p) (n : ℕ) :
    Codes p (style p).data n := by
  rcases separated hh pair reg with lo|hi
  · exact codes_low r pair lo n
  exact codes_main r pair hi n

end Paired

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Paired.codes
