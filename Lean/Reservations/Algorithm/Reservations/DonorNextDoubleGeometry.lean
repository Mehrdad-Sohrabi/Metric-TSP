import Reservations.DonorNextSheets

/-! # §13. Canonical orientation of every double residual -/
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


namespace DoubleSheet

def which (p : D.SinglePair j) : Form :=
  if low p then
    if paired p then
      if D.Represented (D.mark p.i) then .pairedFull else .pairedBare
    else if D.Represented (D.mark p.i) then .lowFull else .lowBare
  else if D.Represented (D.mark p.k) then
    if D.Represented (D.mark p.i) then .highBoth
    else if shortUpper p then .highShort else .highLong
  else if D.Represented (D.mark p.i) then .highFull else .highBare

variable (tw : twice D (row p)) (B : ResidualPair D (row p))

include reg hh
theorem all_cases (tw : twice D (row p)) : low p ∨ high p := by
  rcases lt_trichotomy (D.ht p.i) (D.height (D.mark p.k)) with lt|e|gt
  · exact .inl lt
  · exact .inr e.symm
  exact (one_main reg hh gt tw).elim

theorem low_side (lo : low p) : D.ht p.i < D.ht B.k :=
  lo.trans_eq (D.unique_top (low_exact reg hh lo) B.top)

theorem upper_absent (lo : low p) (tw : twice D (row p)) :
    ¬D.Represented (D.mark p.k) := by
  obtain ⟨B⟩ := tw.pair
  exact LowerPanel.Mate.no_upper B hh (low_side reg hh B lo)

theorem first_distinct (tw : twice D (row p)) : p.i ≠ B.k := by
  rcases all_cases reg hh tw with lo|hi
  · exact fun h => (low_side reg hh B lo).ne (congrArg D.ht h)
  exact fun h => (D.lower_top B.top (high_short reg hh hi)).ne (congrArg D.ht h.symm)

omit reg in
theorem paired_of_equal {u t : J} {b d : Bool} (eq : row p = D.value u b + D.value t d)
    (same : p.i = t) : paired p := by
  subst t
  have diff : d ≠ p.b := by
    intro e
    rw [e,row] at eq
    exact hh.sep _ _ _ (add_right_cancel eq)
  rw [bool_neP diff] at eq
  exact ⟨u,b,by
    have k := cancel_right eq
    rw [row,add_assoc,D.partner] at k
    exact k⟩

theorem low_pair (pr : paired p) (tw : twice D (row p)) : low p :=
  (Paired.separated hh pr reg).resolve_right (fun h => one_main reg hh h tw)

structure Oriented (p : D.SinglePair j) (B : ResidualPair D (row p)) : Prop where
  top : p.i ≠ B.k
  left : (which p).info.mate = true ↔ p.i = B.t
  right : p.i ≠ B.z

include tw
theorem orientation : ∃ B : ResidualPair D (row p), Oriented p B := by
  obtain ⟨R⟩ := tw.pair
  by_cases pr : paired p
  · have lo := low_pair reg hh pr tw
    obtain ⟨S,_,same,_⟩ := LowerPanel.Mate.choose_side R hh (low_side reg hh R lo) pr
    refine ⟨S,first_distinct reg hh S tw,iff_of_true ?_ same,fun e => S.distinct hh (same.symm.trans e)⟩
    simp only [which,lo,pr,↓reduceIte]
    split <;> rfl
  have not : (which p).info.mate ≠ true := by
    unfold which
    split_ifs <;> first | contradiction | decide
  exact ⟨R,first_distinct reg hh R tw,iff_of_false not (fun h => pr (paired_of_equal hh R.left h)),
    fun h => pr (paired_of_equal hh R.right h)⟩

theorem data : (which p).info.col = EmptyRow.col p ∧ (which p).info.cat = category p ∧
    (which p).info.off = offset p ∧
    ((which p).info.mate = true → ((which p).info.off == 130) = decide (D.Represented (D.mark p.i))) := by
  rcases all_cases reg hh tw with lo|hi
  · have un := upper_absent reg hh lo tw
    have c := (cat_zero tw.repr).mpr lo
    have lt : D.ht p.i < D.height (D.mark p.k) := lo
    rw [c]
    by_cases pair : paired p <;> by_cases lower : D.Represented (D.mark p.i) <;>
      simp [which,EmptyRow.col,un,lo,pair,lower,offset,lt.le,Form.info]
  have eq : D.height (D.mark p.k) = D.ht p.i := hi
  have off : ¬low p := by unfold low;omega
  rw [(cat_five tw.repr).mpr hi]
  by_cases yes : D.Represented (D.mark p.k) <;> by_cases lower : D.Represented (D.mark p.i) <;>
    by_cases sh : shortUpper p <;>
    simp [which,EmptyRow.col,off,yes,lower,sh,offset,hi,eq,Form.info]

end DoubleSheet

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.DoubleSheet.orientation
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.DoubleSheet.data
