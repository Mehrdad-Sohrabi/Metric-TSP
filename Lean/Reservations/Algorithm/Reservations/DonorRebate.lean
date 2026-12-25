import Reservations.DonorSurplus

/-! # Applying the path certificates with endpoint-specific rebates (§13)

The comparison leaves the actual post-omission demand in the Hall flow.
Only the edge bound used to look up the certificate is adjusted.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares
open Finset Parity LocalBits Classical PathHall DonorTickets
set_option maxHeartbeats 3900000
set_option maxRecDepth 14000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {raw : J → ℕ} {i j k l : J}
    {p : D.SinglePair j} {q : D.SinglePair k}

abbrev AdjustedAssignment (Z : D.Family) (raw : J → ℕ) (e : J → J → ℝ) :=
  Score.Assign Score.actual (Adj Z) (adjusted Z e) (stateCost (TwoFlows.reserved Z raw))

theorem words_with_rebates {e : J → J → ℝ} (S : Splits Z raw e)
    (X : AdjustedAssignment Z raw e) : Words Z (enlarged Z raw) where
  nn := enlarged_nn Z raw
  two := by
    intro w hw a b ab ha hb
    have x := (X.two (fun z => z.symm) ab ⟨ha,hw a⟩ ⟨hb,hw b⟩).trans (fits_maximum ..)
    rw [enlarged_cost _ _ _ _ ⟨ha,hw a⟩,enlarged_cost _ _ _ _ ⟨hb,hw b⟩]
    linarith only [x,S.outside w ab,S.outside w ab.symm,S.compare w hw ab]
  three := by
    intro w hw a b d ab bd ad ha hb hd
    have x := (X.three (fun z => z.symm) ab bd ad ⟨ha,hw a⟩ ⟨hb,hw b⟩ ⟨hd,hw d⟩).trans
      (fits_maximum ..)
    rw [enlarged_cost _ _ _ _ ⟨ha,hw a⟩,enlarged_cost _ _ _ _ ⟨hb,hw b⟩,
      enlarged_cost _ _ _ _ ⟨hd,hw d⟩]
    linarith only [x,S.outside w ab,S.inside w ab.symm bd ad,S.outside w bd.symm,
      S.compare w hw ab,S.compare w hw bd]
  four := by
    intro w hw a b d f ab bd df ad bf ha hb hd hf
    have x := (X.four (fun z => z.symm) ab bd df ad bf (adjusted_symm Z e d f)
      ⟨ha,hw a⟩ ⟨hb,hw b⟩ ⟨hd,hw d⟩ ⟨hf,hw f⟩).trans (fits_maximum ..)
    rw [enlarged_cost _ _ _ _ ⟨ha,hw a⟩,enlarged_cost _ _ _ _ ⟨hb,hw b⟩,
      enlarged_cost _ _ _ _ ⟨hd,hw d⟩,enlarged_cost _ _ _ _ ⟨hf,hw f⟩]
    linarith only [x,S.outside w ab,S.inside w ab.symm bd ad,S.inside w bd.symm df bf,
      S.outside w df.symm,S.compare w hw ab,S.compare w hw bd,S.compare w hw df]

end Reservations.Selection.System.Transfer.FixedShares
#print axioms Reservations.Selection.System.Transfer.FixedShares.words_with_rebates
