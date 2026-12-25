import Reservations.DonorAdvanceRebate
import Reservations.DonorNextSpreadPaid

/-! # §13. A high Q facing a paired double P

Read the P label directly from the selected double sheet. The high
endpoint recovers each uncovered cut out of its own invoice. The other
live draws are paid by the inactive and covered counts.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry PartnerCharge SharedBits
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

namespace HighRebate
variable (a : Adj Z j k) (e : D.mark j = D.mark k + D.value i b)
    (hp : Z j = .single p) (hq : Z k = .single q)
    (rp : D.Represented (row p)) (t : q.i = i) (hi : high p)

include reg hh a e hq rp t in
theorem paired_position (w : SheetsRich Z raw M) (lo : lowPair q) (tw : twice D (row q)) :
    ((M k).pick (D.value i b)).side.port = Absent.p11 := by
  have E := edge reg hh a p q e
  have rep : D.Represented (D.mark q.i) := (E.flip.owner hh t) ▸ rp
  have form : DoubleSheet.which q = .pairedFull := by
    simp only [DoubleSheet.which,show low q from lo.1,lo.2,rep,↓reduceIte]
  obtain ⟨B,_,m⟩ := (w q hq tw.repr).doubled lo.1 tw
  have pp := (((w q hq tw.repr).localRow.port E.flip.left ⟨j,E.flip.slot⟩).2.atP t
    (E.flip.p_exclusive hh t)).1
  rw [m,show ((DoubleSheet.which q).table.plan B).menu.pick (D.value i b) =
      (DoubleSheet.which q).table.choice B (RSingle.entry E.flip) from
      ((DoubleSheet.which q).table.plan B).pick hh (RSingle.entry E.flip),form] at pp ⊢
  unfold DoubleSheet.choice at pp ⊢
  split_ifs at pp ⊢ <;> first | rfl | contradiction

include reg hh a e hp hq rp t hi

theorem detected {x : Mask A} {s : J → Bool} (hit : remainder Z (omitted Z) j k i b x s)
    (act : x (D.mark p.k) = 0) : HighSpread.covered Z p k i b x s := by
  rcases HighSpread.cut_or_covered reg hh a hp hq t hit.1 act with ⟨pre,_,pos,y,mark,off⟩|seen
  · have own := (edge reg hh a p q e).flip.owner hh t
    rw [t] at own
    obtain rfl := hh.inj (own.symm.trans mark)
    exact (hit.2.1 (.inr (cut_of_live reg hh a hp hi rp own hit.1 pre pos off))).elim
  exact ⟨hit.1,act,seen.1⟩

theorem covered_bound (raw : J → ℕ) :
    adjusted Z (cost Z raw) j k ≤ 1024 + ticks D (HighSpread.covered Z p k i b) := by
  refine (new ..).trans ((adjusted_upper hh a e _).trans ?_)
  apply le_trans _ (add_le_add_left (EmptyRow.inactive_limit reg hh a e p.k) _)
  unfold ticks
  rw [←mul_add,←D.mean_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  by_cases hit : remainder Z (omitted Z) j k i b x s
  · rw [ind_oneP hit]
    by_cases act : x (D.mark p.k) = 0
    · rw [ind_oneP (detected reg hh a e hp hq rp t hi hit act)]
      exact le_add_of_nonneg_left (ind_nonneg _)
    rw [ind_oneP (show live Z j k i b x s ∧ x (D.mark p.k) ≠ 0 from ⟨hit.1,act⟩)]
    exact le_add_of_nonneg_right (ind_nonneg _)
  rw [ind_zeroP hit]
  exact add_nonneg (ind_nonneg _) (ind_nonneg _)

theorem both_prices (w : SheetsRich Z raw M) (pick : Pick Z p (raw j))
    (lo : lowPair q) (tw : twice D (row q)) :
    Due Z (cost Z raw) M j k i b ∧ Due Z (cost Z raw) M k j i b := by
  have E := edge reg hh a p q e
  have col : EmptyRow.col p = false := by
    rw [EmptyRow.col,E.same]
    exact decide_eq_false (DoubleSheet.upper_absent reg hh lo.1 tw)
  have mem := (LocalMenus.localData reg hh w.localMenus).listedAt a ((marked_iff hp).mpr rp)
  rw [show column Z j = false by rw [column,hp];exact col] at mem
  change (LocalMenus.picks (D:=D) M j k).side.port ∈ _ at mem
  rw [LocalMenus.picks,E.label] at mem
  have tag := ((w p hp rp).localRow.port E.left ⟨k,e⟩).2
  have price := HighSpread.covered_price reg hh a e hp hq t hi w pick rp col mem
    (tag.atQ t).1 (tag.cat.trans ((cat_five rp).mpr hi)) tag.reps
  have bill := (covered_bound reg hh a e hp hq rp t hi raw).trans price
  unfold Due quote
  rw [adjusted_symm Z _ j k,paired_position reg hh a e hq rp t w lo tw]
  exact ⟨bill.trans (Nat.cast_le.mpr (min_le_right ..)),bill.trans (Nat.cast_le.mpr (min_le_left ..))⟩

end HighRebate
end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighRebate.both_prices
