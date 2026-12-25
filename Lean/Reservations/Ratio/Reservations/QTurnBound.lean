import Reservations.QTurnAccounts
import Reservations.DonorNextHighDoublePaid
/-! # §13. The remaining high charge when the paired incidence has a single representation -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry PartnerCharge SharedBits
open Isolated (revise)
open Cover.CycleTree (Represents)
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

namespace Turning
open CompleteIncidence
variable (h : Adj Z j k) (e : D.mark j = D.mark k + D.value i b)
    (hp : Z j = .single p) (hq : Z k = .single q) (t : q.i = i)
    (hi : high p) (ok : D.height (D.mark p.k) < D.ht i ∨ ¬twice D (row q))
include reg hh h e hp hq t hi ok
theorem detected {x : Mask A} {s : J → Bool} (hit : remainder Z (joined Z) j k i b x s)
    (act : x (D.mark p.k) = 0) : HighExact.segment Z p k i b x s := by
  have E := edge reg hh h p q e
  have opp := E.flip.p_ne hh t
  refine ⟨⟨⟨hit.1,fun z => hit.2.1 (.inl z),fun z => hit.2.2 (.inl z)⟩,act⟩,?_⟩
  intro low
  by_cases big : D.height (D.mark p.k) < D.ht i
  · exact hit.2.2 (.inl (.inl (.inl (.inr
      (high_opposite_paid reg hh h hp hq t opp hit.1 act low hi big)))))
  obtain ⟨lowPair,link⟩ := below_if_high reg hh h e p q t hi big
  have up := CompleteIncidence.positive reg hh h hq t opp p hit.1 act
  have shift := lower_positive reg hh h hp hq t opp hit.1 act low
  have sg : s q.k ≠ !q.c := by
    have z : s q.k = q.c := by simpa only [E.same,E.opposite,Bool.not_not] using up.2.2
    rw [z];cases q.c <;> decide
  have ls : s q.i = !q.b := by rw [t,opp,Bool.not_not];exact hit.1.2.1.2.2.2.2.2
  apply hit.2.2
  refine .inr ⟨q,hq,⟨lowPair,ok.resolve_left big⟩,?_,fun r => hit.1.2.2.2 (.inl r),p.i,p.b,link,
    by rw [←E.same];exact act,by rw [t];exact hit.1.2.1.2.2.2.1,low,?_⟩
  · rw [t,opp,Bool.not_not]
    exact hit.1.swap
  simp only [evenSigns,sg,ls,shift.2.2,decide_false,decide_true,pop]
  decide

theorem actual (raw : J → ℕ) :
    adjusted Z (total Z raw) j k ≤ 1024 + ticks D (HighExact.segment Z p k i b) := by
  refine (joint ..).trans ((adjusted_upper hh h e _).trans ?_)
  apply le_trans _ (add_le_add_left (EmptyRow.inactive_limit reg hh h e p.k) _)
  unfold ticks
  rw [←mul_add,←D.mean_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  by_cases hit : remainder Z (joined Z) j k i b x s
  · rw [ind_oneP hit]
    by_cases act : x (D.mark p.k) = 0
    · rw [ind_oneP (detected reg hh h e hp hq t hi ok hit act)]
      exact le_add_of_nonneg_left (ind_nonneg _)
    rw [ind_oneP (show live Z j k i b x s ∧ x (D.mark p.k) ≠ 0 from ⟨hit.1,act⟩)]
    exact le_add_of_nonneg_right (ind_nonneg _)
  rw [ind_zeroP hit]
  exact add_nonneg (ind_nonneg _) (ind_nonneg _)

theorem both_prices (w : SheetsExact Z raw M)
    (pick : Pick Z p (raw j)) (rp : D.Represented (row p)) (rq : D.Represented (row q))
    (rate : twice D (row p) → DoubleSheet.Rate p (M j) (HighDouble.tariff (raw j))) :
    Due Z (total Z raw) M j k i b ∧ Due Z (total Z raw) M k j i b := by
  have bill := actual reg hh h e hp hq t hi ok raw
  have price : let z := 1024 + ticks D (HighExact.segment Z p k i b)
               z ≤ (quote M j k (D.value i b):ℝ) ∧ z ≤ (quote M k j (D.value i b):ℝ) := by
    by_cases tw : twice D (row p)
    · exact LocalMenus.upper_double reg hh w.localMenus h e hp hq rq t hi tw pick (rate tw)
    exact w.upper reg hh h e hp hq rp rq t hi tw
  unfold Due
  rw [adjusted_symm Z _ j k]
  exact ⟨bill.trans price.1,bill.trans price.2⟩

end Turning
end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Turning.both_prices
