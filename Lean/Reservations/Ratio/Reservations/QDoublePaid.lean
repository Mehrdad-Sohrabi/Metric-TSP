import Reservations.QDoubleBonus
/-! # §13. Both quotes at a complete low double pair are paid by the physical residual and its surplus -/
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

def funded (Z : D.Family) (raw : J → ℕ) (M : J → Menu (A:=A)) (j k i : J) (b : Bool) :=
  adjusted Z (credits Z raw) j k ≤ (quote M j k (D.value i b):ℝ)

variable (h : Adj Z j k) (e : D.mark j = D.mark k + D.value i b)

theorem priced.fund (hh : D.Distinct) (h : Adj Z j k) (e : D.mark j = D.mark k + D.value i b)
    (z : priced Z M j k i b) : funded Z raw M j k i b :=
  (credit_le ..).trans ((adjusted_upper hh h e _).trans z)

theorem paid_both (hh : D.Distinct) (h : Adj Z j k) (e : D.mark j = D.mark k + D.value i b)
    (z : priced Z M j k i b ∧ priced Z M k j i b) :
    funded Z raw M j k i b ∧ funded Z raw M k j i b :=
  ⟨z.1.fund hh h e, z.2.fund hh h.symm (cancel_right e).symm⟩

variable (hp : Z j = .single p) (hq : Z k = .single q) (t : q.i = i)
include reg hh h e hp hq t
theorem extra_bound (good : Boost p) (raw : J → ℕ) :
    adjusted Z (credits Z raw) j k ≤ 1072 := by
  have E := edge reg hh h p q e
  have m := E.flip.owner hh t
  rw [t] at m
  have pay : Receives Z j k := ⟨p,hp,good,i,b,m,E.label⟩
  have debit := (after_bonus Z raw j k).trans
    (sub_le_sub (adjusted_upper hh h e (omitAt Z)) (le_refl _))
  have z := QSingle.charge_split reg hh h e p
  rcases LowerPanel.joint_counts reg hh good.2.2 hp h hq t e good.1 good.2.1 with a|a
  · linarith only [debit,z,a,bonus_nn Z raw j k]
  obtain ⟨p',hp',off⟩ := single_of_code (Z:=Z) h.facts.1.1
  have pri := remaining_upper reg hh p hp off good.2.1.repr
  have le : (1744:ℝ) - primaryCount Z j ≤ bonus Z raw j k := by
    rw [bonus,ite_eq_left pay,surplus,ite_eq_left h.actual_path,local_single _ p hp,
      lift_eq hp good,firstCount,ite_eq_left good.2.1.repr]
    apply le_trans _ (le_max_right _ _)
    unfold liftCount
    split <;> norm_num
  linarith only [debit,z,a,le,pri]

theorem doubles_paid {n : J → ℕ} (v : LocalMenus Z n M)
    (rp : D.Represented (row p)) (rq : D.Represented (row q))
    (lo : low p) (tw : twice D (row p))
    (rate : DoubleSheet.Rate p (M j) (if paired p then 1056 else 1072)) :
    funded Z raw M j k i b ∧ funded Z raw M k j i b := by
  by_cases mate : paired p
  · rw [ite_eq_left mate] at rate
    exact paid_both hh h e (QDouble.both_sides reg hh h hp hq t e lo v rp rq tw mate rate)
  rw [ite_eq_right mate] at rate
  have E := edge reg hh h p q e
  have mark := E.flip.owner hh t
  rw [t] at mark
  obtain ⟨m,r,y⟩ := v.partner reg hh h e hp hq rp rq t
  obtain ⟨a,d⟩ := rate mark ⟨k,e⟩ _ m r y
  have c := extra_bound reg hh h e hp hq t ⟨lo,tw,mate⟩ raw
  unfold funded quote
  rw [adjusted_symm Z _ j k]
  exact ⟨c.trans (by exact_mod_cast d), c.trans (by exact_mod_cast a)⟩

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.doubles_paid
