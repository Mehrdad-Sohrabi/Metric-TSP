import Reservations.DonorAdvanceCross

/-! # §13. The same low-double reservation pays upper and lower incidences

When the residual is a mark, competing requests are disjoint.
Otherwise an actual primary cell requires activity at the upper mark.
Only the part with a zero first lower slot can be requested twice.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.LowerPanel.Joint
open Finset Parity Classical LocalBits UpperPanel FixedShares DonorTickets SharedBits
open FixedShares.PortLaw DonorGeometry
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k m : J} {p : D.SinglePair j} {Z : D.Family}
    {P : ResidualPair D (row p)} {x : Mask A} {s : J → Bool} {l : Layout}
    (reg : D.Regular) (hh : D.Distinct)

def firstEvent (P : ResidualPair D (row p)) : SharedBits.Event J A := fun x s =>
  primaryPanel P x s ∧ ((∃ r, D.mark r = row p) ∨ x (D.mark P.k) = 0)

def secondEvent (P : ResidualPair D (row p)) : SharedBits.Event J A := fun x s =>
  primaryPanel P x s ∧ ¬(∃ r, D.mark r = row p) ∧ x (D.mark P.k) = 0 ∧
    x (D.value p.i p.b) = 0

theorem onLive (h : primaryPanel P x s) (act : x (D.mark P.k) = 0) :
    panel P liveBill (fun w y => y + w 0) x s := by
  have t := act
  rw [P.owner,map_add] at t
  refine ⟨h.1,h.2.1,?_⟩
  unfold liveBill
  rw [ite_eq_left (show observe (base P) x 0 + observe (base P) x 2 = 0 from t)]
  exact h.2.2

variable (g : Boost p) (fit : Fits P l)
include reg hh g fit
theorem capacity : ticks D (firstEvent P) + ticks D (secondEvent P) ≤ (l.style.cap : ℝ) := by
  have lt := DoubleSheet.low_side reg hh P g.1
  by_cases yes : ∃ r, D.mark r = row p
  · have empty : ticks D (secondEvent P) = 0 := by
      simp [ticks,secondEvent,yes,ind,D.mean_const]
    rw [empty,add_zero,←l.main_count]
    apply le_trans _ (count P reg hh lt g.2.2 fit hit (fun w y => y + w 0))
    exact ticks_mono fun _ _ h => h.1
  refine le_trans ?_ (show ((amount liveBill l + amount zeroBill l : ℕ) : ℝ) ≤ _ by
    exact_mod_cast budget l)
  rw [Nat.cast_add]
  apply add_le_add
  · apply le_trans _ (count P reg hh lt g.2.2 fit liveBill (fun w y => y + w 0))
    exact ticks_mono fun _ _ h => onLive h.1 (h.2.resolve_left yes)
  apply le_trans _ (count P reg hh lt g.2.2 fit zeroBill (fun w y => y + w 0))
  apply ticks_mono
  intro x s h
  have t := onLive h.1 h.2.2.1
  refine ⟨t.1,t.2.1,?_⟩
  rw [zeroBill,ite_eq_left h.2.2.2]
  exact t.2.2

variable (hp : Z j = .single p) (off : ¬D.pairedChild j)
include hp off
omit g fit in
theorem common_claim {v w : A} (ne : v ≠ w) (r : D.Represented (row p))
    (cover : ∀ x s, x (D.mark j) = 0 → primary Z j x s → primaryPanel P x s) :
    primaryCount Z j + (ticks D (call Z P v) + ticks D (call Z P w)) ≤
      ticks D (firstEvent P) + ticks D (secondEvent P) := by
  have first_ok (x : Mask A) (s : J → Bool) (act : x (D.mark j) = 0)
      (h : primary Z j x s) : firstEvent P x s := by
    refine ⟨cover x s act h,?_⟩
    rcases primary_local reg hh p hp off r h with ⟨_,r,e,_⟩|⟨C,t⟩
    · exact .inl ⟨r,e.symm⟩
    right
    rcases P.cases_pair hh C with rfl|rfl <;> exact t.2.1
  unfold primaryCount chargeMean ticks
  rw [←mul_assoc,show (16384:ℝ)*2 = 32768 by norm_num,←mul_add,←mul_add,←mul_add,
    ←D.mean_add,←D.mean_add,←D.mean_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  dsimp only
  have first {v} (h : call Z P v x s) : firstEvent P x s := ⟨h.1,.inr h.2.2.2.2.1⟩
  have nn := ind_nonneg (secondEvent P x s)
  by_cases a : call Z P v x s
  · have np := a.2.2.2.1
    by_cases b : call Z P w x s
    · have u := crossing reg hh a b ne
      have second : secondEvent P x s := ⟨a.1,u.2,a.2.2.2.2.1,u.1⟩
      simp [ind,np,a,b,first a,second]
    rw [ind_zeroP np,ind_oneP a,ind_zeroP b,ind_oneP (first a),mul_zero,zero_add,add_zero]
    exact le_add_of_nonneg_right nn
  by_cases b : call Z P w x s
  · rw [ind_zeroP b.2.2.2.1,ind_zeroP a,ind_oneP b,ind_oneP (first b),mul_zero,zero_add,zero_add]
    exact le_add_of_nonneg_right nn
  rw [ind_zeroP a,ind_zeroP b,zero_add,add_zero]
  by_cases h : primary Z j x s
  · by_cases act : x (D.mark j) = 0
    · rw [ind_oneP h,ind_oneP (first_ok x s act h)]
      rw [show miss (D.mark j) x = 1 from ind_oneP act,one_mul]
      exact le_add_of_nonneg_right nn
    simp only [miss,ind,ite_eq_right act,zero_mul]
    exact add_nonneg (ind_nonneg _) nn
  rw [ind_zeroP h,mul_zero]
  exact add_nonneg (ind_nonneg _) nn

theorem combined {v w : A} (ne : v ≠ w) :
    primaryCount Z j + (ticks D (call Z P v) + ticks D (call Z P w)) ≤ (l.style.cap : ℝ) :=
  (common_claim reg hh hp off ne g.2.1.repr
    (fun _ _ => primary_mem P reg hh (DoubleSheet.low_side reg hh P g.1)
      g.2.2 hp off g.2.1.repr)).trans (capacity reg hh g fit)

end Reservations.Selection.System.Transfer.LowerPanel.Joint
#print axioms Reservations.Selection.System.Transfer.LowerPanel.Joint.combined
