import Reservations.DonorAdvanceSky

/-! # §13. The observed distribution of an arbitrary high panel test -/
noncomputable section
namespace Reservations.Selection.System.Transfer.UpperPanel.Sky
open Finset Parity Classical LocalBits FixedShares FixedShares.PortLaw
  DonorTickets DonorGeometry SharedBits PartnerCharge
open Cover.CycleTree (Represents)
set_option maxHeartbeats 6500000
set_option maxRecDepth 18500
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k i : J} {b : Bool} {Z : D.Family}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    {P : ResidualPair D (row q)} {t : Option Shape} {raw : J → ℕ}
    (reg : D.Regular) (hh : D.Distinct)

abbrev Test := PanelState → F → Coins → ℕ

def panel (P : ResidualPair D (row q)) (test : Test) (a : PanelState → F) :
    SharedBits.Event J A := fun x s =>
  x (D.value q.k q.c) = a (observe P.rows x) ∧
  x (D.value q.i q.b) = a (observe P.rows x) ∧
  test (observe P.rows x) (x (D.mark q.i)) (coins P s) = 1

def paid (P : ResidualPair D (row q)) (t : Option Shape) :=
  panel P (hits (certifiedAt t) false true) res

include reg hh
theorem bound (P : ResidualPair D (row q)) (lt : D.ht P.k < D.ht q.i)
    (test : Test) (a : PanelState → F)
    {R : Type} [Fintype R] [DecidableEq R] {v : R → A}
    (fr : D.Fresh v) (lo : ∀ i, D.Below (D.ht q.i) (v i))
    (z : (R → F) → PanelState) (d : (R → F) → F)
    (he : ∀ x, z (observe v x) = observe P.rows x)
    (hd : ∀ x, d (observe v x) = x (D.mark q.i))
    (n : ℕ) (eq : 32768 / ((2:ℝ)^(Fintype.card R + 7)) = (n:ℝ)) :
    ticks D (panel P test a) ≤ ((n * ∑ w : R → F, ∑ s : Coins, test (z w) (d w) s : ℕ) : ℝ) := by
  let G := fun (w : R → F) s => (test (z w) (d w) s : ℝ)
  have h := observed reg hh P lt fr lo (fun w => a (z w)) G
  rw [ticks]
  refine le_trans (b := 32768 * (tally G / (2:ℝ)^(Fintype.card R + 7))) ?_ ?_
  · rw [←h]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply D.mean_mono
    intro x s
    by_cases h : panel P test a x s
    · rw [ind,ite_eq_left h]
      unfold G
      rw [hd,he,ite_eq_left h.1,ite_eq_left h.2.1,h.2.2,Nat.cast_one]
    rw [ind,ite_eq_right h]
    have nn : 0 ≤ G (observe v x) (coins P s) := by unfold G; positivity
    split_ifs <;> first | exact nn | exact le_rfl
  apply le_of_eq
  rw [←mul_div_assoc,mul_div_right_comm,eq]
  simp only [tally,Nat.cast_mul,Nat.cast_sum]
  apply congrArg (fun v : ℝ => (n:ℝ) * v)
  refine sum_congr (by ext i; simp) fun w _ => ?_
  exact sum_congr (by ext i; simp) (fun _ _ => rfl)

theorem count (g : Good q) (fit : Fits P t) (test : Test) (a : PanelState → F) :
    ticks D (panel P test a) ≤ (grid test t : ℝ) := by
  have lt := panel_below P reg hh g.1
  cases t with
  | none =>
    exact bound reg hh P lt test a fit (by
      rintro (_|i)
      · exact D.mark_lower _
      exact rows_low P lt i) (fun z => z ∘ some) (fun z => z none)
      (fun _ => rfl) (fun _ => rfl) 4 (by norm_num)
  | some u =>
    change D.mark q.i = value P u at fit
    exact bound reg hh P lt test a (P.fresh hh) (rows_low P lt) id u.read
      (fun _ => rfl) (fun x => by rw [fit,form_read]) 8 (by norm_num)

theorem primary_mem (g : Good q) (fit : Fits P t) (rest : D.ChildRestriction)
    (hq : Z k = .single q) (off : ¬D.pairedChild k)
    (act : x (D.mark k) = 0) (h : primary Z k x s) : paid P t x s := by
  have ev := preliminary_contains reg hh q hq off g.2.1.repr h
  have xa : x (D.value q.i q.b) = x (row q) := by
    rw [row,map_add,active_test Z q ev,zero_add]
  have xp : x (D.value q.k q.c) = x (row q) := by
    rw [q.pair,map_add] at act
    rw [←xa,←cancel_left act.symm,zero_add]
  refine ⟨xp.trans (observed_res P x),xa.trans (observed_res P x),?_⟩
  unfold hits
  exact ite_eq_left (accepted_event hh rest (panel_below P reg hh g.1)
    (gate reg hh g fit) hq ev xp xa)

end Reservations.Selection.System.Transfer.UpperPanel.Sky
#print axioms Reservations.Selection.System.Transfer.UpperPanel.Sky.count
