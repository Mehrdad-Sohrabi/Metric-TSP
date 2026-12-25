import Reservations.DonorAdvanceUnaligned
import Reservations.DonorAdvancePanel

/-! # §13. Counting an arbitrary upper-slot charge in the three possible layouts

The sign count and both upper pivots are the same in all layouts.
A fresh mark and slot leave six free binary mask coordinates. In
the dependent cases there are only five.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.LowerPanel.Joint
open Finset Parity Classical LocalBits UpperPanel FixedShares DonorTickets SharedBits
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {p : D.SinglePair j}
    (P : ResidualPair D (row p)) (reg : D.Regular) (hh : D.Distinct)
    (lt : D.ht p.i < D.ht P.k) (no : ¬ paired p)

abbrev Bill := Base → F → F → Coins → ℕ

def amount (g : Bill) : Layout → ℕ
  | .independent => 4 * ∑ z : Option (Option (Fin 4)) → F, ∑ s : Coins,
      g (z ∘ some ∘ some) (z none) (z (some none)) s
  | .marked m => 8 * ∑ z : PanelState, ∑ s : Coins, g (z ∘ some) (z none) (m.read (z ∘ some)) s
  | .one a opp => 8 * ∑ z : PanelState, ∑ s : Coins,
      g (z ∘ some) (a.read (z ∘ some) + if opp then z none else 0) (z none) s

def strong (z : Base) (x d : F) (s : Coins) : ℕ :=
  if charge z x d s = 1 ∧ ¬(x+z 0=0 ∧ d=0 ∧ s 0 = false ∧ s 1 = true ∧ z 1 ≠ 0)
  then 1 else 0

def strongPanel (P : ResidualPair D (row p)) := panel P strong (fun _ _ => 0)

include reg hh lt no
theorem tally_bound (g : Bill) (u : Base → F → F)
    {R : Type} [Fintype R] [DecidableEq R] {v : R → A}
    (fr : D.Fresh v) (lo : ∀ i, D.Below (D.ht P.k) (v i))
    (z : (R → F) → Base) (a d : (R → F) → F)
    (he : ∀ x, z (observe v x) = observe (base P) x)
    (ha : ∀ x, a (observe v x) = x (D.value p.i p.b))
    (hd : ∀ x, d (observe v x) = x (D.mark p.i))
    (n : ℕ) (eq : 32768 / ((2:ℝ)^(Fintype.card R + 7)) = (n:ℝ)) :
    ticks D (panel P g u) ≤ ((n * ∑ w : R → F, ∑ s : Coins, g (z w) (a w) (d w) s : ℕ) : ℝ) := by
  let U := fun w : R → F => u (z w) (a w)
  let G := fun (w : R → F) s => (g (z w) (a w) (d w) s : ℝ)
  have up := (fstLow P lt no).ki
  have f := D.adjoin_fresh fr (D.top P.k P.d) (D.bound _) lo
  have f' := D.adjoin_fresh f (D.top p.k p.c) (D.bound _) (by
    rintro (_|i)
    · exact value_below_of_lt _ up
    exact fun l hl => lo i l (up.le.trans hl))
  have h := D.oriented_table reg.complete f' (indices P) (sign_independent P hh lt no)
    (flags P) (expanded a U G)
  rw [expanded_eq] at h
  simp only [Fintype.card_option,Fintype.card_fin,add_assoc] at h
  rw [ticks]
  refine le_trans (b := 32768 * (tally G / (2:ℝ)^(Fintype.card R + 7))) ?_ ?_
  · erw [← h]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply D.mean_mono
    intro x s
    change ind (panel P g u x s) ≤
      if x (D.value p.k p.c) = a (observe v x) then
        if x (D.value P.k P.d) = U (observe v x) then G (observe v x) (coins P s) else 0 else 0
    by_cases h : panel P g u x s
    · rw [ind,ite_eq_left h]
      unfold U G
      rw [ha,hd,he,ite_eq_left h.1,ite_eq_left h.2.1,h.2.2,Nat.cast_one]
    rw [ind,ite_eq_right h]
    have nn : 0 ≤ G (observe v x) (coins P s) := by unfold G; positivity
    split_ifs <;> first | exact nn | exact le_rfl
  apply le_of_eq
  rw [←mul_div_assoc,mul_div_right_comm,eq]
  simp only [tally,Nat.cast_mul,Nat.cast_sum]
  apply congrArg (fun v : ℝ => (n:ℝ) * v)
  refine sum_congr (by ext i; simp) fun w _ => ?_
  exact sum_congr (by ext i; simp) (fun _ _ => rfl)

theorem count {l : Layout} (fit : Fits P l) (g : Bill) (u : Base → F → F) :
    ticks D (panel P g u) ≤ (amount g l : ℝ) := by
  cases l
  · exact tally_bound P reg hh lt no g u fit (by
      rintro (_|i)
      · exact value_below_of_lt _ lt
      exact mark_low P lt i)
      (fun z => z ∘ some ∘ some) (fun z => z none) (fun z => z (some none))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) 4 (by norm_num)
  · rename_i m
    obtain ⟨fr,e⟩ := fit
    exact tally_bound P reg hh lt no g u fr (by
      rintro (_|i)
      · exact value_below_of_lt _ lt
      exact below_base P i)
      (fun z => z ∘ some) (fun z => z none) (fun z => m.read (z ∘ some))
      (fun _ => rfl) (fun _ => rfl) (fun x => by rw [e,read_M]; rfl) 8 (by norm_num)
  rename_i a opp
  obtain ⟨fr,e⟩ := fit
  exact tally_bound P reg hh lt no g u fr (mark_low P lt)
    (fun z => z ∘ some) (fun z => a.read (z ∘ some) + if opp then z none else 0) (fun z => z none)
    (fun _ => rfl) (fun x => by
      change a.read (observe (base P) x) + (if opp then x (D.mark p.i) else 0) = _
      rw [←read_X,←e]
      cases opp
      · simp
      simp only [ite_true,←map_add,D.mark_partner,Bool.not_not]) (fun _ => rfl) 8 (by norm_num)

end Reservations.Selection.System.Transfer.LowerPanel.Joint
#print axioms Reservations.Selection.System.Transfer.LowerPanel.Joint.count
