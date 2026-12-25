import Reservations.DonorAdvanceWitness
import Reservations.DonorAdvanceGrid

/-! # §13. Joint panel estimates for the dependent upper incidences

The primary panel and the residual incidence may require different
values at the upper pivot. Each value is a deterministic function of
the same five lower mask coordinates. Apply the product law separately
to the two assignments, then add the two bounds.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.LowerPanel.Joint
open Finset Parity Classical LocalBits UpperPanel FixedShares DonorTickets SharedBits
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {p : D.SinglePair j} {Z : D.Family} {r : Witness.Form}
    (P : ResidualPair D (row p)) (reg : D.Regular) (hh : D.Distinct)
    (lt : D.ht p.i < D.ht P.k) (no : ¬ paired p) (rel : Related P r)

def panel (P : ResidualPair D (row p)) (g : Base → F → F → Coins → ℕ)
    (u : Base → F → F) : SharedBits.Event J A := fun x s =>
  x (D.value p.k p.c) = x (D.value p.i p.b) ∧
  x (D.value P.k P.d) = u (observe (base P) x) (x (D.value p.i p.b)) ∧
  g (observe (base P) x) (x (D.value p.i p.b)) (x (D.mark p.i)) (coins P s) = 1

def primaryPanel (P : ResidualPair D (row p)) := panel P hit (fun w y => y + w 0)
def edgePanel (P : ResidualPair D (row p)) := panel P charge (fun _ _ => 0)

theorem hit_count (r : Witness.Form) : grid r hit = r.cap := by
  cases r
  · exact count_d0101.1
  exact count_d1111.1

include reg hh lt no
theorem panel_mass (g : Base → F → F → Coins → ℕ) (u : Base → F → F)
    {v : Option (Fin 4) → A} (fr : D.Fresh v) (lo : ∀ i, D.Below (D.ht P.k) (v i))
    (he : ∀ x, observe v x ∘ some = observe (base P) x)
    (ha : ∀ x, first r (observe v x) = x (D.value p.i p.b))
    (hd : ∀ x, mark r (observe v x) = x (D.mark p.i)) :
    ticks D (panel P g u) ≤ (grid r g : ℝ) := by
  let U := fun w : PanelState => u (w ∘ some) (first r w)
  let G := fun (w : PanelState) s => (g (w ∘ some) (first r w) (mark r w) s : ℝ)
  have up := (fstLow P lt no).ki
  have f := D.adjoin_fresh fr (D.top P.k P.d) (D.bound _) lo
  have f' := D.adjoin_fresh f (D.top p.k p.c) (D.bound _) (by
    rintro (_|i)
    · exact value_below_of_lt _ up
    exact fun l hl => lo i l (up.le.trans hl))
  have h := D.oriented_table reg.complete f' (indices P) (sign_independent P hh lt no)
    (flags P) (expanded (first r) U G)
  rw [expanded_eq] at h
  simp only [Fintype.card_option,Fintype.card_fin,add_assoc] at h
  rw [ticks]
  refine le_trans (b := 32768 * (tally G / (2:ℝ)^12)) ?_ ?_
  · erw [← h]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply D.mean_mono
    intro x s
    change ind (panel P g u x s) ≤
      if x (D.value p.k p.c) = first r (observe v x) then
        if x (D.value P.k P.d) = U (observe v x) then G (observe v x) (coins P s) else 0 else 0
    by_cases h : panel P g u x s
    · rw [ind,ite_eq_left h]
      unfold U G
      rw [ha,hd,he,ite_eq_left h.1,ite_eq_left h.2.1,h.2.2,Nat.cast_one]
    rw [ind,ite_eq_right h]
    have nn : 0 ≤ G (observe v x) (coins P s) := by unfold G; positivity
    split_ifs <;> first | exact nn | exact le_rfl
  apply le_of_eq
  rw [←mul_div_assoc,mul_div_right_comm,show (32768:ℝ) / 2^12 = 8 by norm_num]
  simp only [tally,grid,Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat]
  apply congrArg (fun u : ℝ => 8 * u)
  refine sum_congr (by ext i; simp) fun w _ => ?_
  exact sum_congr (by ext i; simp) (fun _ _ => rfl)

include rel
theorem mass (g : Base → F → F → Coins → ℕ) (u : Base → F → F) :
    ticks D (panel P g u) ≤ (grid r g : ℝ) := by
  cases r
  · have e : D.mark p.i = M P .chf := rel
    exact panel_mass P reg hh lt no g u (fresh_d0101 P hh rel) (by
      rintro (_|i)
      · exact value_below_of_lt _ lt
      exact below_base P i)
      (fun _ => rfl) (fun _ => rfl) (fun x => by rw [e,read_M]; rfl)
  have e : D.value p.i (!p.b) = X P .hf := rel
  exact panel_mass P reg hh lt no g u (fresh_d1111 P hh lt no rel) (mark_low P lt)
    (fun _ => rfl) (fun x => by
      change Slot.hf.read (observe (base P) x) + x (D.mark p.i) = _
      rw [←read_X,←e,←map_add,D.mark_partner,Bool.not_not]) (fun _ => rfl)

theorem joint_mass :
    ticks D (primaryPanel P) + ticks D (edgePanel P) ≤ (r.cap : ℝ) + 992 := by
  have a := mass P reg hh lt no rel hit (fun w y => y + w 0)
  have b := mass P reg hh lt no rel charge (fun _ _ => 0)
  rw [hit_count] at a
  rw [charge_count] at b
  push_cast at b
  exact add_le_add a b

omit rel in
theorem primary_mem {x : Mask A} {s : J → Bool} (hp : Z j = .single p) (off : ¬ D.pairedChild j)
    (rep : D.Represented (row p)) (act : x (D.mark j) = 0) (h : primary Z j x s) :
    primaryPanel P x s := by
  have ev := preliminary_contains reg hh p hp off rep h
  have xa : x (D.value p.i p.b) = x (row p) := by
    rw [row,map_add,active_test Z p ev,zero_add]
  have xp : x (D.value p.k p.c) = x (row p) := by
    rw [p.pair,map_add] at act
    rw [←xa,←cancel_left act.symm,zero_add]
  refine ⟨xp.trans xa.symm,?_,hit_one P hh lt no hp ev xp xa⟩
  change _ = x (D.value p.i p.b) + x (D.value P.t P.e)
  rw [xa,(congrArg x P.left).trans (map_add _ _ _),add_assoc,double_zero,add_zero]

end Reservations.Selection.System.Transfer.LowerPanel.Joint
#print axioms Reservations.Selection.System.Transfer.LowerPanel.Joint.joint_mass
