import Reservations.DonorAdvancePanel
import Reservations.PrimaryLocalMateCount

/-! # §13. Joint counts for the paired low double owner

One of the two lower indices is the owner's own lower index.
Its sign is the complement of the sign already read at that index.
Use an ignored orientation at the owner to retain the five-coin law.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.LowerPanel.Joint
open Finset Parity Classical LocalBits UpperPanel DonorTickets SharedBits
open Mate (ids signs)
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {p : D.SinglePair j} {Z : D.Family}
    (P : ResidualPair D (row p)) (reg : D.Regular) (hh : D.Distinct)
    (lt : D.ht p.i < D.ht P.k) (same : p.i = P.t) (bit : p.b = !P.e)

def second (w : Base) := w 2 + w 3
def signs' (s : Coins) : Coins := ![s 0,!(s 4),s 2,s 3,s 4]
def secondary (w : Base) (s : Coins) := charge w (second w) (w 3) (signs' s)

theorem secondary_count : 16 * ∑ w : Base, ∑ s, secondary w s = 960 := by decide +kernel

theorem exchange : ∀ x d c h f k : F, ∀ p a w b g : Bool,
    c + f = 0 → pass x d c h f k p a w b g = true →
      pass x d f k c h p a (!w) g b = true := by decide +kernel

theorem swap_primary {x : Mask A} {s : J → Bool} (act : x (D.mark P.k) = 0)
    (h : primaryPanel P x s) : primaryPanel P.swap x s := by
  have eq := act
  rw [P.owner,map_add] at eq
  have ef : x (D.value P.t P.e) = x (D.value P.z P.f) :=
    add_right_cancel (eq.trans (double_zero _).symm)
  refine ⟨h.1,?_,?_⟩
  · change x (D.value P.k (!P.d)) = _ + x (D.value P.z P.f)
    rw [←D.mark_partner,map_add,act,add_zero,←ef]
    exact h.2.1
  have t := h.2.2
  unfold hit at t ⊢
  apply ite_eq_left
  have ok : pass (x (D.value p.i p.b)) (x (D.mark p.i)) (x (D.value P.t P.e))
      (x (D.mark P.t)) (x (D.value P.z P.f)) (x (D.mark P.z))
      (decide (s p.k = p.c)) (decide (s p.i = p.b)) (decide (s P.k = P.d))
      (decide (s P.t = P.e)) (decide (s P.z = P.f)) = true := by
    split at t
    · assumption
    contradiction
  change pass _ _ (x (D.value P.z P.f)) (x (D.mark P.z)) (x (D.value P.t P.e))
    (x (D.mark P.t)) (decide (s p.k = p.c)) (decide (s p.i = p.b))
    (decide (s P.k = !P.d)) (decide (s P.z = P.f)) (decide (s P.t = P.e)) = true
  rw [flip_flag]
  exact exchange _ _ _ _ _ _ _ _ _ _ _ eq ok

include reg hh lt
theorem mate_mass (g : Base → F → F → Coins → ℕ) (u : Base → F → F)
    (a d : Base → F) (c : Coins → Coins)
    (ha : ∀ x, a (observe (base P) x) = x (D.value p.i p.b))
    (hd : ∀ x, d (observe (base P) x) = x (D.mark p.i))
    (hc : ∀ s, c (signs P s) = coins P s) (n : ℕ)
    (check : 16 * ∑ w : Base, ∑ s, g w (a w) (d w) (c s) = n) :
    ticks D (panel P g u) ≤ (n:ℝ) := by
  let U := fun w : Base => u w (a w)
  let G := fun (w : Base) s => (g w (a w) (d w) (c s) : ℝ)
  have eq := cancel_right (show row p = D.mark p.k + D.value p.i p.b from rfl)
  have up := D.lower_top (top_add_below P.top (below_of_top_lt (D.top _ _) lt))
    (show D.Below (D.ht p.k) (row p + D.value p.i p.b) by rw [eq]; exact D.mark_lower _)
  have f := D.adjoin_fresh (fresh_base P hh) (D.top P.k P.d) (D.bound _) (below_base P)
  have f' := D.adjoin_fresh f (D.top p.k p.c) (D.bound _) (by
    rintro (_|i)
    · exact value_below_of_lt _ up
    exact fun l hl => below_base P i l (up.le.trans hl))
  have h := D.oriented_table reg.complete f' (ids P) (Mate.sign_ok P hh lt)
    (flags P) (expanded a U G)
  rw [expanded_eq] at h
  rw [ticks]
  refine le_trans (b := 32768 * (tally G / (2:ℝ)^11)) ?_ ?_
  · erw [← h]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply D.mean_mono
    intro x s
    change ind (panel P g u x s) ≤
      if x (D.value p.k p.c) = a (observe (base P) x) then
        if x (D.value P.k P.d) = U (observe (base P) x) then
          G (observe (base P) x) (signs P s) else 0 else 0
    by_cases h : panel P g u x s
    · rw [ind,ite_eq_left h]
      unfold U G
      rw [ha,hd,hc,ite_eq_left h.1,ite_eq_left h.2.1,h.2.2,Nat.cast_one]
    rw [ind,ite_eq_right h]
    have nn : 0 ≤ G (observe (base P) x) (signs P s) := by unfold G; positivity
    split_ifs <;> first | exact nn | exact le_rfl
  apply le_of_eq
  rw [←mul_div_assoc,mul_div_right_comm,show (32768:ℝ) / 2^11 = 16 by norm_num,←check]
  simp only [tally,Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat]
  apply congrArg (fun u : ℝ => 16 * u)
  refine sum_congr (by ext i; simp) fun w _ => ?_
  exact sum_congr (by ext i; simp) (fun _ _ => rfl)

include same bit
theorem mate_joint :
    ticks D (primaryPanel P) + ticks D (edgePanel P.swap) ≤ 1728 + 960 := by
  have a := mate_mass P reg hh lt hit (fun w y => y + w 0) Mate.slot (fun w => w 1)
    Mate.orient (fun x => by rw [same,bit,←D.mark_partner,map_add];rfl)
    (fun x => by rw [same];rfl) (Mate.orient_signs P same bit) 1728 Mate.count
  have b := mate_mass P.swap reg hh lt charge (fun _ _ => 0) second (fun w => w 3)
    signs' (fun x => by rw [same,bit,←D.mark_partner,map_add];rfl)
    (fun x => by rw [same];rfl) (fun s => by
      funext i
      fin_cases i <;> try rfl
      change (!(decide (s P.t = P.e))) = decide (s p.i = p.b)
      rw [same,bit,flip_flag]) 960 secondary_count
  exact_mod_cast add_le_add a b

end Reservations.Selection.System.Transfer.LowerPanel.Joint
#print axioms Reservations.Selection.System.Transfer.LowerPanel.Joint.mate_joint
