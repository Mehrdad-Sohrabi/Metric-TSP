import Reservations.DonorAdvanceCombined
import Reservations.DonorAdvanceLowerCell
import Reservations.DonorAdvanceMateBill

/-! # §13. Reserve the D payment while serving the paired double's opposite lower slot -/
noncomputable section
namespace Reservations.Selection.System.Transfer.LowerPanel.Joint
open Finset Parity Classical LocalBits UpperPanel FixedShares DonorTickets SharedBits
open FixedShares.PortLaw DonorGeometry
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k : J} {p : D.SinglePair j}
    (P : ResidualPair D (row p)) (reg : D.Regular) (hh : D.Distinct)
    (lt : D.ht p.i < D.ht P.k) (same : p.i = P.t) (bit : p.b = !P.e)

def pairedAmount (g : Bill) :=
  16 * ∑ w : Base, ∑ s : Coins, g w (Mate.slot w) (w 1) (Mate.orient s)

def oppositeAmount (g : Bill) :=
  16 * ∑ w : Base, ∑ s : Coins, g w (second w) (w 3) (signs' s)

theorem pairedLimit : pairedAmount liveBill + pairedAmount zeroBill ≤ 1728 := by decide +kernel
theorem oppositeLimit : oppositeAmount (downCharge 0) + oppositeAmount (downCharge 1) = 768 := by
  decide +kernel

theorem turn_call {Z : D.Family} {x : Mask A} {s : J → Bool} {v : A} :
    call Z P.swap v x s → call Z P v x s := by
  rintro ⟨t,top,none,np,act,req⟩
  have u := swap_primary P.swap act t
  have back : P.swap.swap = P := by cases P; simp [ResidualPair.swap]
  rw [back] at u
  refine ⟨u,top,none,np,act,?_⟩
  rcases req with up|d|d
  · left
    have h := up.1
    change x (D.value P.k (!P.d)) = 0 at h
    change x (D.mark P.k) = 0 at act
    rw [←D.mark_partner,map_add,act,add_zero] at h
    exact ⟨h,up.2⟩
  · exact .inr (.inr d)
  rw [back] at d
  exact .inr (.inl d)

include reg hh lt same bit
theorem pairedMass (g : Bill) : ticks D (panel P g (fun w y => y + w 0)) ≤ (pairedAmount g : ℝ) :=
  mate_mass P reg hh lt g (fun w y => y + w 0) Mate.slot (fun w => w 1)
    Mate.orient (fun x => by rw [same,bit,←D.mark_partner,map_add];rfl)
    (fun x => by rw [same];rfl) (Mate.orient_signs P same bit) _ rfl

theorem paired_capacity : ticks D (firstEvent P) + ticks D (secondEvent P) ≤ 1728 := by
  by_cases yes : ∃ r, D.mark r = row p
  · have empty : ticks D (secondEvent P) = 0 := by
      simp [ticks,secondEvent,yes,ind,D.mean_const]
    have cnt : pairedAmount hit = 1728 := Mate.count
    rw [empty,add_zero,←show ((1728:ℕ):ℝ) = 1728 by norm_num,←cnt]
    exact (ticks_mono fun _ _ h => h.1).trans (pairedMass P reg hh lt same bit hit)
  refine le_trans ?_ (show ((pairedAmount liveBill + pairedAmount zeroBill : ℕ) : ℝ) ≤ 1728 by
    exact_mod_cast pairedLimit)
  rw [Nat.cast_add]
  apply add_le_add
  · apply le_trans _ (pairedMass P reg hh lt same bit liveBill)
    exact ticks_mono fun _ _ h => onLive h.1 (h.2.resolve_left yes)
  apply le_trans _ (pairedMass P reg hh lt same bit zeroBill)
  apply ticks_mono
  intro x s h
  have t := onLive h.1 h.2.2.1
  refine ⟨t.1,t.2.1,?_⟩
  rw [zeroBill,ite_eq_left h.2.2.2]
  exact t.2.2

theorem opposite_capacity :
    ticks D (Adaptive.Model.downPanel P.swap 0) + ticks D (Adaptive.Model.downPanel P.swap 1) ≤ 768 := by
  have side (u : F) : ticks D (Adaptive.Model.downPanel P.swap u) ≤ (oppositeAmount (downCharge u) : ℝ) :=
    mate_mass P.swap reg hh lt (downCharge u) (fun _ _ => u) second (fun w => w 3)
      signs' (fun x => by rw [same,bit,←D.mark_partner,map_add];rfl)
      (fun x => by rw [same];rfl) (fun s => by
        funext i
        fin_cases i <;> try rfl
        change (!(decide (s P.t = P.e))) = decide (s p.i = p.b)
        rw [same,bit,flip_flag]) _ rfl
  refine (add_le_add (side 0) (side 1)).trans_eq ?_
  rw [←Nat.cast_add,oppositeLimit]
  norm_num

end Reservations.Selection.System.Transfer.LowerPanel.Joint
#print axioms Reservations.Selection.System.Transfer.LowerPanel.Joint.paired_capacity
#print axioms Reservations.Selection.System.Transfer.LowerPanel.Joint.opposite_capacity
