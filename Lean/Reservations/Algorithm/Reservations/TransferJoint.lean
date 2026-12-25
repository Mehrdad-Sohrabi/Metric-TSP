import Reservations.TransferActivePair
import Reservations.TransferPairCommon

/-!
# Joint payments by one type-zero donor at the same marked top

The mutual singleton pays a full unit in total on a positive test.
The full regime and the part of that test at owner mark bit one are
disjoint. Their conditional masses are at least 1/4 and 1/8.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j M N : J} {d : Bool}
    {w : OwnerPlan Z} {a : Tickets D}

theorem mixed_panel (reg : D.Regular) (hh : D.Distinct) (hw : NeedsReadable w)
    (hfr : FullRegimeNeed w) (ex : TopExclusion D) (pairs : PairFunding w)
    (q : D.SinglePair j) (hpc : ¬D.pairedChild j)
    (e : D.mark q.k + D.mark q.i = D.value M d)
    (top : D.Top (D.ht N) (D.mark q.k)) 
    (ti : D.Top (D.ht N) (D.mark q.i)) (lt : D.ht N < D.ht q.i)
    (low : D.ht M < D.ht N)
    (one : number (Z q.k).code = 0 ∨ number (Z q.i).code = 0)
    (b C z : Bool) :
    3/256 ≤ D.stageMean j b C (if z then !C else false)
      (panelExcess (Profile.single q) (if z then 55 else 33) (w.src j q.k q.c) (w.src j q.i q.b)) := by
  let K : ℕ := if z then 55 else 33
  let P := if z then !C else false
  let E := (Profile.single q).event K
  let Y : Draw J A := mutualHit (D:=D) M N d
  let U := D.mark q.k + D.value N true
  let X : Draw J A := fun x _ => ind (x U = 0 ∧ x (D.mark N) = 0)
  have hlo : D.Below (D.ht q.i) (D.mark q.k) := fun l hl => top.1 _ (lt.trans_le hl)
  have hr : D.Below (D.ht q.i) U :=
    D.below_add hlo (fun l hl => (D.top N true).1 _ (lt.trans_le hl))
  have hu : D.Below (D.ht q.i) (D.mark N) := fun l hl => D.mark_lower N _ (lt.le.trans hl)
  have mass : 1/128 ≤ D.stageMean j b C P (fun x s => E x s * X x s) :=
    donor_pair_mass reg hh q hpc hlo hr hu b C z
  have ry : D.Readable (D.ht q.i) (fun x s => miss (D.mark q.i) x * Y x s) :=
    ((readable_markZero (D:=D) (i:=q.i) le_rfl).comp ind).comp₂
      (mutual_at (low.trans lt) lt.le d) (· * ·)
  have cost : 1/256 ≤ D.stageMean j b C P (fun x s => E x s * Y x s) := by
    rw [stage_below reg hh q hpc hlo Y ry b C z]
    linarith only [mutual_mass reg hh q e top low]
  suffices point : ∀ x s, E x s * X x s + E x s * Y x s ≤
      panelExcess (Profile.single q) K (w.src j q.k q.c) (w.src j q.i q.b) x s by
    have pay := D.stage_mono j b C P point
    rw [D.stage_add] at pay
    exact le_trans (show 3/256 ≤ _ by linarith only [mass,cost]) pay
  intro x s
  by_cases he : ((Profile.single q).item x s).key = K
  swap
  · simp [E,panelExcess,Profile.event,ind,he]
  obtain ⟨ak,nk,ai,ni⟩ := active_two q (by unfold K;cases z <;> decide) he
  have ev : E x s = 1 := ind_oneP he
  rw [ev,one_mul,one_mul,panelExcess,show (Profile.single q).event K x s = 1 from ev,one_mul,clipSum]
  by_cases hf : x U = 0 ∧ x (D.mark N) = 0
  · rw [show X x s = 1 from ind_oneP hf,show Y x s = 0 by simp [Y,mutualHit,hf.2,ind],add_zero]
    apply le_min le_rfl
    rcases one with hk0|hi0
    · exact (src_upper_one reg hh Z w hw hfr q true top hk0 ak nk hf.1 hf.2).trans
        (le_add_of_nonneg_right (w.src_range _ _ _ _ _).1)
    have mark : x (D.mark q.i + D.value N true) = 0 := by
      rw [map_add,ai,zero_add]
      have h := hf.1
      rwa [show U = D.mark q.k + D.value N true from rfl,map_add,ak,zero_add] at h
    exact (src_lower_one reg hh Z w hw hfr q true ti hi0 ai ni mark hf.2).trans
      (le_add_of_nonneg_left (w.src_range _ _ _ _ _).1)
  rw [show X x s = 0 from ind_zeroP hf,zero_add]
  by_cases hit : x (D.mark M) = 0 ∧ x (D.mark N) ≠ 0 ∧ s M = d
  · have em : D.mark q.k = D.mark q.i + D.value M d :=
      (cancel_right e.symm).symm.trans (add_comm _ _)
    have pair : D.PairEventAt x s q.k q.i M d :=
      ⟨ak,ai,em,hit.1,by rw [← e,map_add,ak,ai,zero_add],hit.2.2⟩
    rw [show Y x s = 1 from ind_oneP hit]
    exact le_min le_rfl (tied_payment reg hh hw ex pairs q ni nk top ti hit.2.1 pair)
  rw [show Y x s = 0 from ind_zeroP hit]
  exact le_min zero_le_one (add_nonneg (w.src_range _ _ _ _ _).1 (w.src_range _ _ _ _ _).1)
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.mixed_panel
