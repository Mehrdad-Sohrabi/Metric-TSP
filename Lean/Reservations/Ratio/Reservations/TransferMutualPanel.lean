import Reservations.TransferMutualMass
import Reservations.TransferTicketPanel

/-!
# Joint payments by two type-zero donors at the same marked top

The mutualHit singleton pays a full unit in total on a positive test.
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

def ZeroPairs (w : OwnerPlan Z) : Prop :=
  ∀ i k m d x s, number (Z i).code = 0 → number (Z k).code = 0 →
    D.PairEventAt x s i k m d → 1 ≤ w.zeroNeed i x s + w.zeroNeed k x s

theorem Allocation.zero_pairs {u : Allocation Z} {P : J → Totals}
    (reg : D.Regular) (hh : D.Distinct) (pay : u.Budget a P) :
    ZeroPairs (u.plan a reg hh pay) := by
  intro i k m d x s hi hk ev
  exact u.pair_cost a reg hh ev (zero_not_protected hi) (zero_not_protected hk)

theorem zero_le_src (reg : D.Regular) (hh : D.Distinct) (hw : NeedsReadable w)
    {k : J} (b : Bool) (lt : D.ht k < D.ht j) (h0 : number (Z k).code = 0)
    {x : Mask A} {s : J → Bool} (act : x (D.mark k) = 0) (neg : s k ≠ b) :
    w.zeroNeed k x s ≤ w.src j k b x s := by
  let c := decide (x (D.value k b) = 0)
  have fe := src_ge_fee_zero reg hh Z w hw b c lt h0 act rfl neg
  obtain ⟨no,hp⟩ := code_zero_empty h0
  have hi : (1/2 : ℝ) ≤ D.stageMean k b c false (fun _ _ => 1) := by
    rw [stage_one reg hh (Z k) b c]
    norm_num
  exact (D.extend_bounds (fun x s => (w.zeroRange k x s).2)
    (w.zeroBudget k no hp b c) hi x s).1.trans fe

theorem mutual_panel (reg : D.Regular) (hh : D.Distinct) (hw : NeedsReadable w)
    (hfr : FullRegimeNeed w) (pairs : ZeroPairs w)
    (q : D.SinglePair j) (hpc : ¬D.pairedChild j)
    (e : D.mark q.k + D.mark q.i = D.value M d)
    (top : D.Top (D.ht N) (D.mark q.k)) (lt : D.ht N < D.ht q.i)
    (low : D.ht M < D.ht N)
    (hk0 : number (Z q.k).code = 0) (hi0 : number (Z q.i).code = 0)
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
  have u := zero_le_src reg hh hw q.c q.below hk0 ak nk
  have l := zero_le_src reg hh hw q.b (q.earlier.trans q.below) hi0 ai ni
  have ev : E x s = 1 := ind_oneP he
  rw [ev,one_mul,one_mul,panelExcess,show (Profile.single q).event K x s = 1 from ev,one_mul,clipSum]
  by_cases hf : x U = 0 ∧ x (D.mark N) = 0
  · have h := hfr q.k N true x s hk0 top ak hf.1 hf.2
    rw [show X x s = 1 from ind_oneP hf,show Y x s = 0 by simp [Y,mutualHit,hf.2,ind],add_zero]
    exact le_min le_rfl ((h.ge.trans u).trans (le_add_of_nonneg_right (w.src_range _ _ _ _ _).1))
  rw [show X x s = 0 from ind_zeroP hf,zero_add]
  by_cases hit : x (D.mark M) = 0 ∧ x (D.mark N) ≠ 0 ∧ s M = d
  · have em : D.mark q.k = D.mark q.i + D.value M d :=
      (cancel_right e.symm).symm.trans (add_comm _ _)
    have pair : D.PairEventAt x s q.k q.i M d :=
      ⟨ak,ai,em,hit.1,by rw [← e,map_add,ak,ai,zero_add],hit.2.2⟩
    rw [show Y x s = 1 from ind_oneP hit]
    exact le_min le_rfl ((pairs _ _ _ _ _ _ hk0 hi0 pair).trans (add_le_add u l))
  rw [show Y x s = 0 from ind_zeroP hit]
  exact le_min zero_le_one (add_nonneg (w.src_range _ _ _ _ _).1 (w.src_range _ _ _ _ _).1)
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.mutual_panel
