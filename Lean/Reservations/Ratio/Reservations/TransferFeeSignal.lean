import Reservations.TransferLower
import Reservations.AssignedSingletons
import Reservations.MeanMid

/-!
# Source estimates for the manuscript's detached transfer plan

The proofs below specialize the panel calculations to the new plan.
In particular there is no assumption about the previous selection rule.
The original module at the start of each section identifies the panel
calculation being specialized.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]
variable {Z : D.Family}

/-! ## MeanLowerZero -/

theorem src_ge_fee_zero (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (hw : NeedsReadable w) {l i : J} (b C : Bool) (hl : D.ht i < D.ht l)
    (h0 : number (Z i).code = 0) {x : Mask A} {s : J → Bool}
    (act : x (D.mark i) = 0) (hC : decide (x (D.value i b) = 0) = C) (hn : s i ≠ b) :
    D.extendFee i b C (w.zeroNeed i) (fun _ _ => 1) (1/2) x s ≤ w.src l i b x s := by
  obtain ⟨no, hp⟩ := code_zero_empty h0
  have lo := w.zeroBudget i no hp b C
  have hi : (1/2 : ℝ) ≤ D.stageMean i b C false (fun _ _ => 1) := by
    have h8 := (Z i).mean_addr reg hh ((if C then (0:F) else 1), (0:F), (Z i).zero != b)
    unfold stageMean
    simp only [mul_one]
    rw [show (fun x s => D.stage i b C false x s) = (fun x s => if (Z i).addr x s =
        ((if C then (0:F) else 1), (0:F), (Z i).zero != b) then (1:ℝ) else 0) from
      funext fun x => funext fun s => stage_addr (Z i) b C x s, h8]
    norm_num
  have hb := D.extend_bounds (fun x s => (w.zeroRange i x s).2) lo hi
  have fee (x' : Mask A) (s' : J → Bool) (act' : x' (D.mark i) = 0)
      (hC' : decide (x' (D.value i b) = 0) = C) (hn' : s' i ≠ b) :
      D.extendFee i b C (w.zeroNeed i) (fun _ _ => 1) (1/2) x' s' ≤ slotSourceF Z w.floor i b x' s' := by
    have e1 := (hb x' s').2
    have e0 := (w.zeroRange i x' s').1.trans (hb x' s').1
    unfold slotSourceF
    rw [ite_eq_right hn']
    have n33 : ¬ (x' (D.mark i) = 0 ∧ number (Z i).code = 100 ∧ ((Z i).item x' s').key = 33) := by
      rintro ⟨_, h1, _⟩
      omega
    rw [ite_eq_right n33]
    have hfl : w.floor i b x' s' = 5/6 * D.extendFee i b C (w.zeroNeed i) (fun _ _ => 1) (1/2) x' s' := by
      unfold OwnerPlan.floor
      rw [ite_eq_left h0, hC']
    have hsf : w.floor i b x' s' ≤ slotFloorF Z w.floor i b x' s' := by
      unfold slotFloorF
      rw [ite_eq_left act']
      linarith [base_le Z i b x' s']
    rw [hfl] at hsf
    apply le_min e1
    rw [le_div_iff₀ (by norm_num)]
    calc D.extendFee i b C (w.zeroNeed i) (fun _ _ => 1) (1/2) x' s' * (5/6)
        = 5/6 * D.extendFee i b C (w.zeroNeed i) (fun _ _ => 1) (1/2) x' s' := by ring
      _ ≤ slotFloorF Z w.floor i b x' s' := hsf
      _ ≤ max 0 (slotFloorF Z w.floor i b x' s') := le_max_right _ _
  have hfl' : (flip l s) i = s i := by
    simp only [flip]
    rw [ite_eq_right (fun e => by rw [e] at hl; exact lt_irrefl _ hl)]
  have feq : D.extendFee i b C (w.zeroNeed i) (fun _ _ => 1) (1/2) x (flip l s) =
      D.extendFee i b C (w.zeroNeed i) (fun _ _ => 1) (1/2) x s := by
    unfold extendFee
    have hz := hw.zero i (History.coin hl x s)
    rw [hz]
  unfold OwnerPlan.src freeMin
  apply le_min (fee x s act hC hn)
  rw [← feq]
  exact fee x (flip l s) act hC (by rw [hfl']; exact hn)

def signal (w : OwnerPlan Z) (i : J) (b C : Bool) : Draw J A := fun x s =>
  D.stage i b C false x s * D.extendFee i b C (w.zeroNeed i) (fun _ _ => 1) (1/2) x s

theorem signal_le (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (hw : NeedsReadable w) {l i : J} (b C : Bool) (hl : D.ht i < D.ht l)
    (h0 : number (Z i).code = 0) :
    ∀ x s, signal w i b C x s ≤ if (Z i).addr x s = ((if C then (0:F) else 1), (0:F), (Z i).zero != b)
      then w.src l i b x s else 0 := by
  obtain ⟨no, hp⟩ := code_zero_empty h0
  set e := D.extendFee i b C (w.zeroNeed i) (fun _ _ => 1) (1/2)
  have pt : ∀ x s, D.stage i b C false x s * e x s ≤
      (if (Z i).addr x s = ((if C then (0:F) else 1), (0:F), (Z i).zero != b)
        then w.src l i b x s else 0) := by
    intro x s
    have hsa := stage_addr (Z i) b C x s
    by_cases ha : (Z i).addr x s = ((if C then (0:F) else 1), (0:F), (Z i).zero != b)
    · rw [ite_eq_left ha] at hsa ⊢
      rw [hsa, one_mul]
      have hst : D.stage i b C false x s = 1 := hsa
      unfold stage ind at hst
      have hc : x (D.mark i) = 0 ∧ decide (x (D.value i b) = 0) = C ∧ decide (s i = b) = false := by
        by_contra hc
        rw [ite_eq_right hc] at hst
        norm_num at hst
      exact src_ge_fee_zero reg hh Z w hw b C hl h0 hc.1 hc.2.1 (by simpa using hc.2.2)
    · rw [ite_eq_right ha] at hsa ⊢
      rw [hsa, zero_mul]
  exact pt
variable (reg : D.Regular) (hh : D.Distinct) {w : OwnerPlan Z}
    (hw : NeedsReadable w) {i : J} (h0 : number (Z i).code = 0) (b C : Bool)

include hw in
theorem stable_signal : Stable D i (signal w i b C) := by
  intro x y s t r
  have eq : D.stage i b C false x s = D.stage i b C false y t := by
    rw [stage_addr (Z i),stage_addr (Z i),r.prior (readable_addr (Z i))]
  simp only [signal,eq,extendFee,hw.zero i r]

include reg hh h0 in
theorem signal_mean : D.mean (signal w i b C) = 1/16 := by
  obtain ⟨no,hp⟩ := code_zero_empty h0
  have em : D.stageMean i b C false
      (D.extendFee i b C (w.zeroNeed i) (fun _ _ => 1) (1/2)) = 1/2 :=
    D.extend_mean (w.zeroBudget i no hp b C) (by rw [stage_one reg hh (Z i) b C]; norm_num)
  change 8 * D.mean (signal w i b C) = 1/2 at em
  linarith only [em]

include reg hh hw h0 in
theorem signal_loss {l : ℕ} {δ : Mask A} (lt : D.ht i < l) (z : Shift D l δ) :
    D.mean (fun x s => |signal w i b C (x+δ) s - signal w i b C x s|) ≤ 1/128 := by
  obtain ⟨no,hp⟩ := code_zero_empty h0
  let μ := D.stageMean i b C false (w.zeroNeed i)
  have lo : 0 ≤ μ := D.stageMean_nonneg i b C false (fun x s => (w.zeroRange i x s).1)
  have hi : μ ≤ 1/2 := w.zeroBudget i no hp b C
  have rate : |1 - (1/2 - μ)/(1 - μ)| ≤ 1 := by
    have a : 0 ≤ (1/2 - μ)/(1 - μ) := div_nonneg (by linarith) (by linarith)
    have d : (1/2 - μ)/(1 - μ) ≤ 1 := by rw [div_le_iff₀ (by linarith)];linarith
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have bound (x : Mask A) (s : J → Bool) :
      |signal w i b C (x+δ) s - signal w i b C x s| ≤
      D.stage i b C false x s * |w.zeroNeed i (x+δ) s - w.zeroNeed i x s| := by
    have eq : D.stage i b C false (x+δ) s = D.stage i b C false x s := by
      rw [stage_addr (Z i),stage_addr (Z i),z.same ((readable_addr (Z i)).mono lt)]
    have nn : 0 ≤ D.stage i b C false x s := ind_nonneg _
    have val : signal w i b C (x+δ) s - signal w i b C x s =
        D.stage i b C false x s * ((1 - (1/2 - μ)/(1 - μ)) *
          (w.zeroNeed i (x+δ) s - w.zeroNeed i x s)) := by
      simp only [signal,eq,extendFee,stage_one reg hh (Z i),μ]
      ring
    rw [val,abs_mul,abs_of_nonneg nn,abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (abs_nonneg _) rate) nn
  have loss := hw.loss i h0 lt z b C
  unfold stageMean at loss
  linarith only [D.mean_mono bound,loss]

end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.signal_loss
