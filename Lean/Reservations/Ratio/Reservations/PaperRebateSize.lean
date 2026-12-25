import Reservations.PaperCutPanels
import Reservations.ManuscriptReimbursement

/-!
# Individual bounds for the reimbursements of §13

The gain and collapse estimates of the selection pass are not needed
here. The one-eighth correction cancels before the pointwise check.
The key 55 and 33 cases use the same ledger exceptions as the bounds
for the original owner statements.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed.Table
open scoped Classical
set_option maxHeartbeats 1350000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {p : D.Profile j} {n : Totals}
    {x : Mask A} {s : J → Bool}
def SingleRebate.inc (a : SingleRebate p) (b C pos : Bool) (x : Mask A) (s : J → Bool) :=
  if pos then if C then -(5/6)*p.event 55 x s else -(5/6)*a.rebateC b false x s
  else 5/6*(a.raise b C x s - a.rebateB b C x s +
    (if C then p.event 55 x s - a.rebateC b true x s else 0))

def Reimbursement.inc : Reimbursement p n → Shift J A
  | .zero a => a.shift
  | .single a _ => a.inc
  | .child a => a.shift
  | .plain _ => fun _ _ _ _ _ => 0

def Reimbursement.cost (v : Reimbursement p n) (b : Bool) (x : Mask A) (s : J → Bool) :=
  v.inc b (decide (x (D.value j b) = 0)) (decide (s j = b)) x s

theorem Reimbursement.reference_change (v : Reimbursement p n) (b C pos : Bool)
    (x : Mask A) (s : J → Bool) :
    v.shift b C pos x s = v.inc b C pos x s +
      (if number p.code = 100 ∧ (p.item x s).key = 55 ∧ pos then (5/6)/8 else 0) := by
  cases v with
  | zero a => simp [shift,inc,a.layout]
  | single a _ =>
    cases C <;> cases pos <;> by_cases he : (p.item x s).key = 55 <;>
      simp [shift,inc,SingleRebate.shift,SingleRebate.inc,Profile.event,ind,a.layout,he] <;> ring
  | child a =>
    have hn : number p.code ≠ 100 := by have h := a.layout; omega
    simp [shift,inc,hn]
  | plain hi => simp [shift,inc,show number p.code ≠ 100 by omega]


theorem active_reimbursed {Z : D.Family} {N : J → Totals}
    (v : ∀ j, Reimbursement (Z j) (N j)) (w : J → Bool → ℝ)
    (j : J) (b : Bool) (s : J → Bool) (act : x (D.mark j) = 0) :
    revise Z w (fun i => (v i).shift) j b x s = rawPayment Z w j b x s + (v j).cost b x s := by
  rw [physical_fee]
  simp only [revise,act,ite_true,Reimbursement.reference_change,discount,Reimbursement.cost,
    true_and,decide_eq_true_eq]
  ring

theorem SingleRebate.bounded (a : SingleRebate p) (reg : D.Regular) (hh : D.Distinct)
    (b C pos : Bool) (x : Mask A) (s : J → Bool)
    {m y : ℝ} (test : Exceptions (number p.code) C (p.item x s).key m y)
    (hm : within m) (hy : within y) :
    within ((if pos then y else m) + a.inc b C pos x s) := by
  have hb (C : Bool) : 0 ≤ a.rebateB b C x s ∧ a.rebateB b C x s ≤ p.event 33 x s :=
    ⟨(a.rebateB_limits b C x s).1,(a.rebateB_limits b C x s).2.trans (a.rangeB x s).2⟩
  have hc (C : Bool) : 0 ≤ a.rebateC b C x s ∧ a.rebateC b C x s ≤ p.event 55 x s :=
    ⟨(a.rebateC_limits b C x s).1,(a.rebateC_limits b C x s).2.trans (a.rangeC x s).2⟩
  have hr (C : Bool) : 0 ≤ a.raise b C x s ∧ a.raise b C x s ≤ p.eligible x s :=
    ⟨(a.need_range C x s).1.trans (a.raise_limits reg hh b C x s).1,
      (a.raise_limits reg hh b C x s).2⟩
  unfold within at *
  by_cases ec : (p.item x s).key = 55
  · have h₁ := test.Cpositive a.layout ec
    have h₂ := test.Cboth a.layout ec
    have hb₁ := hb C
    have hc₁ := hc C
    have hr₁ := hr C
    cases C <;> cases pos <;>
      norm_num [inc,ec,Profile.event,Profile.eligible,ind,identical] at hb₁ hc₁ hr₁ h₂ ⊢ <;>
      constructor <;> linarith
  have ec₀ (v) : a.rebateC b v x s = 0 := by
    have h := hc v
    simp [Profile.event,ec,ind] at h
    linarith
  cases pos
  swap
  · simpa [inc,ec₀,Profile.event,ec,ind] using hy
  simp [inc,ec₀,Profile.event,ec,ind]
  have hr' := hr C
  have hb' := hb C
  by_cases eb : (p.item x s).key = 33
  · have h := test.B a.layout eb
    norm_num [Profile.event,eb,ind,Profile.eligible,identical] at hr' hb'
    constructor <;> linarith
  norm_num [Profile.event,eb,ind] at hb'
  by_cases hi : identical (p.item x s).key = true
  · simp [Profile.eligible,ind,hi] at hr'
    constructor <;> linarith
  · have h := test.small (.inr ⟨a.layout,hi⟩)
    simp [Profile.eligible,ind,hi] at hr'
    constructor <;> linarith

theorem ChildRebate.bounded (a : ChildRebate p)
    (b C pos : Bool) (x : Mask A) (s : J → Bool)
    {m y : ℝ} (test : Exceptions (number p.code) C (p.item x s).key m y)
    (hm : within m) (hy : within y) :
    within ((if pos then y else m) + a.shift b C pos x s) := by
  unfold within at *
  cases pos
  · have h := a.costRange x s
    simp [shift]
    by_cases he : (p.item x s).key = 3343 ∨ (p.item x s).key = 4333
    · have h' := test.childB a.layout he
      rcases he with e|e <;> norm_num [Profile.jointB,Profile.event,e,ind] at h <;>
        constructor <;> linarith
    push Not at he
    simp [Profile.jointB,Profile.event,he.1,he.2,ind] at h
    constructor <;> linarith
  cases C
  swap
  · simpa [shift] using hy
  have h := a.savingRange x s
  simp [shift]
  by_cases he : (p.item x s).key = 5565 ∨ (p.item x s).key = 6555
  · have h' := test.childC a.layout he rfl
    rcases he with e|e <;> norm_num [Profile.jointC,Profile.event,e,ind] at h <;>
      constructor <;> linarith
  push Not at he
  simp [Profile.jointC,Profile.event,he.1,he.2,ind] at h
  constructor <;> linarith

theorem Reimbursement.bounded (a : Reimbursement p n) (reg : D.Regular) (hh : D.Distinct)
    (b C pos : Bool) (x : Mask A) (s : J → Bool)
    {m y : ℝ} (test : number p.code < 330 → Exceptions (number p.code) C (p.item x s).key m y)
    (hm : within m) (hy : within y) :
    within ((if pos then y else m) + a.inc b C pos x s) := by
  cases a with
  | zero t => exact t.bounded reg hh _ _ _ _ _ (test (by rw [t.layout]; decide)) hm hy
  | single t _ => exact t.bounded reg hh _ _ _ _ _ (test (by rw [t.layout]; decide)) hm hy
  | child t =>
    have lo : number p.code < 330 := by have he := t.layout; omega
    exact t.bounded _ _ _ _ _ (test lo) hm hy
  | plain hi => simp only [inc,add_zero]; split <;> assumption


theorem reimbursement_range {Z : D.Family} {N : J → Totals}
    (v : ∀ j, Reimbursement (Z j) (N j)) (reg : D.Regular) (hh : D.Distinct)
    (w : J → Bool → ℝ) (j : J) (b : Bool) (x : Mask A) (s : J → Bool)
    (he : x (D.mark j) = 0) : within (revise Z w (fun i => (v i).shift) j b x s) := by
  have base := size_raw Z w
  rw [active_reimbursed v w j b s he]
  have hb := (v j).bounded reg hh b (decide (x (D.value j b) = 0)) (decide (s j = b)) x s
    (raw_rules Z w j b s he) (base.range j (!s j) x s) (base.range j (s j) x s)
  have eq : (if decide (s j = b) then rawPayment Z w j (s j) x s
       else rawPayment Z w j (!s j) x s) = rawPayment Z w j b x s := by
    cases s j <;> cases b <;> rfl
  rw [eq] at hb
  exact hb

theorem reimbursement_size {Z : D.Family} {N : J → Totals}
    (v : ∀ j, Reimbursement (Z j) (N j)) (reg : D.Regular) (hh : D.Distinct)
    (w : J → Bool → ℝ) : D.Size (revise Z w (fun i => (v i).shift)) := by
  have base := size_raw Z w
  constructor
  · intro j b x s
    by_cases he : x (D.mark j) = 0
    · exact reimbursement_range v reg hh w j b x s he
    rw [inactive_revise _ _ _ he]
    exact base.range _ _ _ _
  · intro j b x s hm
    rw [inactive_revise _ _ _ hm]
    exact base.retained _ _ _ _ hm
  · intro j b x s hm he
    rw [inactive_revise _ _ _ hm]
    exact base.absent _ _ _ _ hm he

end Reservations.Selection.System
#print axioms Reservations.Selection.System.reimbursement_size
