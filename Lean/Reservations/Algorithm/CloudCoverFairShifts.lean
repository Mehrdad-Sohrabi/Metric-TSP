import CloudCoverFairSources
import CloudCoverFairInvoice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Locality through the three actual reimbursement formulas.
The scalar interpolation coefficients do not depend on the draw. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity Selection.System.Transfer
open scoped Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 9500

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j : J} {N : ℕ} {w : Transfer.OwnerPlan Z}

def shiftLimit (N : ℕ) := 5 * sourceLimit N + 100

theorem excess_bound (p : D.Profile j) (a : ℕ) {g f : Draw J A}
    (hg : Depends D N g) (hf : Depends D N f) :
    Depends D (15+(N+N)) (panelExcess p a g f) :=
  (item_bound p).pair (hg.pair hf (fun u v => min 1 (u+v)))
    (fun r z => ind (r.key = a) * z)

theorem single_bound_shift (p : D.Profile j) (d : SingleRebate p)
    (needs : ∀ c, Depends D N (d.need c))
    (gb : Depends D (15+(sourceLimit N+sourceLimit N)) d.excessB)
    (gc : Depends D (15+(sourceLimit N+sourceLimit N)) d.excessC)
    (b C pos : Bool) : Depends D (shiftLimit N) (d.shift b C pos) := by
  have h := ((item_bound p).pair (needs C) Prod.mk).pair (gb.pair gc Prod.mk) Prod.mk
  refine (h.mono (l:=shiftLimit N) (by unfold shiftLimit sourceLimit;omega)).determines ?_
  intro x s y t eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨⟨hm,hn⟩,hb,hc⟩ := eq
  cases C <;> cases pos <;>
    simp only [SingleRebate.shift,SingleRebate.raise,SingleRebate.rebateB,SingleRebate.rebateC,
      extendFee,takeFee,Profile.eligible,Profile.event,hm,hn,hb,hc]
  all_goals congr 12 <;> apply Subsingleton.elim

theorem lower_shift (P : D.Doubled j) (q : D.SinglePair P.i)
    (d : SingleRebate (Profile.single q)) (a : Transfer.LowerSources P q d)
    (gb : Depends D (15+(sourceLimit N+sourceLimit N)) d.excessB)
    (gc : Depends D (15+(sourceLimit N+sourceLimit N)) d.excessC)
    (lo : Depends D (sourceLimit N) a.L₀) (hi : Depends D (sourceLimit N) a.L₁)
    (u : ChildRebate (Profile.double P)) (cost : u.cost = a.cost) (saving : u.saving = a.saving)
    (b C pos : Bool) : Depends D (shiftLimit N) (u.shift b C pos) := by
  have sel : Depends D (1+(sourceLimit N+sourceLimit N)) a.sel :=
    (Depends.coin D P.i).pair (lo.pair hi Prod.mk) (fun r z => if r then z.2 else z.1)
  have elt := (item_bound (Profile.double P)).pair sel Prod.mk
  cases pos
  · refine ((elt.pair gb Prod.mk).mono (l:=shiftLimit N)
      (by unfold shiftLimit sourceLimit;omega)).determines ?_
    intro x s y t eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨⟨hm,hs⟩,hb⟩ := eq
    simp only [ChildRebate.shift,cost,Transfer.LowerSources.cost,Profile.jointB,
      Profile.event,SingleRebate.rebateB,takeFee,hm,hs,hb]
  cases C
  · refine ((elt.pair gc Prod.mk).mono (l:=shiftLimit N)
      (by unfold shiftLimit sourceLimit;omega)).determines ?_
    intro x s y t eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨⟨hm,hs⟩,hc⟩ := eq
    simp only [ChildRebate.shift,saving,Transfer.LowerSources.saving,Profile.jointC,
      Profile.event,SingleRebate.rebateC,takeFee,hm,hs,hc]
  exact (Depends.const D (0:ℝ)).mono (Nat.zero_le _)

variable (h : NeedsBound w N) (m : Transfer.MeanBounds w) (e : Transfer.EarlyBounds w)
    (hh : D.Distinct)
include h

theorem NeedsBound.child (P : D.Doubled j) (q : D.SinglePair P.i)
    (hz : Z j = .double P) (hq : Z P.i = .single q) (hp : ¬ D.pairedChild P.i)
    (b C pos : Bool) :
    Depends D (shiftLimit N) ((Transfer.childData w m e hh P q hz hq hp).shift b C pos) := by
  let d := (Transfer.typeOneData w m P.i q hq hp).toSingle
  let a := Transfer.childLowerP w m hh P q hq hp
  have left := h.source P.i q.k q.c
  have right := h.source P.i q.i q.b
  have low (v : Bool) : Depends D (sourceLimit N) (pairedSrc P (w.src P.i) v) := by
    unfold pairedSrc
    split <;> exact h.source _ _ _
  exact lower_shift P q d a (excess_bound _ 33 left right) (excess_bound _ 55 left right)
    (low true) (low false) _ rfl rfl b C pos

theorem NeedsBound.double (P : D.Doubled j) (hz : Z j = .double P)
    (p : D.Profile P.i) (hp : Z P.i = p) (b C pos : Bool) :
    Depends D (shiftLimit N) ((Transfer.childP w m e hh P hz p hp).shift b C pos) := by
  cases p with
  | empty _ | double _ => exact (Depends.const D (0:ℝ)).mono (Nat.zero_le _)
  | single q =>
    by_cases hd : D.pairedChild P.i
    · simp only [Transfer.childP,dite_eq_left hd]
      exact (Depends.const D (0:ℝ)).mono (Nat.zero_le _)
    simp only [Transfer.childP,dite_eq_right hd]
    exact h.child m e hh P q hz hp hd b C pos

theorem NeedsBound.statement (p : D.Profile j) (hz : Z j = p) (b C pos : Bool) :
    Depends D (shiftLimit N) ((Transfer.stmtP w m e hh j p hz).shift b C pos) := by
  cases p with
  | empty no =>
    cases pos
    · refine ((h.zero j).mono (l:=shiftLimit N) (by unfold shiftLimit sourceLimit;omega)).determines ?_
      intro x s y t eq
      simp only [Transfer.stmtP,Reimbursement.shift,ZeroSources.shift,ZeroSources.raise,extendFee,eq]
    exact (Depends.const D (0:ℝ)).mono (Nat.zero_le _)
  | single q =>
    by_cases hp : D.pairedChild j
    · simp only [Transfer.stmtP,dite_eq_left hp]
      exact (Depends.const D (0:ℝ)).mono (Nat.zero_le _)
    simp only [Transfer.stmtP,dite_eq_right hp]
    have left := h.source j q.k q.c
    have right := h.source j q.i q.b
    exact single_bound_shift (Profile.single q) (Transfer.typeOneData w m j q hz hp).toSingle
      (h.one j) (excess_bound _ 33 left right) (excess_bound _ 55 left right) b C pos
  | double P => exact h.double m e hh P hz _ rfl b C pos

theorem NeedsBound.shifts :
    ShiftBound D (fun j => (Transfer.statements w m e hh j).shift) (shiftLimit N) :=
  fun j b C pos => h.statement m e hh (Z j) rfl b C pos

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.NeedsBound.shifts
