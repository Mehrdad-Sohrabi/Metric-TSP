import Reservations.ActualShift

/-!
# Individual feasibility after the preliminary changes
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed.Table
open scoped Classical
set_option maxHeartbeats 1000000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  [Fintype J] {j : J} {p : D.Profile j}

def within (v : ℝ) := -1/6 ≤ v ∧ v ≤ 3/2

theorem SingleSources.bounded (a : SingleSources p) (reg : D.Regular) (hh : D.Distinct)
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

theorem ChildSources.bounded (a : ChildSources p)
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

end Reservations.Selection.System
#print axioms Reservations.Selection.System.SingleSources.bounded
#print axioms Reservations.Selection.System.ChildSources.bounded
