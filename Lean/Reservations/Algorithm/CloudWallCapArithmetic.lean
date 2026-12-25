import CloudWallCap
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Exact rational site prices

Only the signs of membership tests depend on tie breaking. Every
deduction in the cap, including the path and stop savings, is evaluated
on the same scheduled step. -/
namespace Reservations.Paper.Due
open TSPGap RecursiveTSP Assembly Assembly.Discount.Cutoff Grid Bands.Schedules Bands.Region.Schedule
open Manuscript Manuscript.Sparse.Shore
open scoped Classical
set_option maxHeartbeats 700000
set_option maxRecDepth 9400

abbrev Four := ℚ × ℚ × ℚ × ℚ
abbrev Flags := Bool × Bool × Bool × Bool
abbrev Amount := ℚ × ℚ × ℚ
abbrev Record := (Flags × Amount) × (Four × Four) × ℚ

def path (a : Four) :=
  Column.B / Column.v * (min 1 (a.2.2.2 / Column.h) -
    min 1 (max 0 (1 - a.1 - Column.theta) / Column.h))

def fund (b : Four) :=
  Column.d * b.1 - Column.share * b.2.1 - 1.26 * Column.gamma * b.2.2.1

def residual (a b : Four) (s : ℚ) :=
  0.062563 - fund b - 1.21 * a.2.1 - 2.6 * b.2.2.2 -
    35.569 * (a.1 - Column.f) - s - path a

def close (t z : ℚ) :=
  decide (t < 0.063) && (decide (t ≤ 0.05) || decide (z < 0.10))

def possible (m : Flags) (a b : Four) :=
  let o := a.2.1 + b.2.2.1
  decide (a.1 < Column.k0) && m.1 && (m.2.1 && m.2.2.1) &&
    decide (a.1 < Sites.z₁) && decide (a.2.2.1 ≤ Column.y) &&
    decide (b.1 < 0.145) && (decide (b.2.1 ≠ 0) || decide (b.1 < 0.064)) &&
    close o a.2.2.1 && decide (a.2.2.1 < 0.23) && close (o+b.2.2.2) a.2.2.1

def pending (g : Record) :=
  let m := g.1.1
  let u := g.1.2
  possible m g.2.1.1 g.2.1.2 && m.2.2.2 &&
    decide (0.05 ≤ u.2.1) && decide (u.2.2 < u.1 * 0.00319)

def price (g : Record) : ℚ :=
  if pending g then max 0 (g.1.2.1 * residual g.2.1.1 g.2.1.2 g.2.2 - 19.66 * g.1.2.2.2)
  else 0

noncomputable section
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
    {i : Fin L.m} {g : Record}

structure Represents (W : Realized L T) (i : Fin L.m) (g : Record) : Prop where
  principal : g.1.1.1 = true ↔ L.Principal i
  eligible : g.1.1.2.1 = true ↔ 0 < (L.localPlan (L.site i)).D
  assigned : (L.trial i).z < (Column.k0:ℝ) →
    (g.1.1.2.2.1 = true ↔ smallAssigned L i = true ∧ largeAssigned L i = true)
  split : L.Principal i → (g.1.1.2.2.2 = true ↔ Early.Split L i)
  fee : (g.1.2.1:ℝ) = L.price i
  surcharge : (g.1.2.2.1:ℝ) = W.pairPrice i
  balance : (g.1.2.2.2:ℝ) = W.balance i
  z : (g.2.1.1.1:ℝ) = (L.trial i).z
  b : (g.2.1.1.2.1:ℝ) = (L.trial i).b
  large : (g.2.1.1.2.2.1:ℝ) = largeEx L i
  pair : (g.2.1.1.2.2.2:ℝ) = (L.trial i).x
  deficit : L.Principal i → (g.2.1.2.1:ℝ) = (L.localPlan (L.site i)).deficit (L.step i)
  allocated : L.Principal i → (g.2.1.2.2.1:ℝ) = (L.localPlan (L.site i)).allocated (L.step i)
  difference : (g.2.1.2.2.2.1:ℝ) = mateDifference x (L.step i)
  high : (g.2.1.2.2.2.2:ℝ) = Bands.Region.Schedule.high (L.site i) (L.step i)
  saving : (g.2.2:ℝ) = savingPair L i

namespace Represents
variable (r : Represents W i g)
include r

theorem path_eq : (path g.2.1.1:ℝ) = Paths.Global.improvement L i := by
  unfold path Paths.Global.improvement Paths.Global.tracked Paths.Global.floorShare
  push_cast
  rw [r.pair,r.z]

theorem fund_eq (hp : L.Principal i) : (fund g.2.1.2:ℝ) = connectorFund L i := by
  unfold fund connectorFund
  push_cast
  rw [r.deficit hp,r.allocated hp,r.difference]

theorem residual_eq (hp : L.Principal i) :
    (residual g.2.1.1 g.2.1.2 g.2.2:ℝ) = farRemainder L i := by
  unfold residual farRemainder
  push_cast
  rw [r.fund_eq hp,r.b,r.high,r.z,r.saving,r.path_eq]

theorem possible_iff :
    possible g.1.1 g.2.1.1 g.2.1.2 = true ↔
      (L.trial i).z < (Column.k0:ℝ) ∧ L.Principal i ∧ farClass L i := by
  simp only [possible,close,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    r.principal,r.eligible]
  have hz : g.2.1.1.1 < Column.k0 ↔ (L.trial i).z < (Column.k0:ℝ) := by
    rw [← r.z]; norm_cast
  rw [hz]
  by_cases low : (L.trial i).z < (Column.k0:ℝ)
  · by_cases hp : L.Principal i
    · have zero : (L.step i).increase (L.site i) = 0 := hp
      rw [r.assigned low,farClass,connectorClass,lowPairUsed,bothAssigned,lowDirect,
        outsideW_eq,farLoss]
      have hb : ((L.step i).trial x).b = (L.trial i).b := rfl
      rw [hb,← r.z,← r.b,← r.large,← r.difference,← r.high,
        ← r.deficit hp,← r.allocated hp]
      rw [← show ((0.145:ℚ):ℝ) = 0.145 by norm_num,
          ← show ((0.064:ℚ):ℝ) = 0.064 by norm_num,
          ← show ((0.063:ℚ):ℝ) = 0.063 by norm_num,
          ← show ((0.23:ℚ):ℝ) = 0.23 by norm_num,
          ← show ((0.05:ℚ):ℝ) = 0.05 by norm_num,
          ← show ((0.10:ℚ):ℝ) = 0.10 by norm_num]
      simp only [← Rat.cast_add,Rat.cast_lt,Rat.cast_le,Rat.cast_eq_zero]
      simp only [hp,zero,not_or,not_le]
      simp only [and_assoc,or_iff_not_imp_left,not_not,true_and]
      constructor
      · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
        exact ⟨a,a,f,c,d,b,e,g,h,i,k,j,l⟩
      · rintro ⟨a,_,f,c,d,b,e,g,h,i,k,j,l⟩
        exact ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    · simp [hp]
  · simp [low]

theorem pending_iff : pending g = true ↔ pendingSite W i := by
  simp only [pending,Bool.and_eq_true,r.possible_iff,decide_eq_true_eq,pendingSite]
  by_cases hp : L.Principal i
  · rw [r.split hp,← r.fee,← r.surcharge,← r.balance]
    rw [← show ((0.05:ℚ):ℝ) = 0.05 by norm_num,
      ← show ((0.00319:ℚ):ℝ) = 0.00319 by norm_num]
    simp only [← Rat.cast_mul,Rat.cast_lt,Rat.cast_le,and_assoc]
  · simp [hp]

theorem price_eq : (price g:ℝ) = capDue W i := by
  rw [price,capDue]
  by_cases hp : pendingSite W i
  · rw [ite_eq_left (r.pending_iff.mpr hp),ite_eq_left hp]
    push_cast
    rw [r.fee,r.balance,r.residual_eq hp.2.1]
  rw [ite_eq_right (mt r.pending_iff.mp hp),ite_eq_right hp,Rat.cast_zero]
end Represents
end
end Reservations.Paper.Due

#print axioms Reservations.Paper.Due.Represents.price_eq
