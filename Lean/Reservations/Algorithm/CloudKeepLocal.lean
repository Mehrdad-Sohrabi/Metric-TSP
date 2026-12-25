import CloudKeepMargins
import CloudKeepEvaluation
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Converting a removal record into the exact local sign-test input -/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands
open SmallCut MetricTSP Assembly Bands.Region.Schedule
set_option maxHeartbeats 2200000
set_option maxRecDepth 8200

def member (g : Evaluation) (b : Bool) := if b then g.2.1.1.2 else g.2.1.1.1
def premium (g : Evaluation) :=
  up g.1 g.2.2.1 g.2.1.1.1 + up g.1 g.2.2.1 g.2.1.1.2 - above g.1 g.2.1.1
def missing (g : Evaluation) (b : Bool) :=
  if b then chargeB g + difference g + premium g else chargeB g + premium g
def localEnd (g : Evaluation) (P : Cells) (b assigned : Bool) : Sign.EndData :=
  let U := member g b
  let w := missing g b
  (U,(excess g U,w),assigned,offers g.1 g.2.2.2 U w,listedIn g.1.1.1 P U)
def opened (g : Evaluation) :=
  primary g.1 g.2.1 && deficit g.1 g.2.2.2
def siteData (g : Evaluation) (P : Cells) (bits : (Bool × Bool) × Bool) : Sign.Site :=
  ((localEnd g P false bits.1.1,localEnd g P true bits.1.2),(trialRate g,difference g),opened g,bits.2)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {i : Fin L.m} {g : Evaluation}
    {rx : RationalData x} {Z : SiteRequests L} {P : Cells}

def ListsPool (Z : SiteRequests L) (P : Cells) :=
  ∀ i W, W ∈ (L.step i).ends → ((∃ E ∈ P, members (n+1) E = W) ↔ 0 < Z.pool i W)

namespace Snapshot
variable (h : Snapshot L i g)
include h

theorem member_eq (b : Bool) : members (n+1) (member g b) = Sign.corner L i b := by
  cases b
  · exact h.atStep.first
  exact h.atStep.second

theorem premium_eq : (premium g:ℝ) = Region.Schedule.high (L.site i) (L.step i) := by
  have hu : members (n+1) g.2.1.1.1 ∈ (L.site i).children :=
    h.atStep.first.symm ▸ (L.avail i).sub (L.avail i).left
  have hv : members (n+1) g.2.1.1.2 ∈ (L.site i).children :=
    h.atStep.second.symm ▸ (L.avail i).sub (L.avail i).right
  have v : g.1 = (((n+1),g.1.1.2),g.1.2) := by rw [← h.size]
  rw [premium,Rat.cast_sub,Rat.cast_add,v,h.ctx.up_eq h.children hu,h.ctx.up_eq h.children hv,
    h.ctx.above_eq g.2.1.1 hu hv,h.atStep.first,h.atStep.second]
  rfl

theorem missing_eq (b : Bool) :
    (missing g b:ℝ) = missingAt L i (Sign.corner L i b) := by
  have ne : L.V i ≠ L.U i := (L.avail i).adj.ne.symm
  cases b <;> simp only [missing,Sign.corner,missingAt,Bool.false_eq_true,ite_false,ite_true,
    ne,Rat.cast_add,h.b_eq,h.difference_eq,h.premium_eq,shortLoss,farLoss]
  rfl

theorem opened_iff : opened g = true ↔ openPrimary L i := by
  have v : g.1 = (((n+1),g.1.1.2),g.1.2) := by rw [← h.size]
  rw [opened,Bool.and_eq_true,v,h.ctx.primary_iff (L.avail i) h.atStep,h.ctx.deficit_iff h.final]
  rfl

theorem localEnd_spec (rx : RationalData x) (hp : ListsPool Z P)
    (b a : Bool) (ok : a = (L.localPlan (L.site i)).hasLow (L.step i) (Sign.corner L i b)) :
    Sign.DescribesEnd rx Z i (Sign.corner L i b) (localEnd g P b a) := by
  refine ⟨h.member_eq b,?_,h.missing_eq b,ok,?_,?_⟩
  · apply Rat.cast_injective (α:=ℝ)
    change (excess g (member g b):ℝ) = _
    rw [h.excess_eq,h.member_eq,exactExcess_cast]
  · change offers g.1 g.2.2.2 (member g b) (missing g b) = true ↔ _
    have v : g.1 = (((n+1),g.1.1.2),g.1.2) := by rw [← h.size]
    rw [v,h.ctx.offers_iff h.final,h.missing_eq,h.member_eq]
    rfl
  change listedIn g.1.1.1 P (member g b) = true ↔ _
  rw [h.size,listedIn_iff,h.member_eq]
  exact hp _ _ (Sign.corner_mem L i b)

theorem siteData_spec (rx : RationalData x) (hp : ListsPool Z P)
    {bits : (Bool × Bool) × Bool}
    (hu : bits.1.1 = (L.localPlan (L.site i)).hasLow (L.step i) (L.U i))
    (hv : bits.1.2 = (L.localPlan (L.site i)).hasLow (L.step i) (L.V i))
    (hb : bits.2 = highSecond L i) :
    Sign.Describes rx Z i (siteData g P bits) := by
  refine ⟨h.localEnd_spec rx hp false _ hu,h.localEnd_spec rx hp true _ hv,?_,
    h.difference_eq,h.opened_iff,hb⟩
  apply Rat.cast_injective (α:=ℝ)
  exact h.trialRate_eq.trans (exactRate_cast L rx i).symm

end Snapshot
end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Snapshot.siteData_spec
