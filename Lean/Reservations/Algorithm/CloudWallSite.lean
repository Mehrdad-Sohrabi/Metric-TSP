import CloudWallAllocated
import CloudWallFocus
import CloudWallCapArithmetic
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # One record for the exact site cap -/
namespace Reservations.Paper.Due
open TSPGap Finset RecursiveTSP RecursiveTSP.Price Paths.Graphic Assembly
open Assembly.Discount.Cutoff Bands Bands.Schedules Early
open Flex Flex.Measure Cable SmallCut MetricTSP
open scoped Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 9800

def primaryExcess (g : Evaluation) := excess g g.2.1.1.1
def secondaryExcess (g : Evaluation) := excess g g.2.1.1.2

def saving (g : Evaluation) :=
  Column.gamma * primaryExcess g / 2 +
    if difference g ≤ trialRate g then Column.gamma * secondaryExcess g / 2 else 0

def trials (g : Evaluation) : Four :=
  (trialRate g,chargeB g,max (primaryExcess g) (secondaryExcess g),pair g.1.1 g.2.1.1)

def incidence (G : List Evaluation) (g : Evaluation) : Four :=
  (shortage g,allocated G g,difference g,top g)

def record (G : List Evaluation) (g : View) (both : Bool) (m : Amount) : Record :=
  (((primary g.1.1 g.1.2.1,deficit g.1.1 g.1.2.2.2,both,separated g),m),
    (trials g.1,incidence G g.1),saving g.1)

noncomputable section
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {i : Fin L.m} {g : Evaluation} {G : List Evaluation}
    {T : Labels (n+1)} {W : Realized L T} {v : View} {both : Bool} {m : Amount}

theorem secondary_stop (L : d.Schedules hx) (i : Fin L.m) :
    geometricStop L (L.V i) ↔ Region.Schedule.mateDifference x (L.step i) ≤ (L.trial i).z := by
  have hv : L.V i ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  constructor
  · rintro ⟨j,hj,ineq⟩
    obtain rfl := L.no_repeat hv hj
    change cutSum x (L.step i).V - pairSum x (L.step i).V ((L.step i).C.biUnion id) ≤ 1 at ineq
    change Region.Schedule.mateDifference x (L.step i) ≤
      1 - pairSum x (L.step i).U (L.step i).V - ((L.step i).trial x).b
    rw [Region.Schedule.mateDifference]
    linarith only [ineq]
  intro ht
  exact both_stop L i ht hv

namespace Valid
variable (h : Snapshot L i g)
include h

theorem exLeft : (primaryExcess g:ℝ) = (L.trial i).left := by
  rw [primaryExcess,h.excess_eq,h.atStep.first]
  rfl

theorem exRight : (secondaryExcess g:ℝ) = (L.trial i).right := by
  rw [secondaryExcess,h.excess_eq,h.atStep.second]
  rfl

theorem exBoth : ((primaryExcess g + secondaryExcess g:ℚ):ℝ) = L.excess i := by
  rw [Rat.cast_add,exLeft h,exRight h,sc_left_right]

theorem saving_eq : (saving g:ℝ) = savingPair L i := by
  have hu : Grid.excess x (L.U i) = (L.trial i).left :=
    endpoint_excess x _ rfl ((high_small_nn L i).trans (min_le_left ..))
  have hv : Grid.excess x (L.V i) = (L.trial i).right :=
    endpoint_excess x _ rfl ((high_small_nn L i).trans (min_le_right ..))
  have stop : geometricStop L (L.U i) := tested_stops L i
  rw [savingPair,← ends_permute L i (stopSaving L),stopSaving,stopSaving,
    ite_eq_left stop,hu,hv,saving]
  have sec : difference g ≤ trialRate g ↔ geometricStop L (L.V i) := by
    rw [← Rat.cast_le (K:=ℝ),h.difference_eq,h.trialRate_eq,secondary_stop]
  simp only [Rat.cast_add,apply_ite ((↑) : ℚ → ℝ),Rat.cast_div,Rat.cast_mul,
    Rat.cast_ofNat,Rat.cast_zero,exLeft h,exRight h,sec]

theorem eligible : deficit g.1 g.2.2.2 = true ↔ 0 < (L.localPlan (L.site i)).D := by
  rw [rate h]
  exact h.ctx.deficit_iff h.final

theorem large : ((max (primaryExcess g) (secondaryExcess g):ℚ):ℝ) = largeEx L i := by
  rw [Rat.cast_max,exLeft h,exRight h]
  rfl
end Valid

theorem record_spec (h : Viewed L i v) (ord : Ordered L G)
    (assign : (L.trial i).z < (Column.k0:ℝ) →
      (both = true ↔ smallAssigned L i = true ∧ largeAssigned L i = true))
    (p : (m.1:ℝ) = L.price i) (a : (m.2.1:ℝ) = W.pairPrice i)
    (b : (m.2.2:ℝ) = W.balance i) : Represents W i (record G v both m) := by
  have s := h.site
  exact ⟨Valid.main_iff s,Valid.eligible s,assign,fun _ => h.separated_iff,
    p,a,b,s.trialRate_eq,s.b_eq,Valid.large s,s.pair_ends,
    Valid.shortage_eq s,fun _ => Valid.allocated_eq s ord,s.difference_eq,Valid.top_eq s,
    Valid.saving_eq s⟩
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.record_spec
