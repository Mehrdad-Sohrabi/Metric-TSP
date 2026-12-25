import Reservations.WallOutside
import Reservations.WallRegionalTransit
import Reservations.WallTerminalGain
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
Direct credits of designated regions have disjoint supports.
Integrating only the complement charges the change of ranking
at most once, independently of the number of designated regions.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open Finset TSPGap RecursiveTSP Bands Grid HeadTripod HeadT1 HeadPole
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 9800
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {T K₀ : Finset (Label (n+1))} (hn : 0 < n+1) (C : ChildTrees d)
  (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀)
  (en stop : Piece (n+1) → Prop) (rule : RetRule (n+1)) (z : ℝ)
local notation "root" => Fin.last n
local notation "sched" => everyEdge d hx
local notation "K" => procKeep x (root) rule z
local notation "M" => shares C (sched) hc ht (T:=T) (root)
local notation "W" => siteWeights C L hc ht (T:=T) (root)
local notation "takeAt" => terminalShare hn C (hx:=hx) hc ht (T:=T) (root) rule z
local notation "gain" => rowGain hn C L hc ht (T:=T) (root) en stop rule z
local notation "usedAt" => spent hn C L hc ht (T:=T) (root)
local notation "castPd" => Fin.castAdd (Finset.card (zeroEdges c T))

local notation "start" => prefixBound hn C (sched) hc ht (T:=T) (W) (root)
local notation "stepValue" => prefixMajorant hn C (sched) hc ht (T:=T) (W) (root)
local notation "changeCost" => ChainWalls.switchTotal hn C L hc ht (T:=T) (root)
local notation "changeMean" => ChainWalls.switchMean hn C L hc ht (T:=T) (root)
local notation "avoid" => ChainWalls.diversion hn C L hc ht (T:=T) (root) rule z

variable (A : Finset d.Region)
  (fee : (Piece (n+1) → Prop) → Finset (Piece (n+1)) → ℝ)
local notation "rowSet" => HeadTripod.Rows C
local notation "credit" => directCredit hn C L hc ht (T:=T) en stop rule z
local notation "globalGain" => terminalGain hn C L hc ht (T:=T) (root) en stop rule fee

def originalRows :=
  (univ : Finset (HeadTripod.Rows C)).filter fun r => destination C r ∈ A.image Region.P

local notation "rest" => univ \ originalRows C A
local notation "reserve" => baseline hn C L hc ht (T:=T) (rest)
local notation "allow" => fun t => uncertain hn C L hc ht (T:=T) t (rest)

theorem direct_disjoint :
    (∑ P ∈ A, credit P) = ∑ r ∈ originalRows C A, gain r := by
  unfold directCredit originalRows
  rw [sum_comm,sum_filter]
  refine sum_congr rfl fun r _ => ?_
  have eq : (∑ U ∈ A.image Region.P, if destination C r = U then gain r else 0) =
      if destination C r ∈ A.image Region.P then gain r else 0 := by rw [sum_ite_eq]
  rw [sum_image Region.P_injective.injOn] at eq
  exact eq

theorem grouped :
    (∑ P ∈ A, credit P) + reserve ≤
      globalGain z + fee (K) (procWalls x (root) rule z) + changeCost z + (allow) z := by
  have old := outside_balance hn C L hc ht (T:=T) en stop rule z (rest)
  have part := sum_sdiff (f:=fun r => gain r) (subset_univ (originalRows C A))
  rw [direct_disjoint]
  unfold terminalGain
  linarith only [old,part]

theorem outside_integral :
    IntervalIntegrable (allow) MeasureTheory.volume 0 1 ∧
      (∫ t in (0:ℝ)..1, (allow) t) ≤ reserve := by
  have hi (r : rowSet) (_ : r ∈ (rest)) :=
    prefixMajorant_integrable hn C (sched) hc ht (T:=T) (W) (root) r.1 r.2
  constructor
  · have he := IntervalIntegrable.sum (rest) hi
    unfold uncertain
    convert he using 1
    funext t
    simp [Finset.sum_apply]
  unfold uncertain baseline
  rw [intervalIntegral.integral_finsetSum hi]
  exact sum_le_sum fun r _ =>
    prefixMajorant_integral_le hn C (sched) hc ht (T:=T) (W) (root) r.1 r.2

theorem grouped_integral (nn : ∀ K' S, 0 ≤ fee K' S)
    {v : ℝ} (claimed : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      v ≤ ∑ P ∈ A, directCredit hn C L hc ht (T:=T) en stop rule t P) :
    v - changeMean -
      (∫ t in (0:ℝ)..1, fee (procKeep x (root) rule t) (procWalls x (root) rule t)) ≤
        (∫ t in (0:ℝ)..1, globalGain t) := by
  let pay := fun t => fee (procKeep x (root) rule t) (procWalls x (root) rule t)
  have flat : Retention.FallsBetween (keepBreaks x (root)) pay := by
    intro t u _ tu _ free
    exact (congrArg₂ fee (procKeep_const x (root) rule tu free)
      (procWalls_const x (root) rule tu free)).symm.le
  have hip := flat.integrable (fun _ _ => nn _ _)
  have hig := terminal_integrable hn C L hc ht (T:=T) (root) en stop rule fee
  have hic := intervalIntegrable_const (a:=(0:ℝ)) (b:=(1:ℝ))
    (μ:=MeasureTheory.volume) (c:=v + reserve)
  obtain ⟨hio,bo⟩ := outside_integral hn C L hc ht (T:=T) A
  obtain ⟨his,bs⟩ := ChainWalls.switch_average hn C L hc ht (T:=T) (root)
  have dom (t : ℝ) (ht' : t ∈ Set.Ioo (0:ℝ) 1) :
      v + reserve ≤ globalGain t + pay t + changeCost t + (allow) t :=
    (add_le_add (claimed t ht') le_rfl).trans
      (grouped hn C L hc ht (T:=T) en stop rule t A fee)
  have i := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hic
    (((hig.add hip).add his).add hio) dom
  rw [intervalIntegral.integral_const,sub_zero,one_smul,
    intervalIntegral.integral_add ((hig.add hip).add his) hio,
    intervalIntegral.integral_add (hig.add hip) his,
    intervalIntegral.integral_add hig hip] at i
  unfold pay at i
  linarith only [i,bo,bs]

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.grouped_integral
