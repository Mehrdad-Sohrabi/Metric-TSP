import Reservations.SignedSweep
import Reservations.Reduced
import Reservations.PairSteps
import Reservations.RegionalReduction

/-!
# Rounding from the remaining price estimates

The incidence bound is proved on the actual schedule. The projection
uses the first price-vector estimate on a physical cographic system. A cover offer concerns the original
labels and a laminar family of tight tests. Signed estimates on the resulting
systems, the attachment and exposure bounds and the extra pair gains remain
inputs. This file is a conditional reduction.
-/
noncomputable section
namespace Reservations.ProjectionBound
open TSPGap Finset Classical RecursiveTSP Column Bands.Schedules Grid
open MeasureTheory
set_option maxHeartbeats 3200000
section
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
variable {L : D.Schedules hx} {T K₀ : Finset (Label n)}


structure Local (hc : IsMetric c) (K₀ : Finset (Label n)) (W : Realized L T) (H D₀ : ℝ) where
  r : Fin n
  tab : Retention.Table
  a : Items n
  credit : D.Region → Bands.Region.Step n → ℝ
  inc : PairBudget.Gains
  buy : ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
    Purchase.Offer.Diagram.AtFirstPrice c tab z a.common (mergeGap c x K₀ D.u) a.fix
  adv : Advances W H D₀ inc
  cov : Coverage W hc inc a.pairSaving
  ext : a.qExt ≤ 3/2-tourOpt c+precision+(Collection.extMultiplier:ℝ)*missingMass c x D.u
  maj : ∀ U ∈ active hc D.u L.removals, Envelope.Majorized (Grid.excess x U) (adjusted x (a.charges L r credit tab).amount U)
  comp : Reduced hc K₀ W r a credit tab

def band (c x : Vec n) (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)) : Bands c x :=
  ⟨s,by rwa [Bands.factor]⟩

variable (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ))

def Request : Prop :=
  let D := band c x s hs
  let L := make D hx
  let m := metricData hn hc hx unit ht
  (∀ R, (L.localPlan R).Full) →
  ∀ T, Bands.Greedy L.priorityKey T → ∀ W : Realized L T,
    Nonempty (Local hc K₀ W (m.H s) (m.D s))

theorem sweep (req : Request hn hc hx unit ht s hs) :
    ∃ (a : Retention.SignedProjectionSweep c (metricData hn hc hx unit ht).shifts s) (r : Fin n),
      Allocation hc x r s a.weights := by
  let D := band c x s hs
  let L := make D hx
  obtain ⟨full,T,hT,W,hfull,hskip⟩ := both_lists D hn hc hx unit ht
  obtain ⟨localData⟩ := req full T hT W
  let a := localData.a.charges L localData.r localData.credit localData.tab
  let tab := localData.tab
  let gap := mergeGap c x K₀ D.u
  let F := Retention.net a.common gap a.fix tab.value
  obtain ⟨hi,he⟩ := tab.price a.common gap a.fix
  obtain ⟨raw⟩ := Grid.assemble W hn hc unit ht localData.r a localData.inc _ hfull hskip
    localData.adv localData.cov localData.ext localData.maj localData.comp.comparisons
  have bought : ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
      Nonempty (SignedCoverInput c (Retention.term F z)) := by
    intro z hz h
    exact (localData.buy z hz h).buy hc ⟨hz.1.le,hz.2.le⟩
  refine ⟨⟨weights hc hx hs localData.r L.removals,tab.cuts,F,hi,
    fun _ _ h => tab.price_cont a.common gap a.fix h,bought,?_⟩,localData.r,
    allocate hc hx hs localData.r L.removals⟩
  unfold F
  rw [he]
  exact raw

end

/-- Open construction on rational points. It suffices to work with the
specific hard instances and price shifts described in these hypotheses. -/
def Needed : Prop :=
  ∀ {n : ℕ} (large : 9957 ≤ n) (c x : Vec n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n), RationalData c → RationalData x →
    ∀ (unit : lpCost c x = 1) (T : Finset (Label n)) (ht : IsKruskal (-c) T),
    9956 ≤ (T.filter fun e => 0 < c e).card →
    1-(Column.margin:ℝ) < ∑ e ∈ T, c e →
    3/2-tourOpt c < (Column.margin:ℝ) → Regional.NoLargeFamily n c x (3/2-tourOpt c) →
    let g := (metricData (by omega) hc hx unit ht).shifts
    ∀ (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)), (s:ℝ) ∉ g.events →
      gridObjective g.H g.D g.residual s < shiftLimit (1-∑ e ∈ T, c e) →
      Request (by omega) hc hx unit ht s hs

variable {n : ℕ} {c x : Vec n}

theorem normalized (build : Needed) (hn : 3 ≤ n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n) (rc : RationalData c)
    (rx : RationalData x) (h1 : lpCost c x = 1) : TourAt c uniform := by
  have unit : uniform * lpCost c x = uniform := by rw [h1,mul_one]
  by_cases hs : n ≤ 9956
  · exact unit ▸ small_uniform hn hc hx hs
  obtain ⟨T,ht⟩ := exists_isKruskal (by omega : 2 ≤ n) (-c)
  by_cases hT : (T.filter fun e => 0 < c e).card ≤ 9955
  · exact unit ▸ sparse_uniform hn hc hx ht hT
  by_cases hm : (∑ e ∈ T, c e) ≤ 1-(Column.margin:ℝ)
  · exact unit ▸ cheap hn hc hx ht.1 (by rw [h1]; linarith)
  by_cases low : 3/2-tourOpt c < (Column.margin:ℝ)
  swap
  · obtain ⟨v,w,hw,he⟩ := attained hn hc hx
    exact ⟨v,w,hw,by unfold uniform; linarith⟩
  let g := (Grid.metricData hn hc hx h1 ht).shifts
  obtain ⟨s,hi,he,good⟩ := g.choose
  have req := build (by omega) c x hc hx rc rx h1 T ht (by omega)
    (lt_of_not_ge hm) low (Regional.necessary hn hc hx h1) s hi he good
  obtain ⟨a,r,alloc⟩ := sweep hn hc hx h1 ht s hi req
  obtain ⟨b⟩ := a.atShift hn hc hx h1 ht.1 (alloc.budget hn hc hx h1 ht)
  exact b.finish good
/-- Normalize a positive rational instance and undo the scaling on the
actual edge list of the cycle. -/
theorem rational (build : Needed) (hn : 3 ≤ n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n) (rc : RationalData c)
    (rx : RationalData x) : TourAt c (uniform * lpCost c x) := by
  rcases (lp_nn hc hx).eq_or_lt with hz|hp
  · exact zero_cost hn hc hx hz.symm
  let d : Vec n := fun e => c e / lpCost c x
  have hd : IsMetric d := by
    refine ⟨fun e => div_nonneg (hc.nonneg e) hp.le, fun i j k => ?_⟩
    unfold d
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hc.triangle i j k) hp.le
  have one : lpCost d x = 1 := by
    change (∑ e ∈ edgeFinset n, c e / lpCost c x * x e) = 1
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_self hp.ne'
  have rd : RationalData d := by
    choose a ha using rc
    choose b hb using rx
    refine fun e => ⟨a e / ∑ f ∈ edgeFinset n, a f * b f, ?_⟩
    simp only [d, lpCost, ha, hb, Rat.cast_div, Rat.cast_sum, Rat.cast_mul]
  obtain ⟨v,w,hw,ub⟩ := normalized build hn hd hx rd rx one
  have scale : tourCost d w = tourCost c w / lpCost c x := by
    unfold tourCost
    rw [← List.sum_toFinset _ hw.isCycle.isTrail.edges_nodup,
      ← List.sum_toFinset _ hw.isCycle.isTrail.edges_nodup, Finset.sum_div]
  rw [scale] at ub
  exact ⟨v,w,hw,(div_le_iff₀ hp).mp ub⟩

theorem round (build : Needed) (hn : 3 ≤ n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n) : TourAt c (uniform * lpCost c x) :=
  real_of_rational uniform (fun _ _ => rational build hn) hc hx

theorem draft (build : Needed) (hn : 3 ≤ n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n) : DraftTour c x :=
  strict_of_uniform hc hx (round build hn hc hx)

theorem gap (build : Needed) : integralityRatio Set.univ < advertised :=
  lt_of_le_of_lt (ratio_le uniform_pos.le (fun _ _ hn _ hc =>
    RoundsAt.opt (fun _ hx => round build hn hc hx) hn hc uniform_pos)) uniform_lt
end Reservations.ProjectionBound
