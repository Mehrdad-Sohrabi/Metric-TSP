import CloudExteriorSweep
import CloudExteriorPayment
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Sixteen explicit parity-repair inputs realize the entire
single-exit score of a chosen exposure. -/
noncomputable section
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Bands.Schedules Exchange Paper.Flex Paper.SmallCut RecursiveTSP.Pricing
open MetricTSP (edgeVec)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9350

def invoices (counter : Counter) (nine : Bool) (g : Single) (out : List Bool) : List Demand :=
  let n := g.1.1
  let book := decode n out
  let A := sweep counter nine g out
  (scripts n g.2.1 book A nine).map (charge n book)

def demands (counter : Counter) (g : Single) (out : List Bool) :=
  invoices counter true g out ++ invoices counter false g out

variable {n : ℕ} {d : Reservations.Prices (n+1)} {pay : Demand → List ℕ}
    {xs costs : List ℚ} {D : List Line} {T : Sample n} {i j : RootLabel n}
    {hx : edgeVec (n+1) xs ∈ subtourLP (n+1)}
    {F : Bands (edgeVec (n+1) costs) (edgeVec (n+1) xs)}
    {H : F.Schedules hx} {counter : Counter}
local notation "c" => edgeVec (n+1) costs
local notation "x" => edgeVec (n+1) xs
local notation "outcome" => ((T,i,j) : Outcome n)
local notation "g" => (((n,xs),costs,D) : Single)

attribute [local irreducible] sweep decode scripts charge
theorem invoice_result (spec : Counts counter) (hn : 2 ≤ n)
    (hd : Pays d x pay) (price : c = realCost d)
    (h : Prepared H D) (nine : Bool) :
    ∃ demand ∈ invoices counter nine g (responses outcome),
      ∃ ht : MetricTSP.IsTour (n+1) (pay demand),
      cycleCost d ht ≤ sampleCost c T i j + lpCost c x / 2 -
        objective H.regionList hx T i j nine F.nodes 0 / (if nine then 9 else 7) := by
  obtain ⟨S,sub,u,gain⟩ := completed (hx:=hx) (T:=T) (i:=i) (j:=j) (nine:=nine)
    spec hn h.complete h.nodup h.valid
  obtain ⟨Y,hY,t,le⟩ := u.allBound (decoded outcome) (H.regionList.sites T i j)
    sub hd price (sampled_connected T i j) (sampled_loopless T i j) nine
  rw [sampled_cost] at le
  exact ⟨_,List.mem_map.mpr ⟨Y,hY,rfl⟩,t,
    le.trans (sub_le_sub_left (div_le_div_of_nonneg_right gain (by split <;> norm_num)) _)⟩

attribute [local irreducible] invoices
theorem demands_result (spec : Counts counter) (hn : 2 ≤ n)
    (hd : Pays d x pay) (price : c = realCost d) (h : Prepared H D) :
    ∃ demand ∈ demands counter g (responses outcome),
      ∃ ht : MetricTSP.IsTour (n+1) (pay demand), cycleCost d ht ≤ H.singleExit T i j := by
  obtain ⟨Y,hY,ty,ly⟩ := invoice_result (T:=T) (i:=i) (j:=j) spec hn hd price h true
  obtain ⟨Z,hZ,tz,lz⟩ := invoice_result (T:=T) (i:=i) (j:=j) spec hn hd price h false
  have eq : H.singleExit T i j =
      sampleCost c T i j + lpCost c x / 2 -
      ((1-(Column.delta:ℝ))*(objective H.regionList hx T i j true F.nodes 0 / 9) +
        (Column.delta:ℝ)*(objective H.regionList hx T i j false F.nodes 0 / 7)) := by
    rw [Bands.Schedules.singleExit,RegionList.objective]
    simp_rw [H.regionList.exact_integral T i j hx lambdaExt_nonneg Column.delta]
    rw [sum_add_distrib,←mul_sum,←mul_sum,←sum_div,←sum_div]
    simp only [objective,ite_true,Bool.false_eq_true,ite_false,Potential.total]
    have ht {u v : ℝ} (e : u = v) (hu : 0 ≤ u) (hv : 0 ≤ v) :
        H.regionList.v7 T hx hu = H.regionList.v7 T hx hv := by subst v; rfl
    rw [ht intensityQ_eq intensityQ_nonneg lambdaExt_nonneg]
  have weighted : (1-(Column.delta:ℝ)) * cycleCost d ty + (Column.delta:ℝ) * cycleCost d tz ≤
      H.singleExit T i j := by
    rw [eq]
    simp only [ite_true,Bool.false_eq_true,ite_false] at ly lz
    norm_num [Column.delta]
    linarith only [ly,lz]
  rcases le_total (cycleCost d ty) (cycleCost d tz) with hle|hle
  · refine ⟨Y,List.mem_append.mpr (.inl hY),ty,?_⟩
    norm_num [Column.delta] at weighted
    linarith only [weighted,hle]
  refine ⟨Z,List.mem_append.mpr (.inr hZ),tz,?_⟩
  norm_num [Column.delta] at weighted
  linarith only [weighted,hle]

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.demands_result
