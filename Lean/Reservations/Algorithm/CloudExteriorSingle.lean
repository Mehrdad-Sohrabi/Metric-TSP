import CloudExteriorPanels
import CloudExteriorMeasure
import Reservations.CloudExteriorChoice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Both single-exit potentials are integrated against the same sample
law and the same partial exposure. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Paper.Flex Paper.SmallCut Bands.Schedules
open MetricTSP (edgeVec)
set_option maxHeartbeats 2100000
set_option maxRecDepth 9000

abbrev Line := ℚ × Cell × Cells
abbrev Single := Input × List ℚ × List Line
abbrev Params := Input × List ℚ × Cells × (ℚ × Cell) × Pair × Pair

def intensityQ : ℚ := 1/(2-Column.theta)

theorem intensityQ_eq : (intensityQ:ℝ) = lambdaExt := by
  simp only [intensityQ,lambdaExt,Rat.cast_div,Rat.cast_one,Rat.cast_sub,Rat.cast_ofNat]

theorem intensityQ_nonneg : 0 ≤ (intensityQ:ℝ) := intensityQ_eq.symm ▸ lambdaExt_nonneg

def termsFor (nine : Bool) (p : Params) :=
  panels nine p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1.2 p.2.2.2.1.1 Column.rho intensityQ
    p.2.2.2.2.1 p.2.2.2.2.2

def bothPrices (counter : Counter) (n : ℕ) (xs costs : List ℚ) (D : Cells)
    (l : List Pair) (E : Event) (a b : Pair) (r : Line) :=
  let p : Params := ((n,xs),costs,D,(r.1,r.2.1),a,b)
  let integral := fun nine => (termsFor nine p).run counter n l 21 r.2.2 E (false,0)
  (1-Column.delta) * (integral true / 9) + Column.delta * (integral false / 7)

def names (R : List Line) := R.map fun r => r.2.1

def singleBonus (counter : Counter) (n : ℕ) (xs costs : List ℚ)
    (l : List Pair) (E : Event) (a b : Pair) (R : List Line) :=
  (R.map (bothPrices counter n xs costs (names R) l E a b)).sum

def singleMoment (counter : Counter) (p : (Single × List Pair) × List Bool) :=
  let n := p.1.1.1.1
  let xs := p.1.1.1.2
  let costs := p.1.1.2.1
  let R := p.1.1.2.2
  let l := p.1.2
  let s := p.2
  evaluatePrefix counter n xs costs l s fun a b =>
    singleBonus counter n xs costs l (prefixEvent n a b s) a b R

variable {n : ℕ} {xs costs : List ℚ} {R : List Line}
    {hx : edgeVec (n+1) xs ∈ subtourLP (n+1)}
    {d : Bands (edgeVec (n+1) costs) (edgeVec (n+1) xs)}
    {H : d.Schedules hx} {counter : Counter}

structure Prepared (H : d.Schedules hx) (R : List Line) : Prop where
  complete : zones (n+1) (names R) = d.nodes
  nodup : ((names R).map (members (n+1))).Nodup
  valid : ∀ r ∈ R, RowData H.regionList r.2.1 r.2.2 r.1 Column.rho

variable (spec : Counts counter) (hn : 2 ≤ n) (h : Prepared H R)
    (l : List (Edge n)) (E : Event) (a b : RootLabel n)

theorem bothWeights (u v : Sample n → ℝ) (d : ℝ) :
    (1-d) * (treeMean l E u / 9) + d * (treeMean l E v / 7) =
    treeMean l E (fun T => (1-d) * (u T / 9) + d * (v T / 7)) := by
  simp only [treeMean.div,treeMean.mul,treeMean.add]

include spec hn h in
theorem Prepared.both_eq {r : Line} (hr : r ∈ R) :
    (bothPrices counter n xs costs (names R) (l.map code) E (code a.val) (code b.val) r:ℝ) =
      treeMean l E (fun T => H.regionList.localSaving T a b hx lambdaExt_nonneg Column.delta
        (members (n+1) r.2.1)) := by
  have q := panels_eq hx intensityQ_nonneg a b spec hn (h.valid r hr) h.complete h.nodup
  simp only [bothPrices,termsFor,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,
    Rat.cast_div,Rat.cast_ofNat,q,Bool.false_eq_true,ite_true,ite_false,bothWeights]
  apply treeMean.agree
  intro T _
  rw [RegionList.exact_integral]
  have ht {u v : ℝ} (e : u = v) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      H.regionList.v7 T hx hu = H.regionList.v7 T hx hv := by subst v; rfl
  rw [ht intensityQ_eq intensityQ_nonneg lambdaExt_nonneg]

include spec hn h in
theorem Prepared.single_eq :
    (singleBonus counter n xs costs (l.map code) E (code a.val) (code b.val) R:ℝ) =
      treeMean l E (fun T => ∑ P ∈ d.nodes,
        H.regionList.localSaving T a b hx lambdaExt_nonneg Column.delta P) := by
  rw [singleBonus,treeMean.list l E R _
    (fun T r => H.regionList.localSaving T a b hx lambdaExt_nonneg Column.delta
        (members (n+1) r.2.1)) (fun _ hr => h.both_eq spec hn l E a b hr)]
  apply treeMean.agree
  intro T _
  let f := H.regionList.localSaving T a b hx lambdaExt_nonneg (Column.delta:ℝ)
  have eq := List.sum_toFinset f h.nodup
  change (∑ P ∈ zones (n+1) (names R), f P) = _ at eq
  rw [h.complete,names,List.map_map,List.map_map] at eq
  exact eq.symm

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.Prepared.single_eq
