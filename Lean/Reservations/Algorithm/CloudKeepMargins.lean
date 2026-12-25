import CloudKeepMeasures
import CloudKeepPolicy
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Recovering the regional deficit and threshold-qualified contacts -/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands
open SmallCut MetricTSP
set_option maxHeartbeats 1700000
set_option maxRecDepth 7200

def up (v : Rate) (K : Cells) (U : Cell) :=
  ((distinctCells v.1.1 K).map fun V => above v (U,V)).sum
def charged (v : Rate) (p : Arc) :=
  if adjacent v p then pair v.1 p else 0
def loss (v : Rate) (F : Cells) (U : Cell) :=
  border v.1 U - ((distinctCells v.1.1 F).map fun V => charged v (U,V)).sum
def deficit (v : Rate) (F : Cells) :=
  decide (2 < ((distinctCells v.1.1 F).map (loss v F)).sum)
def suitable (v : Rate) (w : ℚ) (p : Arc) :=
  adjacent v p && decide (1 - fH - w ≤ link v p)
def offers (v : Rate) (F : Cells) (U : Cell) (w : ℚ) :=
  !((F.filter fun V => suitable v w (U,V)).isEmpty)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {cs xs : List ℚ} {s : ℚ} {K F : Cells} {U : Cell}
    {q : Region.Schedule R R.children}

theorem distinct_sums (K : Cells) {P : Finset (Piece n)}
    (hk : (K.map (members n)).toFinset = P)
    (cost : Cell → ℚ) (f : Piece n → ℝ)
    (eq : ∀ U, members n U ∈ P → (cost U:ℝ) = f (members n U)) :
    (((distinctCells n K).map cost).sum:ℝ) = ∑ U ∈ P, f U := by
  have nd := distinct_spec n K [] (by simp)
  have same : ((distinctCells n K).map (members n)).toFinset = P := by
    ext U
    rw [List.mem_toFinset,← hk,List.mem_toFinset,distinctCells,nd.2]
    simp
  have nd' : ((distinctCells n K).map (members n)).Nodup := nd.1
  rw [rat_sum,← same,List.sum_toFinset _ nd',List.map_map,List.map_map]
  refine congrArg List.sum (List.map_congr_left fun U hu => eq U ?_)
  rw [← same]
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨U,hu,rfl⟩)

local notation "rate" => ((n,cs,xs),s)

theorem Context.up_eq (h : Context R cs xs s)
    (hk : (K.map (members n)).toFinset = R.children) (hu : members n U ∈ R.children) :
    (up rate K U : ℝ) = R.up (members n U) :=
  distinct_sums K hk _ _ fun V hv => h.above_eq (U,V) hu hv

theorem Context.charged_eq (h : Context R cs xs s) (p : Arc)
    (hu : members n p.1 ∈ R.children) (hv : members n p.2 ∈ R.children) :
    (charged rate p:ℝ) =
      if R.graph.Adj (members n p.1) (members n p.2)
      then pairSum x (members n p.1) (members n p.2) else 0 := by
  by_cases on : R.graph.Adj (members n p.1) (members n p.2)
  · rw [charged,ite_eq_left ((h.adjacent_iff _).mpr on),ite_eq_left on]
    exact pair_eq h.solution _ (R.children_disjoint hu hv on.1)
  rw [charged,ite_eq_right (mt (h.adjacent_iff _).mp on),ite_eq_right on,Rat.cast_zero]

theorem Context.loss_eq (h : Context R cs xs s)
    (hf : (F.map (members n)).toFinset = q.final) (hu : members n U ∈ q.final) :
    (loss rate F U : ℝ) = q.loss (members n U) := by
  rw [loss,Rat.cast_sub,border_eq h.solution,Region.Schedule.loss,sum_filter]
  exact congrArg (fun y => cutSum x (members n U) - y)
    (distinct_sums F hf _ _ fun V hv => h.charged_eq (U,V) (q.final_sub hu) (q.final_sub hv))

theorem Context.deficit_iff (h : Context R cs xs s)
    (hf : (F.map (members n)).toFinset = q.final) :
    deficit rate F = true ↔ 0 < q.D := by
  have eq := distinct_sums F hf (loss rate F) q.loss fun _ hu => h.loss_eq hf hu
  rw [deficit,decide_eq_true_eq,← Rat.cast_lt (K:=ℝ),Rat.cast_ofNat,eq,Region.Schedule.D,
    lt_max_iff,lt_self_iff_false,or_false,sub_pos]

theorem Context.offers_iff (h : Context R cs xs s)
    (hf : (F.map (members n)).toFinset = q.final) (U : Cell) (w : ℚ) :
    offers rate F U w = true ↔ ∃ V ∈ q.final, R.graph.Adj (members n U) V ∧
      1 - (fH:ℝ) - (w:ℝ) ≤ R.link (members n U) V := by
  have step (V : Cell) : suitable rate w (U,V) = true ↔
      R.graph.Adj (members n U) (members n V) ∧
      1 - (fH:ℝ) - (w:ℝ) ≤ R.link (members n U) (members n V) := by
    rw [suitable,Bool.and_eq_true,h.adjacent_iff,decide_eq_true_eq,← Rat.cast_le (K:=ℝ),
      Rat.cast_sub,Rat.cast_sub,Rat.cast_one,h.link_eq]
  simp only [offers,Bool.not_eq_true',← Bool.not_eq_true,List.isEmpty_iff,
    List.filter_eq_nil_iff,step,← hf,List.mem_toFinset,List.mem_map]
  simp

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Context.deficit_iff
#print axioms Reservations.Paper.Flex.Measure.Context.offers_iff
