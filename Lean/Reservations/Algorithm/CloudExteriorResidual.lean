import CloudExteriorPanels
import CloudExteriorDecode
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Remaining ancestor trials after a partial sequence of substitutions.
The risk of a single trial is still computed in the full hierarchy.
Only the products and sums of independent trial probabilities use
the shorter list. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Paper.Flex Paper.SmallCut RecursiveTSP.Pricing
open MetricTSP (edgeVec)
open scoped Classical
set_option maxHeartbeats 1350000
set_option maxRecDepth 8000

def laterHit (n : ℕ) (xs : List ℚ) (lam : ℚ) (D : Cells) (P U : Cell) (R : Cells) :=
  (R.map fun Q => risk n xs lam D P U Q * noHit n xs lam D P U (without (n+1) R Q)).sum

theorem laterHit_eq (n : ℕ) (xs : List ℚ) (lam : ℚ) (D : Cells) (P U : Cell) (R : Cells)
    (nd : (R.map (members (n+1))).Nodup) :
    (laterHit n xs lam D P U R:ℝ) = Trial.once (zones (n+1) R)
      (intensity (edgeVec (n+1) xs) lam (mergeLabels (zones (n+1) D))
        (members (n+1) P) (members (n+1) U)) := by
  rw [laterHit,Trial.once,zones,List.sum_toFinset _ nd,Rat.cast_list_sum,List.map_map,List.map_map]
  congr 1
  refine List.map_congr_left fun B _ => ?_
  have hh : ((without (n+1) R B).map (members (n+1))).Nodup := by
    rw [without_eq]
    exact nd.filter _
  have eq : zones (n+1) (without (n+1) R B) =
      (zones (n+1) R).erase (members (n+1) B) := by
    rw [zones,without_eq]
    ext V
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem_erase,zones,and_comm]
  simp only [Function.comp_apply,Rat.cast_mul,risk_eq,noHit_eq _ _ _ _ _ _ hh,eq]
  <;> rfl

def adjusted {α : Type} [Zero α] (k : ℕ) (high : Bool) (a b : α) : α :=
  if k = 0 then (if high then a else b)
  else if k = 1 then (if high then 0 else a) else 0

section Grid
variable {m : ℕ} {X : Type} [DecidableEq X]
noncomputable def residue (v : Potential m) (P : Shore m) (precise : PotentialExact v P)
    (R : Finset (Shore m)) (F : Edges m) (name : X → Shore m) (active : X → Prop) : Layers.Grid X :=
  { layerGrid v P precise R name active with
    rate := fun u b => adjusted (Exchange.count F (outer P (name u))) b
      (Trial.none R (v.rate P (name u))) (Trial.once R (v.rate P (name u))) }

variable {P : Shore m} {v : Potential m} {precise : PotentialExact v P}
    {R : Finset (Shore m)} {F : Edges m} {name : X → Shore m} {active : X → Prop} {K : List X}

theorem residue_factor (u : X) (t : ℝ) :
    (residue v P precise R F name active).factor u t =
      if active u then v.factor R F P (name u) t else 1 := by
  by_cases hu : active u
  ·
    have same (k : ℕ) :
        (1:ℝ) - ((if t ≤ v.A P (name u) then adjusted k true
          (Trial.none R (v.rate P (name u))) (Trial.once R (v.rate P (name u))) else 0) +
          (if t ≤ min (v.A P (name u)) (v.B P (name u)) then adjusted k false
            (Trial.none R (v.rate P (name u))) (Trial.once R (v.rate P (name u))) else 0)) =
        Trial.tail R (v.rate P (name u)) (v.threshold P (name u) t - k) := by
      rcases k with _|(_|k)
      all_goals by_cases ha : t ≤ v.A P (name u) <;> by_cases hb : t ≤ v.B P (name u) <;>
        simp [adjusted,Potential.threshold,Trial.tail,ha,hb,le_min_iff] <;> ring
    simp only [Layers.Grid.factor,residue,layerGrid,hu,ite_true,Fintype.sum_bool,Potential.factor]
    exact same _
  simp [Layers.Grid.factor,residue,layerGrid,hu]

theorem residue_eq (nd : K.Nodup) (inj : Set.InjOn name (K.toFinset : Set X))
    {C : Shore m → Finset (Shore m)}
    (members : C P = (K.toFinset.filter active).image name) :
    (residue v P precise R F name active).integral K none = v.regional C R F P := by
  unfold Layers.Grid.integral Potential.regional Potential.layer
  refine sum_congr rfl fun t _ => ?_
  rw [ite_eq_left (by simp [Layers.admits]),members,prod_image (inj.mono (filter_subset _ _))]
  rw [Layers.Grid.product,←List.prod_toFinset _ nd,prod_filter]
  simp only [residue_factor]
  rfl
end Grid

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.residue_eq
#print axioms Reservations.Exterior.Code.laterHit_eq
