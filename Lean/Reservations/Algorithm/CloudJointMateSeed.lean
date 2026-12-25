import CloudJointMatePrices
import CloudJointSheetsTable
import CloudWallPremium
import CloudJointPrune
import CloudExteriorForest
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Rational records for the residual tree

The cost priority uses -1 exactly on the protected part of the
ordinary tree. Costs above the lower endpoint are compared without
rounding. Only the admissibility test needs the common threshold. -/
namespace Reservations.Paper.Cable.Mate
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
set_option maxHeartbeats 1800000
set_option maxRecDepth 10500

open SmallCut (members mem_members)
open Paths.Graphic
abbrev Job := ℚ × Cell × Cell
abbrev Result := ℚ × Cell × Rows
abbrev Seed := (Vectors × Rows) × Job

def remains (v : Job) (i : ℕ) := v.2.1.contains i && !(v.2.2.contains i)

def localEdge (v : Job) (e : Index) :=
  !(decide (e.1 = e.2)) && (remains v e.1 && remains v e.2)

def unitCost (p : Seed) (e : Index) := edgeEntry p.1.1.1 p.1.1.2.1 e.1 e.2

def admissible (p : Seed) (q : ℚ) (e : Index) :=
  localEdge p.2 e && decide (unitCost p e < q)

def priority (p : Seed) (e : Index) : ℚ :=
  if (mirror p.1.2).contains e && admissible p p.2.1 e then -1 else unitCost p e

def comesFirst (p : Seed) (e f : Index) :=
  decide (priority p f < priority p e) ||
    (decide (priority p f = priority p e) && decide (tie f < tie e))

def available (p : Seed) (q : ℚ) :=
  (indices p.1.1.1).filter (admissible p q)

def windowTree (p : Seed) (q : ℚ) (e : Index) : Tree :=
  (Market.vertices p.1.1.1, (available p q).filter (comesFirst p e))

def addNow (p : Seed) (q : ℚ) (e : Index) : Bool :=
  !((layer (windowTree p q e) (e.1,e.1) e.1 (windowTree p q e).1.length).contains e.2)

def chosen (p : Seed) (q : ℚ) := (available p q).filter (addNow p q)

def grow (a : OldRows.Program) (r : ℚ) (v : Job) : Result :=
  (v.1,v.2.1,(edgePairs a.1.1.1).filter fun e => (chosen (a.1,v) (Due.limit v.1 r)).contains e)

def grove (a : OldRows.Program) (r : ℚ) (jobs : List Job) := jobs.map (grow a r)

noncomputable section
open scoped Classical
variable {n : ℕ} {T : Labels n} {c : Vec n} {l z : ℝ} {J : Piece n} {p : Seed} {q : ℚ}

structure Bed (T : Labels n) (c : Vec n) (l z : ℝ) (J : Piece n) (p : Seed) (q : ℚ) : Prop where
  count : p.1.1.1 = n
  cost : edgeVec n p.1.1.2.1 = c
  tree : Copies T.val p.1.2
  rest : members n p.2.2.1 \ members n p.2.2.2 = J
  level : (p.2.1:ℝ) = l
  upper : ∀ e, c e < z ↔ c e < (q:ℝ)

namespace Bed
variable (b : Bed T c l z J p q)
include b

theorem unit (u v : Fin n) : (unitCost p (u.val,v.val) : ℝ) = c s(u,v) := by
  rw [unitCost,b.count,← b.cost,edgeVec_mk]

theorem area (u : Fin n) : remains p.2 u.val = true ↔ u ∈ J := by
  rw [remains,← b.rest,mem_sdiff,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,
    List.contains_iff_mem,List.contains_iff_mem,mem_members,mem_members]

theorem interior (u v : Fin n) : localEdge p.2 (u.val,v.val) = true ↔
    s(u,v) ∈ insideEdges J := by
  simp only [localEdge,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,
    decide_eq_true_eq,← Fin.ext_iff,b.area u,b.area v,mem_insideEdges,Sym2.mk_isDiag_iff]
  refine and_congr_right fun _ => ⟨?_,fun h => ⟨h u (Sym2.mem_mk_left ..),h v (Sym2.mem_mk_right ..)⟩⟩
  intro h a ha
  rcases Sym2.mem_iff.mp ha with rfl|rfl
  · exact h.1
  · exact h.2

theorem priority_eq (u v : Fin n) : (priority p (u.val,v.val) : ℝ) =
    tariff T c l J s(u,v) := by
  simp only [priority,admissible,Bool.and_eq_true,List.contains_iff_mem,b.tree.treeRecords u v,
    b.interior u v,decide_eq_true_eq,← Rat.cast_lt (K:=ℝ),b.unit u v,b.level,tariff,start,
    mem_inter,insideLow,mem_filter,apply_ite,Rat.cast_neg,Rat.cast_one]
  split_ifs <;> rfl

theorem available_spec : Records (insideLow c z J) (available p q) := by
  intro u v
  have mem : (u.val,v.val) ∈ indices n := List.mem_flatMap.mpr
    ⟨u.val,List.mem_range.mpr u.isLt,List.mem_map.mpr ⟨v.val,List.mem_range.mpr v.isLt,rfl⟩⟩
  rw [available,b.count,List.mem_filter,and_iff_right mem,admissible,Bool.and_eq_true,
    b.interior,decide_eq_true_eq,← Rat.cast_lt (K:=ℝ),b.unit,← b.upper,insideLow,mem_filter]

end Bed
end
end Reservations.Paper.Cable.Mate
#print axioms Reservations.Paper.Cable.Mate.Bed.priority_eq
#print axioms Reservations.Paper.Cable.Mate.Bed.available_spec
