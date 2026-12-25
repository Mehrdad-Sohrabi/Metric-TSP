import CloudJointProbeSearch
import CloudJointProbeTime
import Reservations.SpokeAdvanceEarlySplit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Recovering the component of a child in a low prefix -/
namespace Reservations.Paper.Cable.PathBoard
open TSPGap Finset RecursiveTSP RecursiveTSP.Price Paths.Graphic
open Assembly.Discount.Cutoff Bands.Schedules
set_option maxHeartbeats 1300000
set_option maxRecDepth 8800

def touchesCity (n : ℕ) (p : Rows) (D : City) (w : ℕ) :=
  !((List.range n).filter fun y => D.contains y && (search n p y).contains w).isEmpty

def span (n : ℕ) (p : Rows) (D : City) :=
  (List.range n).filter (touchesCity n p D)

noncomputable section
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {L : d.Schedules hx} {i : Fin L.m} {t : ℝ} {U : Piece n} {D : City} {p : Rows}

theorem span_spec (band : Assembly.Discount.Cutoff.Band d (L.site i).level t)
    (prefixes : Records (L.lowPrefix t) p) (child : d.Cell (L.site i).level U)
    (data : Side U D) : Side (part L t U) (span n p D) := by
  have sub : L.lowPrefix t ⊆ TSPGap.edgeFinset n :=
    (filter_subset _ _).trans (low_subset _ _)
  intro w
  simp only [span,List.mem_filter,List.mem_range,w.isLt,true_and,touchesCity,any_vertex,
    Bool.and_eq_true,search_spec sub prefixes,List.contains_iff_mem]
  constructor
  · rintro ⟨a,ha,h⟩
    rw [part_eq band (i:=i) rfl child ((data a).mp ha)]
    exact spanAt_mem.mpr h
  intro h
  obtain ⟨a,ha⟩ := child.nonempty
  rw [part_eq band (i:=i) rfl child ha] at h
  exact ⟨a,(data a).mpr ha,spanAt_mem.mp h⟩

theorem span_eq (band : Assembly.Discount.Cutoff.Band d (L.site i).level t)
    (prefixes : Records (L.lowPrefix t) p) (child : d.Cell (L.site i).level U)
    (data : Side U D) : SmallCut.members n (span n p D) = part L t U := by
  ext w
  rw [SmallCut.mem_members,span_spec band prefixes child data]
end

section
open Board Flex Market Turing Turing.MultiTapeTM ComputableInPolyTime
attribute [local irreducible] encPair encNat encList encRat encUnary search
abbrev chamberCode := encPair dataCode nodeCode
abbrev whereCode := encPair chamberCode encNat

theorem touchesCity_poly : ComputableInPolyTime
    (fun a : ((ℕ × Rows) × City) × ℕ =>
      touchesCity a.1.1.1 a.1.1.2 a.1.2 a.2)
    whereCode encBool := by
  have p := fst whereCode encNat
  have y := snd whereCode encNat
  have seen := search_poly.comp (p.fst'.fst'.prod y)
  have hit := bool_and' (contains p.fst'.snd' y) (contains seen p.snd')
  have xs := filterWith hit id' (binary_range.comp (fst chamberCode encNat).fst'.fst')
  exact bool_not.comp ((listIsEmpty' encNat).comp xs)

theorem span_poly : ComputableInPolyTime
    (fun a : (ℕ × Rows) × City => span a.1.1 a.1.2 a.2)
    chamberCode nodeCode :=
  filterWith touchesCity_poly id' (binary_range.comp (fst dataCode nodeCode).fst')
end
end Reservations.Paper.Cable.PathBoard
#print axioms Reservations.Paper.Cable.PathBoard.span_spec
#print axioms Reservations.Paper.Cable.PathBoard.span_poly
