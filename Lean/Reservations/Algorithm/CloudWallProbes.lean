import CloudWallOrder
import CloudWallCapTiming
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A finite rational search for any real premium. Include the endpoints,
then take all pairwise midpoints. Repetition retains the event itself. -/
namespace Reservations.Paper.Due
open Turing Turing.MultiTapeTM ComputableInPolyTime
open Flex Flex.Measure Finset
set_option maxHeartbeats 980000
set_option maxRecDepth 9800

def endpoints (zs : List ℚ) := 0 :: 0.07204 :: zs

def probes (zs : List ℚ) :=
  (endpoints zs).flatMap fun x => (endpoints zs).map fun y => (x+y)/2

section
attribute [local irreducible] encList encPair encRat

theorem endpoints_poly : ComputableInPolyTime endpoints SmallCut.ratListEnc SmallCut.ratListEnc := by
  exact (listAppend encRat).comp ((const [0,0.07204]).prod id')

theorem probes_poly : ComputableInPolyTime probes SmallCut.ratListEnc SmallCut.ratListEnc := by
  have x := fst encRat encRat
  have y := snd encRat encRat
  have avg := rat_div' (rat_add' x y) (const 2)
  have p := fst SmallCut.ratListEnc encRat
  have t := mapWith avg (snd SmallCut.ratListEnc encRat) (endpoints_poly.comp p)
  exact flatMapWith t id' endpoints_poly
end

noncomputable section
open scoped Classical
variable {h : ℝ}

def EquivalentTests (h : ℝ) (r : ℚ) (zs : List ℚ) : Prop :=
  ∀ z ∈ zs, ((z:ℝ) < h ↔ z < r) ∧ ((z:ℝ) ≤ h ↔ z ≤ r)

theorem probes_spec (hh : h ∈ Set.Ioc 0 0.07204) (zs : List ℚ) :
    ∃ r ∈ probes zs, EquivalentTests h r (endpoints zs) := by
  let Z := (endpoints zs).toFinset
  let U := Z.filter fun z : ℚ => (z:ℝ) ≤ h
  let V := Z.filter fun z : ℚ => h ≤ (z:ℝ)
  have lo : U.Nonempty := ⟨0, mem_filter.mpr ⟨by simp [Z,endpoints], by simpa using hh.1.le⟩⟩
  have hi : V.Nonempty := ⟨0.07204, mem_filter.mpr ⟨by simp [Z,endpoints], by
    norm_num
    norm_num at hh
    exact hh.2⟩⟩
  let u := U.max' lo
  let v := V.min' hi
  obtain ⟨hu,lu⟩ := mem_filter.mp (U.max'_mem lo)
  obtain ⟨hv,lv⟩ := mem_filter.mp (V.min'_mem hi)
  change (u:ℝ) ≤ h at lu
  change h ≤ (v:ℝ) at lv
  have inU : u ∈ endpoints zs := List.mem_toFinset.mp hu
  have inV : v ∈ endpoints zs := List.mem_toFinset.mp hv
  refine ⟨(u+v)/2, List.mem_flatMap.mpr ⟨u,inU,List.mem_map.mpr ⟨v,inV,rfl⟩⟩,?_⟩
  intro z hz
  have hz' : z ∈ Z := List.mem_toFinset.mpr hz
  have left (b : (z:ℝ) ≤ h) : z ≤ u := le_max' _ _ (mem_filter.mpr ⟨hz',b⟩)
  have right (b : h ≤ (z:ℝ)) : v ≤ z := min'_le _ _ (mem_filter.mpr ⟨hz',b⟩)
  rw [← Rat.cast_lt (K:=ℝ),← Rat.cast_le (K:=ℝ)]
  push_cast
  rcases lt_trichotomy (z:ℝ) h with lt|eq|gt
  · have hx : (z:ℝ) ≤ u := by exact_mod_cast left lt.le
    constructor <;> constructor <;> intro <;> linarith
  · have hx : (z:ℝ) ≤ u := by exact_mod_cast left eq.le
    have hy : (v:ℝ) ≤ z := by exact_mod_cast right eq.ge
    constructor <;> constructor <;> intro <;> linarith
  · have hy : (v:ℝ) ≤ z := by exact_mod_cast right gt.le
    constructor <;> constructor <;> intro <;> linarith

end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.probes_spec
#print axioms Reservations.Paper.Due.probes_poly
