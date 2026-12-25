import CloudFlexBTest
import CloudFlexWalkContrib
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Boolean tests for usable adjacencies and ordinary children -/

namespace Reservations.Paper.Basis
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price RecursiveTSP.Price.Exposure
open Column Grid Bands Bands.Residual SmallCut Flex Flex.Measure
set_option maxHeartbeats 2000000
set_option maxRecDepth 8600

def failed (v : Rate) (K : Cells) (U A : Cell) :=
  adjacent v (U,A) && !(protectedAt v K K (U,A))

def passes (v : Rate) (F : Cells) (p : Arc) :=
  let K := avoids v.1.1 p.2 F
  adjacent v p && !(sees K (failed v K p.1))

def targets (v : Rate) (F : Cells) (U : Cell) := F.filter fun V => passes v F (U,V)

def ordinary (H : History) (U : Cell) :=
  let v := H.1.1
  let F := H.1.2
  listedIn v.1.1 (contributors H) U && (decide (loss v F U ≤ Column.theta) &&
    ((distinctCells v.1.1 (targets v F U)).length == 2))

def candidate (H : History) (p : Arc) := ordinary H p.1 && passes H.1.1 H.1.2 p
def heavy (H : History) (p : Arc) := candidate H p || candidate H p.swap
def inside (H : History) (p : Arc) := heavy H p && (ordinary H p.1 && ordinary H p.2)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {cs xs : List ℚ} {s : ℚ} {F : Cells} {U : Cell} {p : Arc}
    {q : Region.Schedule R R.children} {P : List Location}

local notation "rate" => ((n,cs,xs),s)
local notation "book" => ((rate,F),P)

theorem passes_iff (h : Context R cs xs s) (hf : reads n F = q.final) (p : Arc) :
    passes rate F p = true ↔ CanUse q (members n p.1) (members n p.2) := by
  let K := avoids n p.2 F
  have eq : reads n K = q.final.erase (members n p.2) := by rw [avoided,hf]
  simp only [passes,Bool.and_eq_true,h.adjacent_iff,CanUse]
  rw [← eq, all_pass]
  simp only [failed,Bool.and_eq_true,h.adjacent_iff,Bool.not_eq_true',← Bool.not_eq_true]
  refine and_congr_right fun _ => ?_
  constructor
  · intro ok a ha he
    obtain ⟨A,hA,rfl⟩ := reads_iff.mp ha
    apply (h.protectedAt_iff (K:=K) (T:=K) (a:=(p.1,A)) (reads_iff.mpr ⟨_,hA,rfl⟩) he).mp
    exact Classical.byContradiction fun bad => ok A hA ⟨he,bad⟩
  rintro ok A ha ⟨e,bad⟩
  have hm : members n A ∈ reads n K := reads_iff.mpr ⟨_,ha,rfl⟩
  exact bad ((h.protectedAt_iff (K:=K) (T:=K) (a:=(p.1,A)) hm e).mpr (ok _ hm e))

theorem targets_eq (h : Context R cs xs s) (hf : reads n F = q.final) (U : Cell) :
    reads n (targets rate F U) = nextTo q (members n U) := by
  ext V
  simp only [reads_iff,targets,List.mem_filter,passes_iff h hf,nextTo,mem_filter,← hf]
  constructor
  · rintro ⟨A,⟨hm,he⟩,rfl⟩
    exact ⟨⟨A,hm,rfl⟩,he⟩
  rintro ⟨⟨A,hm,rfl⟩,he⟩
  exact ⟨A,⟨hm,he⟩,rfl⟩

theorem distinct_length (n : ℕ) (K : Cells) : (distinctCells n K).length = (reads n K).card := by
  have nd := distinct_spec n K [] (by simp)
  have same : ((distinctCells n K).map (members n)).toFinset = reads n K := by
    ext U
    simp only [reads,List.mem_toFinset,distinctCells,nd.2,List.map_nil,List.not_mem_nil,or_false]
  rw [← same,distinctCells,List.toFinset_card_of_nodup nd.1,List.length_map]

theorem ordinary_test (h : Context R cs xs s) (hf : reads n F = q.final)
    (hp : StepsFor q P) (U : Cell) : ordinary book U = true ↔ members n U ∈ q.ordinary := by
  simp only [ordinary,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,listedIn_iff,← reads_iff,
    h.contributors_eq hf hp,distinct_length,targets_eq h hf]
  by_cases hu : members n U ∈ q.contributes
  · rw [and_iff_right hu,ordinary_iff q hu,← Rat.cast_le (K:=ℝ),h.loss_eq hf (mem_filter.mp hu).1]
  exact iff_of_false (fun h => hu h.1) (fun h => hu (mem_filter.mp h).1)

theorem heavy_test (h : Context R cs xs s) (hf : reads n F = q.final)
    (hp : StepsFor q P) {i j : Fin q.final.card}
    (hi : members n p.1 = q.U i) (hj : members n p.2 = q.U j) :
    heavy book p = true ↔ s(i,j) ∈ q.heavyEdges := by
  simp only [heavy,candidate,Bool.or_eq_true,Bool.and_eq_true,Prod.fst_swap,Prod.snd_swap,
    ordinary_test h hf hp,passes_iff h hf,hi,hj,heavy_iff,nextTo,mem_filter,
    q.U_mem,true_and]

end
end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.heavy_test

