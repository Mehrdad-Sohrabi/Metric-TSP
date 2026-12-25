import CloudKeepCondensed
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # One list of geometric snapshots suffices for the wall flags -/
noncomputable section
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands
open SmallCut MetricTSP Assembly Bands.Region.Schedule
open scoped Classical
set_option maxHeartbeats 1550000
set_option maxRecDepth 8500

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {i : Fin L.m}
    {rx : RationalData x} {P : Cells} {p t l w : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
    {G : List Evaluation}
local notation "Z" => fundedRequests L p q t l w

structure Summaries (L : d.Schedules hx) (G : List Evaluation) : Prop where
  sound : ∀ g ∈ G, ∃ i, Snapshot L i g
  complete : ∀ i, ∃ g ∈ G, Snapshot L i g

theorem Snapshot.unique {a : Evaluation} {j : Fin L.m}
    (h : Snapshot L i a) (h' : Snapshot L j a) : i = j := by
  have hu : (L.step i).U ∈ (L.step j).ends := by
    rw [← h.atStep.first,h'.atStep.first]
    exact mem_insert_self _ _
  exact L.no_repeat (mem_insert_self _ _) hu

theorem Summaries.recognized (h : Summaries L G)
    (hp : ListsPool Z P) (hq : LowDirections L rx q) :
    ∃ A : List Sign.Site, Sign.ListsSites rx Z A ∧
      Sign.flags n (generate P G) = Sign.flags n A := by
  choose idx snap using (fun k : {g // g ∈ G} => h.sound k.val k.property)
  choose site cert using
    (fun k : {g // g ∈ G} => (snap k).automatic_correct hp hq)
  refine ⟨G.attach.map site,⟨?_,?_⟩,?_⟩
  · intro a ha
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨idx k,(cert k).1⟩
  · intro j
    obtain ⟨g,hg,hj⟩ := h.complete j
    let k := (⟨g,hg⟩ : {g // g ∈ G})
    exact ⟨site k,List.mem_map.mpr ⟨k,List.mem_attach ..,rfl⟩,(snap k).unique hj ▸ (cert k).1⟩
  have eq : G.attach.map (fun k => automatic P k.val) = generate P G := by simp [generate]
  rw [← eq]
  simp only [Sign.flags,List.flatMap_map]
  have left : (Sign.sources ∘ fun k : {g // g ∈ G} => automatic P k.val) =
      Sign.sources ∘ site := funext fun k => (cert k).2.1
  have right : (Sign.targets n ∘ fun k : {g // g ∈ G} => automatic P k.val) =
      Sign.targets n ∘ site := funext fun k => (cert k).2.2
  simp only [Function.comp_def] at left right
  rw [left,right]

end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Summaries.recognized
