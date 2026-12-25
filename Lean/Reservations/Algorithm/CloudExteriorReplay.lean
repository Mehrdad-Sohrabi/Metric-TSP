import CloudExteriorSlotTime
import CloudExteriorAgenda
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Simultaneous readout of the seven edited graphs. Each accepted
bundle also records the possible two-color use of a unique crossing. -/
noncomputable section
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Paper.Flex Paper.SmallCut RecursiveTSP.Pricing
open MetricTSP (edgeVec)
open scoped Classical
set_option maxHeartbeats 1320000
set_option maxRecDepth 8700

def freshList (B : List Bundle) := B.flatMap fun b => freshEdges b.2.1

def singleAt (book : List Pair) (b : Bundle) :=
  decide ((oldAt book b).length = 1)

def replay (n : ℕ) (cs : List ℚ) (book : List Pair) (B : List Bundle) (P U : Cell) :
    Pattern := fun z =>
  bit (((revised book (script n cs book z B)).filter (outward P U)).length)

variable {n : ℕ} {S : Finset (Shore (n+1))} {C : Shore (n+1) → Finset (Shore (n+1))}
    {T : Sample n} {i j : RootLabel n} {cs xs : List ℚ} {book : List Pair}
    {B : List Bundle}
local notation "G" => sampled T i j
local notation "W" => firstAttachment T i
local notation "c" => edgeVec (n+1) cs
local notation "x" => edgeVec (n+1) xs
local notation "M" => members (n+1)

structure Snapshot (T : Sample n) (i j : RootLabel n)
    (S : Finset (Shore (n+1))) (C : Shore (n+1) → Finset (Shore (n+1)))
    (cs : List ℚ) (book : List Pair) (B : List Bundle) where
  run : Run (sampled T i j) (firstAttachment T i) S C
  label : Shore (n+1) → Label (n+1)
  f : Shore (n+1) → Bundle
  listing : Paint.Lists S f B
  past : Ordered run.extras (freshList B)
  off : ∀ Q ∈ S, j.val ∉ internalEdges Q
  plays : ∀ Q ∈ S, ∀ z, RendersMove (emit n cs book z (f Q)) Q (run.u Q) (run.m Q z)
  unitOk : ∀ Q ∈ S, singleAt book (f Q) = true →
    low n cs (oldAt book (f Q)) = code (label Q) ∧
      (unitMove (label Q)).Sound (sampled T i j) Q (run.u Q)

namespace Snapshot
variable (h : Snapshot T i j S C cs book B)

def singles : Finset (Shore (n+1)) := S.filter (fun Q => singleAt book (h.f Q) = true)

def pairGain (xs : List ℚ) :=
  ∑ Q ∈ h.singles, c (h.label Q) * Panel.weight (edgeVec (n+1) xs) Q (h.run.u Q)

def paid (xs : List ℚ) (nine : Bool) :=
  h.run.earnings c (edgeVec (n+1) xs) + if nine then h.pairGain xs else 0

theorem emitted (z : Position) :
    Paint.Lists S (emit n cs book z ∘ h.f) (script n cs book z B) := by
  obtain ⟨w,nd,eq,hit⟩ := h.listing
  exact ⟨w,nd,eq,by rw [script,←List.map_map,hit]⟩

variable {D : Finset (Shore (n+1))} (data : Ordered (sampled T i j) book) (site : Sites (sampled T i j) (firstAttachment T i) D C) (sub : S ⊆ D)
include data site sub

theorem graph (z : Position) :
    Ordered (result G S (fun Q => h.run.m Q z))
      (revised book (script n cs book z B)) :=
  revised_spec (h.emitted z) (fun Q hq => h.plays Q hq z) data
    (site.hier sub h.run.chosen) (fun Q hq => (h.run.history Q hq).valid z) h.off

theorem available_iff (P U : Cell) (z : Position) :
    replay n cs book B P U z = true ↔
      available G S h.run.m (outer (M P) (M U)) z := by
  rw [replay,bit_true,(h.graph data site sub z).count_eq (outward_renders (n+1) P U)]
  rfl

theorem available_slots {P U : Cell} (hp : M P ∈ D) (hu : M U ∈ C (M P)) :
    Run.enough (Exchange.count h.run.extras (outer (M P) (M U)))
      (fun z => replay n cs book B P U z = true) := by
  simp only [h.available_iff data site sub]
  exact h.run.available_enough site sub hp hu

end Snapshot
end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.Snapshot.graph
#print axioms Reservations.Exterior.Code.Snapshot.available_slots
