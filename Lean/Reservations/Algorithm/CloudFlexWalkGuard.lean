import CloudFlexWalk
import CloudFlexRise
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Stability and nonexposure by scanning the surviving neighbours

At an earlier step only the two ends need checking. Connectivity is
tested in the entire live set just before their deletion, with the
candidate itself removed.
-/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price RecursiveTSP.Price.Exposure
open Column Grid Bands Bands.Residual SmallCut
set_option maxHeartbeats 1700000
set_option maxRecDepth 8600

def sees {α : Type} (K : List α) (f : α → Bool) := !(K.filter f).isEmpty
def avoids (n : ℕ) (U : Cell) (K : Cells) := K.filter fun W => !(equalCity n U W)
def blocked (v : Rate) (S : Cells) (U B : Cell) :=
  adjacent v (U,B) && !(listedIn v.1.1 S B)
def protectedAt (v : Rate) (K T : Cells) (a : Arc) :=
  let S := access v (avoids v.1.1 a.1 K) a.2
  !(sees T (blocked v S a.1))
def safeStep (v : Rate) (a : Arc) (p : Location) :=
  protectedAt v (liveAt p) [p.1.1,p.1.2] a

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {cs xs : List ℚ} {s : ℚ} {K T : Cells} {U : Cell} {a : Arc}
local notation "rate" => ((n,cs,xs),s)

theorem sees_iff {α : Type} {K : List α} {f : α → Bool} :
    sees K f = true ↔ ∃ U ∈ K, f U = true := by
  simp only [sees,Bool.not_eq_true',← Bool.not_eq_true,List.isEmpty_iff,List.filter_eq_nil_iff]
  simp

theorem all_pass {α : Type} {K : List α} {f : α → Bool} :
    (!(sees K f)) = true ↔ ∀ U ∈ K, ¬f U = true := by
  simp only [Bool.not_eq_true',← Bool.not_eq_true,sees_iff]
  simp

theorem avoided (n : ℕ) (U : Cell) (K : Cells) :
    reads n (avoids n U K) = (reads n K).erase (members n U) := by
  ext v
  simp only [mem_erase,reads_iff,avoids,List.mem_filter,Bool.not_eq_true',← Bool.not_eq_true,
    equalCity_iff]
  constructor
  · rintro ⟨V,⟨hv,ne⟩,rfl⟩
    exact ⟨Ne.symm ne,V,hv,rfl⟩
  rintro ⟨ne,V,hv,rfl⟩
  exact ⟨V,⟨hv,Ne.symm ne⟩,rfl⟩

theorem Context.protectedAt_iff (h : Context R cs xs s)
    (anchor : members n a.2 ∈ reads n K) (adj : R.graph.Adj (members n a.1) (members n a.2)) :
    protectedAt rate K T a = true ↔
      ∀ B ∈ reads n T, R.graph.Adj (members n a.1) B →
        (remaining R.graph ((reads n K).erase (members n a.1))).Reachable (members n a.2) B := by
  have hm : members n a.2 ∈ reads n (avoids n a.1 K) := by
    rw [avoided]
    exact mem_erase.mpr ⟨adj.ne.symm,anchor⟩
  have eq (B : Cell) :
      listedIn n (access rate (avoids n a.1 K) a.2) B = true ↔
        (remaining R.graph ((reads n K).erase (members n a.1))).Reachable
          (members n a.2) (members n B) := by
    rw [listedIn_iff,← reads_iff,h.access_iff hm,avoided]
  rw [protectedAt]
  dsimp only
  rw [all_pass]
  simp only [blocked,Bool.and_eq_true,h.adjacent_iff,Bool.not_eq_true',
    ← Bool.not_eq_true,eq]
  constructor
  · intro ok b hb he
    obtain ⟨B,hu,rfl⟩ := reads_iff.mp hb
    exact Classical.byContradiction fun hn => ok B hu ⟨he,hn⟩
  rintro ok B hb ⟨he,hn⟩
  exact hn (ok _ (reads_iff.mpr ⟨B,hb,rfl⟩) he)

theorem Context.safeStep_iff (h : Context R cs xs s)
    {p : Location} {t : Region.Step n}
    (ht : t.Available R) (hp : AtStep t p)
    (anchor : members n a.2 ∈ t.live) (adj : R.graph.Adj (members n a.1) (members n a.2)) :
    safeStep rate a p = true ↔
      ∀ B ∈ t.ends, R.graph.Adj (members n a.1) B →
        (remaining R.graph (t.live.erase (members n a.1))).Reachable (members n a.2) B := by
  have hl : reads n (liveAt p) = t.live := hp.liveAt_eq ht
  have he : reads n [p.1.1,p.1.2] = t.ends := by
    simp [reads,hp.first,hp.second,Region.Step.ends]
  rw [safeStep,h.protectedAt_iff (K:=liveAt p) (by rw [hl]; exact anchor) adj,hl,he]

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Context.safeStep_iff
