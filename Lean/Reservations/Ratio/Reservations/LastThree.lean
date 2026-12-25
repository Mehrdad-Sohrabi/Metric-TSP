import Reservations.JointPayment

/-!
# Only the three modified tour comparisons can need another tour
The full and positive-part estimates already supply all the shared
credit. For each further claim compare its proposed price to the
positive list before asking for a new tour.
-/
noncomputable section
namespace Reservations.Grid
open Finset TSPGap Classical RecursiveTSP Column Bands.Schedules
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
variable {L : D.Schedules hx} {T K₀ : Finset (Label n)} (W : Realized L T)

def improvement (c : Vec n) (B₀ best proposal : ℝ) :=
  best < proposal → TourAt c (B₀-proposal)

def Modified (hc : IsMetric c) (H D₀ : ℝ) (a : Additional) :=
  let offer := improvement c (3/2+D₀) (totalScore W hc H)
  let before := (baseline W H).full + floorPrice L hc
  offer (before + windowBalance L hc + a.split) ∧
  offer (before + a.later) ∧ offer (before + a.spokes)

theorem improvement.give {B₀ best proposal : ℝ}
    (h : improvement c B₀ best proposal) (t : TourAt c (B₀-best)) :
    TourAt c (B₀-proposal) := by
  rcases lt_or_ge best proposal with hh|hh
  · exact h hh
  exact t.mono (sub_le_sub_left hh _)

theorem funded {hc : IsMetric c} {H D₀ : ℝ} {a : Additional}
    (best : TourAt c (3/2+D₀-totalScore W hc H)) (h : Modified W hc H D₀ a) :
    Advances W H D₀ (steps W hc a) := by
  obtain ⟨hs,hl,hp⟩ := h
  refine ⟨fun _ => best,fun _ => ?_,fun _ => ?_,fun _ => ?_,fun _ => ?_⟩
  · apply best.mono
    dsimp only [baseline,totalScore,steps,LinkReduction.score,freed]
    exact le_of_eq (by ring)
  · apply (hs.give best).mono
    dsimp only [steps,baseline]
    exact le_of_eq (by ring)
  · apply (hl.give best).mono
    dsimp only [steps,baseline]
    exact le_of_eq (by ring)
  · apply (hp.give best).mono
    dsimp only [steps,baseline]
    exact le_of_eq (by ring)

def guaranteed (hc : IsMetric c) : Additional :=
  ⟨freed W + max 0 (windowBalance L hc) - windowBalance L hc,
    freed W + max 0 (windowBalance L hc),freed W + max 0 (windowBalance L hc)⟩

theorem no_improvement (hc : IsMetric c) (H D₀ : ℝ) :
    Modified W hc H D₀ (guaranteed W hc) := by
  dsimp only [Modified,improvement,guaranteed,baseline,totalScore,LinkReduction.score,
    freed, Bands.Schedules.joint,floorPrice,windowBalance]
  exact ⟨fun h => (by linarith only [h]),fun h => (by linarith only [h]),
    fun h => (by linarith only [h])⟩

end Reservations.Grid
