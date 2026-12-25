import Reservations.HeadT1Art
import Reservations.PathPaperPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Combining the path and head rows at the same β
The net articulation amount appears with opposite signs on the two
rows. The site improvement is left available after the cancellation.
-/
noncomputable section
namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Paths.Global
set_option maxHeartbeats 3600000

variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
  (weights : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ)

local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕣" => Fin.last n

variable {tree : Finset (Label (n+1))}
  {g : Paths.Global.Ledger} {u : TourTerms} {β : ℝ}

theorem path_head (witness : Realized 𝕃 tree)
    (h : PaperComparisons hc ((C.fullPrescription K₀).links 𝕃 hc ht) witness 𝕣 g u)
    (full : ∀ R, ((𝕃).localPlan R).Full) (hb : β ≤ Paths.Global.upper 𝕃 K₀ witness g u) :
    (((C.fullPrescription K₀).links 𝕃 hc ht)).path - pathAt hc ((C.fullPrescription K₀).links 𝕃 hc ht) witness (𝕃).sideCredit β + headBalance hc hx C ht weights β ≤
      chainBalance hc hx C ht weights β - atSites 𝕃 (improvement 𝕃) := by
  rw [headBalance_eq_art]
  linarith only [paper_path_transfer h full hb]

/-- The same transfer directly from the initial head charge. -/
theorem path_charge (witness : Realized 𝕃 tree)
    (hn2 : 2 ≤ n+1) (h : PaperComparisons hc ((C.fullPrescription K₀).links 𝕃 hc ht) witness 𝕣 g u)
    (full : ∀ R, ((𝕃).localPlan R).Full) (hb : β ≤ Paths.Global.upper 𝕃 K₀ witness g u) :
    (((C.fullPrescription K₀).links 𝕃 hc ht)).path - pathAt hc ((C.fullPrescription K₀).links 𝕃 hc ht) witness (𝕃).sideCredit β + charge hc hx C ht hn2 β ≤
      chainBalance hc hx C ht weights β +
        atSites 𝕃 (fun i => memberBill 𝕃 i - improvement 𝕃 i) := by
  have hh := charge_sub_memberBill hc hx C ht hn2 weights β
  have hp := path_head hc hx C ht weights witness h full hb
  have eq : atSites 𝕃 (fun i => memberBill 𝕃 i - improvement 𝕃 i) =
      atSites 𝕃 (memberBill 𝕃) - atSites 𝕃 (improvement 𝕃) := by
    simp only [atSites,mul_sub,sum_sub_distrib]
  rw [eq]
  linarith only [hh,hp]

/-- Choosing the specified path tour supplies the common upper bound
and both comparisons at its own cost. -/
theorem exists_path_head (witness : Realized 𝕃 tree)
    (h : PaperComparisons hc ((C.fullPrescription K₀).links 𝕃 hc ht) witness 𝕣 g u)
    (full : ∀ R, ((𝕃).localPlan R).Full) :
    ∃ β, TourAt c β ∧
      (((C.fullPrescription K₀).links 𝕃 hc ht)).path - pathAt hc ((C.fullPrescription K₀).links 𝕃 hc ht) witness (𝕃).sideCredit β + headBalance hc hx C ht weights β ≤
        chainBalance hc hx C ht weights β - atSites 𝕃 (improvement 𝕃) :=
  ⟨Paths.Global.upper 𝕃 K₀ witness g u,h.tour.tour,path_head hc hx C ht weights witness h full le_rfl⟩

end Reservations.Review.Initial
#print axioms Reservations.Review.Initial.path_charge
