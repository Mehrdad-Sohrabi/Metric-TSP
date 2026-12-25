import Reservations.SiteTodayTemplate
import Reservations.SiteTodaySweep
import Reservations.SiteTodayNet
/-!
# Assembly of the complete switch plan from priced physical labels (§11)

Given the retained labels and the ordinary quotient attachments, the
cut tests, all parity decisions, eligibility sets, component order and
the bridge to the priced tour are now determined by the site lists.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2900000
set_option maxRecDepth 10000
variable {n m k : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
  (σ : Fin k ≃ (family J A hh hc hT).Index) (f : Fin m → Fin L.m)
  (Z : ∀ i, Slot L (f i)) (M : Edges n)
local notation "ℱ" => family J A hh hc hT
local notation "ℬ" => networks J A hh hc hT
local notation "ℛ" => row J A hh hc hT

def showAt (j : ℤ) (a : Label n) := d.band a < d.s j ∨ ∀ i, a ∉ (ℛ (σ i)).spokes

def template : Template L f k where
  core := M
  slot := Z
  child := fun i => (ℱ).child (σ i.rev).1 (σ i.rev).2
  rest := fun i => (ℱ).rest (σ i.rev).1 (σ i.rev).2
  edge := fun i => repair J A hh hc hT (σ i.rev)
  pos := fun i => clock (siteLevel L f) (pieceLevel J A hh hc hT σ i)
  showPiece := fun i => showAt J A hh hc hT σ (pieceLevel J A hh hc hT σ i)
  showOrd := fun i => showAt J A hh hc hT σ (siteLevel L f i + 1)

local notation "𝒟" => template J A hh hc hT σ f Z M

structure Built : Prop where
  sorted : IsSorted J A hh hc hT σ
  strict : StrictMono f
  off : ∀ i, f i ∉ used J A hh
  links : (𝒟).Connected
  layers : ∀ j ∈ J, AvailableLayer A hh j (slab A h j (𝒟).full) M

def amount (W : Realized L T) (Y : ℤ → Piece n → Labels n) (released : ℝ) : Prop :=
  cost (Windows.clipped d) M +
    (∑ i, (Windows.clipped d (Z i).mate + Windows.clipped d (Z i).link - (Z i).saving)) +
      (ℬ).reductions ≤ netPrice d W.plan ((ℱ).edited Y) + (ℬ).forestPrice + released

namespace Built
variable {J A hh hc hT σ f Z M} (B : Built J A hh hc hT σ f Z M)

include B in
theorem legal : (𝒟).Legal where
  toConnected := B.links
  strict := B.strict
  monotone := (clock_mono (siteLevel L f)).comp (increasing J A hh hc hT σ B.sorted)
  links i := (mem_filter.mp (good J A hh hc hT (σ i.rev)).repair.choose_spec.1).2
  separate _ := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha

theorem physical : Physical J A hh hc hT σ f B.legal.interleaved where
  sorted := B.sorted
  strict := B.strict
  off := B.off
  ordinary i := (Z i).ends.mem.1
  a i := (Z i).mate_band
  b i := (Z i).link_band
  pos _ := rfl
  test _ := rfl
  child _ := rfl
  rest _ := rfl
  all _ := rfl
  pick _ := rfl
  layers := B.layers

theorem restore : B.physical.place.schedule.Restoration :=
  B.physical.sweep (fun i => (Z i).mate_hit) (fun i => (Z i).link_hit) B.links.pieces B.links.parts

theorem paid {W : Realized L T} {Y : ℤ → Piece n → Labels n} {released : ℝ}
    (pay : amount J A hh hc hT f Z M W Y released) :
    Paid J A hh hc hT W Y released B.legal.interleaved := by
  unfold amount at pay
  unfold Paid
  rw [netPrice,Template.Legal.savings]
  change cost _ (M + copies univ (fun i => (Z i).mate) + copies univ (fun i => (Z i).link)) -
    (∑ i, (Z i).saving) + _ ≤ _
  rw [cost_add,cost_add,cost_copies,cost_copies]
  rw [sum_sub_distrib,sum_add_distrib] at pay
  linarith only [pay]

def pricedPlan {W : Realized L T} {Y : ℤ → Piece n → Labels n} {released : ℝ}
    (pay : amount J A hh hc hT f Z M W Y released) : Repriced J A hh hc hT W Y released :=
  B.physical.invoice B.restore (B.paid pay)

end Built
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Built.pricedPlan
