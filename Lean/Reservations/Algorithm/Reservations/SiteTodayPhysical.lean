import Reservations.SiteTodayFrames
/-!
# Building the multilevel plan from ordinary class completions (§11)

Two spatial facts about the ordinary quotient now suffice. The result
must span each lower band and must connect the chosen principal class
before its ordinary step. All same-level spoke incidences, all piece
joins before and during the switches, and all ordinary cell joins are
proved from those facts. The final requirement concerns the net price
of the retained ordinary attachments and the chosen class labels.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved MultilevelSchedule
set_option maxHeartbeats 3500000
set_option maxRecDepth 9900
variable {n m k : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {j : ℤ}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
  (σ : Fin k ≃ (family J A hh hc hT).Index) (f : Fin m → Fin L.m)
  (Z : ∀ i, Slot L (f i)) (Y : ℤ → Piece n → Labels n) (X : Edges n)
local notation "ℱ" => family J A hh hc hT
local notation "ℳ" => initial J A hh hc hT Y X
local notation "𝒟" => template J A hh hc hT σ f Z (ℳ)

theorem physical_layers (v : Valid (ℱ) Y) (live : Preserved d (𝒟).full)
    (hj : j ∈ J) : AvailableLayer A hh j (slab A h j (𝒟).full) (ℳ) where
  groups := by
    intro K hK
    have sub : ∀ e ∈ (ℳ), e ∈ (𝒟).full :=
      fun _ he => Multiset.mem_add.mpr (.inl he)
    have keep := protected_kept J A hh hc hT Y X
    by_cases hK' : K ∈ (A j).due hh
    · have mem : K ∈ (ℱ).pieces j := by rw [selects];exact hK'
      let r : (ℱ).Index := ⟨⟨j,hj⟩,⟨K,mem⟩⟩
      exact join_scheduled live sub v keep r (repaired J A hh hc hT σ f Z (ℳ) r)
    exact join_unchanged live sub ((A j).locate hK) v keep hj hK'
  centres := fun _ hi => live.joined (lower_slab A hh) ((A j).end_cell hi)
  spokes := fun _ he => initial_spokes J A hh hc hT Y X hj he

theorem physical_pieces (ord : IsSorted J A hh hc hT σ) (strict : StrictMono f)
    (v : Valid (ℱ) Y) (live : Preserved d (𝒟).full) (i : Fin k) :
    let N := project ((𝒟).showPiece i) (𝒟).core + (𝒟).frame i
    Joined N ((𝒟).child i) ∧ Joined N ((𝒟).rest i) := by
  let r := σ i.rev
  have z := Board.at_location (called J A hh hc hT r)
  have lo := frame_below J A hh hc hT σ f Z (ℳ) ord strict i
  have left := live.joined lo (good J A hh hc hT r).cell
  refine ⟨left,?_⟩
  refine join_remainder (j:=r.1) live lo z v (protected_kept J A hh hc hT Y X)
    r.1.property r.2.property ?_
  intro a mem inside _ band
  exact Multiset.mem_add.mpr (.inl (Multiset.mem_filter.mpr
    ⟨mem,stage_visible J A hh hc hT σ a (z.stable (window d r.1 hh) inside band)⟩))

def classes : Prop :=
  ∀ i, Joined (beforeOrd J A hh hc hT σ f Z (ℳ) i) (Z i).C

theorem physical (ord : IsSorted J A hh hc hT σ) (strict : StrictMono f)
    (off : ∀ i, f i ∉ used J A hh) (v : Valid (ℱ) Y)
    (live : Preserved d (𝒟).full) (step : classes J A hh hc hT σ f Z Y X) :
    Built J A hh hc hT σ f Z (ℳ) where
  sorted := ord
  strict := strict
  off := off
  links := {
    loopless := initial_simple J A hh hc hT Y X v
    joined := live.full
    pieces := physical_pieces J A hh hc hT σ f Z Y X ord strict v live
    parts := by
      intro i
      have lo := ordinary_below J A hh hc hT σ f Z (ℳ) strict i
      have left := live.joined lo (L.end_cell (Z i).ends.mem.1).1
      have right := live.joined lo (L.end_cell (Z i).ends.mem.2).1
      exact ⟨in_ordinary J A hh hc hT σ f Z (ℳ) i left,
        in_ordinary J A hh hc hT σ f Z (ℳ) i right,
        in_ordinary J A hh hc hT σ f Z (ℳ) i (step i)⟩
  }
  layers := fun _ => physical_layers J A hh hc hT σ f Z Y X v live

/-- The finite orderings of both lists are inferred, including empty lists. -/
theorem from_classes (v : Valid (ℱ) Y)
    (labels : ∀ i, Slot L (original J A hh i)) {W : Realized L T} {released : ℝ}
    (live : Preserved d (template J A hh hc hT (sequence J A hh hc hT)
      (original J A hh) labels (ℳ)).full)
    (step : classes J A hh hc hT (sequence J A hh hc hT) (original J A hh) labels Y X)
    (fee : amount J A hh hc hT (original J A hh) labels (ℳ) W Y released) :
    Nonempty (Repriced J A hh hc hT W Y released) :=
  ⟨(physical J A hh hc hT (sequence J A hh hc hT) (original J A hh) labels Y X
    (sorted J A hh hc hT) (original_strict J A hh) (original_off J A hh) v live step).pricedPlan fee⟩

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.from_classes
