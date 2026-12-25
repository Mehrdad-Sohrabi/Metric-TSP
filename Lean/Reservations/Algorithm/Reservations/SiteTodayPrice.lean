import Reservations.SiteTodayUnpruned
/-!
# Existence and exact net price of a physical completion (§11)

There are finitely many principal choices, orientations and subsets
of the physical labels for the remaining links. The legal set is
nonempty for every valid replacement graph, so the best net price is
attained. This is an existence argument for the integrality ratio.
It does not assert a complexity bound or an upper bound on the fee.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2600000
set_option maxRecDepth 10300
variable {n m : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {i : Fin L.m}

instance slotFinite : Finite (Slot L i) :=
  Finite.of_injective (fun z => (z.U,z.V,z.C,z.mate,z.link,z.swap)) (by
    intro z u e
    cases z
    cases u
    simp only [Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    rfl)

abbrev Choice (L : d.Schedules hx) (f : Fin m → Fin L.m) :=
  (∀ i, Slot L (f i)) × Labels n

variable [NeZero n] (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
  (Y : ℤ → Piece n → Labels n) (W : Realized L T)
local notation "ℱ" => family J A hh hc hT
local notation "ℬ" => networks J A hh hc hT
local notation "σ₀" => sequence J A hh hc hT
local notation "f₀" => original J A hh

def feasible (p : Choice L (f₀)) : Prop :=
  Built J A hh hc hT (σ₀) (f₀) p.1 (initial J A hh hc hT Y p.2.val)

def fee (p : Choice L (f₀)) :=
  cost (Windows.clipped d) (initial J A hh hc hT Y p.2.val) +
    (∑ i, (Windows.clipped d (p.1 i).mate + Windows.clipped d (p.1 i).link - (p.1 i).saving)) +
    (ℬ).reductions - (netPrice d W.plan ((ℱ).edited Y) + (ℬ).forestPrice)

theorem fee_iff (p : Choice L (f₀)) (r : ℝ) :
    fee J A hh hc hT Y W p ≤ r ↔
      amount J A hh hc hT (f₀) p.1 (initial J A hh hc hT Y p.2.val) W Y r := by
  rw [fee,sub_le_iff_le_add',amount]

def originalChoice : Choice L (f₀) :=
  ⟨slots (f₀) W, ((ℱ).edited Y).toFinset.filter (fun a => ¬assigned (f₀) W a)⟩

theorem feasible_original (v : Valid (ℱ) Y) :
    feasible J A hh hc hT Y (originalChoice J A hh hc hT Y W) :=
  keep_all_built J A hh hc hT (σ₀) (f₀) Y W v (sorted J A hh hc hT)
    (original_strict J A hh) (original_off J A hh)

theorem best_completion (v : Valid (ℱ) Y) :
    ∃ p : Choice L (f₀), feasible J A hh hc hT Y p ∧
      ∀ s, feasible J A hh hc hT Y s → fee J A hh hc hT Y W p ≤ fee J A hh hc hT Y W s := by
  letI := Fintype.ofFinite (Choice L (f₀))
  let S := univ.filter (feasible J A hh hc hT Y)
  have nonempty : S.Nonempty :=
    ⟨_,mem_filter.mpr ⟨mem_univ _,feasible_original J A hh hc hT Y W v⟩⟩
  obtain ⟨p,hp,minimal⟩ := exists_min_image S (fee J A hh hc hT Y W) nonempty
  exact ⟨p,(mem_filter.mp hp).2,fun s hs => minimal _ (mem_filter.mpr ⟨mem_univ _,hs⟩)⟩

def exactFee (v : Valid (ℱ) Y) :=
  fee J A hh hc hT Y W (best_completion J A hh hc hT Y W v).choose

theorem fee_le (v : Valid (ℱ) Y) {s : Choice L (f₀)} (ok : feasible J A hh hc hT Y s) :
    exactFee J A hh hc hT Y W v ≤ fee J A hh hc hT Y W s :=
  (best_completion J A hh hc hT Y W v).choose_spec.2 s ok

theorem completion_exists (v : Valid (ℱ) Y) :
    Nonempty (Repriced J A hh hc hT W Y (exactFee J A hh hc hT Y W v)) := by
  let s := (best_completion J A hh hc hT Y W v).choose
  have h : feasible J A hh hc hT Y s := (best_completion J A hh hc hT Y W v).choose_spec.1
  exact ⟨Built.pricedPlan h ((fee_iff J A hh hc hT Y W s _).mp le_rfl)⟩

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.best_completion
#print axioms Reservations.Assembly.Discount.Cutoff.completion_exists
