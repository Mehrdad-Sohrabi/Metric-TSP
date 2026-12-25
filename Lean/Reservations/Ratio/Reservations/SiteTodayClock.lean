import Reservations.SiteTodayRepresented
/-!
# The mixed clock for ordinary steps and scheduled pieces (§11)

Removing the represented sites from the ordinary list preserves
its monotone order. Restore each piece after all strictly lower
steps and before any ordinary step at its own level. The switch
order reverses this restoration order.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Spokes.PieceBudget Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

section
variable {m : ℕ} (q : Fin m → ℤ)
def clock (u : ℤ) := (univ.filter fun j => q j < u).card

theorem clock_mono : Monotone (clock q) :=
  fun _ _ le => card_le_card fun _ h => mem_filter.mpr
    ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans_le le⟩

theorem before_clock (hq : Monotone q) (i : Fin m) (u : ℤ) :
    i.val < clock q u ↔ q i < u := by
  constructor
  · intro h
    by_contra! n
    have sub : (univ.filter fun j => q j < u) ⊆ Iio i :=
      fun j hj => mem_Iio.mpr (lt_of_not_ge fun ge =>
        (mem_filter.mp hj).2.not_ge (n.trans (hq ge)))
    exact h.not_ge ((card_le_card sub).trans_eq (Fin.card_Iio i))
  intro hi
  have sub : Iic i ⊆ univ.filter fun j => q j < u :=
    fun j hj => mem_filter.mpr ⟨mem_univ j, (hq (mem_Iic.mp hj)).trans_lt hi⟩
  exact Nat.succ_le_iff.mp ((Fin.card_Iic i).symm.trans_le (card_le_card sub))

theorem after_clock (hq : Monotone q) (i : Fin m) (u : ℤ) :
    clock q u ≤ i.val ↔ u ≤ q i := by
  simpa only [not_lt] using (before_clock q hq i u).not
end

variable {n m k : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
  (σ : Fin k ≃ (family J A hh hc hT).Index)

def others := (used J A hh)ᶜ

def original : Fin (others J A hh).card → Fin L.m :=
  (others J A hh).orderEmbOfFin rfl

omit [NeZero n] in
theorem original_strict : StrictMono (original J A hh) :=
  ((others J A hh).orderEmbOfFin rfl).strictMono

omit [NeZero n] in
theorem original_off (i) : original J A hh i ∉ used J A hh :=
  mem_compl.mp ((others J A hh).orderEmbOfFin_mem rfl i)

omit [NeZero n] in
theorem rate_order (f : Fin m → Fin L.m) (ord : StrictMono f) :
    Monotone (fun i => (L.site (f i)).level) := by
  intro i j h
  rcases h.eq_or_lt with rfl|lt
  · exact le_rfl
  exact (L.rank (ord lt)).elim le_of_lt (fun h => h.1.le)

def pieceLevel (i : Fin k) : ℤ := (σ i.rev).1.val

theorem sorted_levels (ord : IsSorted J A hh hc hT σ) :
    Antitone (fun i => (σ i).1.val) := by
  intro i j h
  rcases h.eq_or_lt with rfl|lt
  · exact le_rfl
  exact (ord lt).elim le_of_lt (fun h => h.1.le)

theorem increasing (ord : IsSorted J A hh hc hT σ) : Monotone (pieceLevel J A hh hc hT σ) :=
  fun _ _ h => sorted_levels J A hh hc hT σ ord (Fin.rev_le_rev.mpr h)

theorem repair_band (r : (family J A hh hc hT).Index) :
    d.band (repair J A hh hc hT r) = d.s r.1 := by
  have p := good J A hh hc hT r
  obtain ⟨links,lt,_⟩ := p.repair.choose_spec
  apply d.band_eq.mpr
  refine ⟨?_,lt.trans_le (window d r.1 hh).2⟩
  apply p.cell.price _ links
  exact disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.before_clock
#print axioms Reservations.Assembly.Discount.Cutoff.repair_band
