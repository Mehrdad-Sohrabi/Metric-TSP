import CloudJointMateSlabTime
import CloudWallRun
import CloudWallAgendaTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Compile a physical schedule into a list of individual switching jobs.
The store contains the current multiset only. Fixed labels are recovered
once from the original core and are independent of the trajectory. -/

namespace Reservations.Paper.Cable.Mate.Post
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
open Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2250000
set_option maxRecDepth 12000
set_option quotPrecheck false


abbrev Stage := (Due.Entry × Due.PinMenu) × Rows
abbrev Pulse := ℕ → List Due.Entry → List PairRow → Rows → Stage → Rows
abbrev Frame := (((Due.Trial × List Due.Entry) × Rows) × List Due.Entry) × List PairRow

def job (f : Frame) (a : Due.Entry) : Stage :=
  let b := f.1.1.1.1
  let E := f.1.1.1.2
  ((a,Due.service b E a),slabRows b E f.1.1.2 f.1.2 f.2 a)

def tasks (f : Frame) := f.1.2.map (job f)

def play (step : Pulse) (f : Frame) : Rows :=
  (tasks f).foldl (step f.1.1.1.1.1.1.1.1 f.1.1.1.2 f.2) f.1.1.2

noncomputable section
open scoped Classical
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {h : ℝ} {i : Fin L.m} {J : Finset ℤ} {A : ∀ j, Board L j} {hh : h ∈ Set.Ioc 0 0.07204}
  {a : OldRows.Program} {Y : Forest} {es : Rows}
  {b : Due.Trial} {E agenda : List Due.Entry}
  {hc : IsMetric c} {hT : Bands.Greedy L.priorityKey T}
  {Z : ℤ → Piece (n+1) → Labels (n+1)}


local notation "ℱ" => family J A hh hc hT
local notation "ℛ" => Quotient.cartRun J A hh hT W hc Z (cart J A hh W)
local notation "σ" => Assembly.Discount.Cutoff.sequence J A hh hc hT


def Sound (step : Pulse) : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
    {h : ℝ} {J : Finset ℤ} {A : ∀ j, Board L j} {hh : h ∈ Set.Ioc 0 0.07204}
    {Y : Forest} {b : Due.Trial} {E : List Due.Entry}
    {hc : IsMetric c} {hT : Bands.Greedy L.priorityKey T}
    {Z : ℤ → Piece (n+1) → Labels (n+1)}
    {u : Due.Entry} {ord : List PairRow} {slab : Rows},
    Due.Stock J A hh E → OldRows.Good W b.1 → Due.Simulates d J h b.2 →
    Listed J A hh Y → ∀ (v : Assembly.Discount.Cutoff.Valid (family J A hh hc hT) Z),
    let R := Quotient.cartRun J A hh hT W hc Z (cart J A hh W) v
    ∀ (i : Fin R.k) {p : Fin R.m → PairRow},
      Due.Assigned J A hh hc hT u (Assembly.Discount.Cutoff.sequence J A hh hc hT i) →
      Records (R.switches.N i).toFinset slab →
      ValidRows R.plan.a R.plan.b R.plan.U p → ord = (descending R.m R.m).map p →
      ∀ cur, R.switches.Advances i cur
        (step (n+1) E ord cur ((u,Due.service b E u),slab))

attribute [local irreducible] Due.service slabRows ordinary Due.agenda finish

theorem play_spec {step : Pulse} (sound : Sound step)
    (stock : Due.Stock J A hh E) (ok : OldRows.Good W b.1)
    (sim : Due.Simulates d J h b.2) (listed : Listed J A hh Y)
    (v : Assembly.Discount.Cutoff.Valid (ℱ) Z)
    (init : Copies (ℛ v).extra.core es) :
    let G := Due.agenda b E
    let f : Frame := ((((b,E),es),G),ordinary b.1 Y)
    let out := finish b E Y G (play step f)
    ∃ S : (ℛ v).switches.Rule, Nonempty (S.switches.Printed c out.1 out.2) := by
  intro G f out
  obtain ⟨g,order,assigned⟩ := stock.agenda_spec ok sim hc hT
  obtain ⟨p,rows,eq⟩ := ordinary_spec (v:=v) ok listed
  have hit (i : Fin (ℛ v).k) (cur : Rows) :
      (ℛ v).switches.Advances i cur
        (step (n+1) E (ordinary b.1 Y) cur ((job f ∘ g) i)) := by
    have static := slabRows_spec stock ok sim listed v init order assigned rfl i
    exact sound stock ok sim listed v i (assigned i) static rows eq cur
  obtain ⟨S,F,legal,record,pcs⟩ := MultilevelSchedule.execute
    (g:=job f ∘ g) (step:=step (n+1) E (ordinary b.1 Y)) init hit
  have final : Copies (seqCur (ℛ v).extra S.step F (ℛ v).k) (play step f) := by
    have jobs : tasks f = (List.finRange (ℛ v).k).map (job f ∘ g) := by
      change (Due.agenda b E).map (job f) = _
      rw [order,List.map_map]
      rfl
    rw [play,jobs]
    change Copies _ (List.foldl (step b.1.1.1.1 E (ordinary b.1 Y)) es _)
    rw [ok.count]
    exact record
  obtain ⟨w,_⟩ := finish_spec stock ok sim listed v S ⟨g,order,assigned⟩ legal final pcs
  exact ⟨S,⟨w⟩⟩
end
end Reservations.Paper.Cable.Mate.Post
#print axioms Reservations.Paper.Cable.Mate.Post.play_spec
