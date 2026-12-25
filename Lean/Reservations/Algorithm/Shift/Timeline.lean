import Shift.ScheduleTime

/-!
# The machine for all regions

A record contains the lower threshold, the upper region, its children,
the final live set and the full history of chosen triples. The represented
family of local schedules has the type used by the proof of pair removal.
-/
namespace Reservations.ShiftMachine
open MetricTSP Turing Turing.MultiTapeTM

abbrev Layout := List (Block × State)
abbrev layoutEnc := encList (encPair blockEnc stateEnc)
abbrev layoutInput := encPair suppliedEncoding encRat

def scheduleBlock (p : Raw) (b : Block) :=
  (b,schedule ((p.1,Column.mu*b.1),p.2) b.2.2)

def schedules (p : Raw) (s : ℚ) : Layout :=
  (regions (p.1,s)).map (scheduleBlock p)

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encRat encNat encList encPair Column.mu schedule regions

theorem scheduleBlock_poly :
    ComputableInPolyTime (fun p : Raw × Block => scheduleBlock p.1 p.2)
      (encPair suppliedEncoding blockEnc) (encPair blockEnc stateEnc) := by
  have hp := fst suppliedEncoding blockEnc
  have hb := snd suppliedEncoding blockEnc
  have hq := hp.fst'.prod (rat_mul' (const Column.mu) hb.fst')
  exact hb.prod (schedule_poly.comp ((hq.prod hp.snd').prod hb.snd'.snd'))

theorem schedules_poly :
    ComputableInPolyTime (fun p : Raw × ℚ => schedules p.1 p.2) layoutInput layoutEnc := by
  have hp := fst suppliedEncoding encRat
  have hb := regions_poly.comp (hp.fst'.prod (snd suppliedEncoding encRat))
  exact mapWith scheduleBlock_poly hp hb

end

variable {n : ℕ} {c : Prices n} {xs : List ℚ}
  {d : Bands (realCost c) (edgeVec n xs)} {s : ℚ}

lemma block_spec (hn : 0 < n) (hc : Metric c) (hl : xs.length = (edgePairs n).length)
    (hx : IsHeldKarpFeasible (edgeVec n xs))
    {b : Block} {R : Bands.Region d} (hb : Describes b R) :
    Realizes (scheduleBlock (input c,xs) b).2 R := by
  have hq : Ready (input c,Column.mu*b.1) R := ⟨⟨hc,rfl,upper_eq hb.price⟩,hn,hl,hx⟩
  exact schedule_spec hq hb.nodes hb.child

def HasSchedules (data : Layout) (d : Bands (realCost c) (edgeVec n xs))
    (hx : IsHeldKarpFeasible (edgeVec n xs)) : Prop :=
  (∀ row ∈ data, ∃ R : Bands.Region d, Describes row.1 R ∧ Realizes row.2 R) ∧
  ∃ P : Bands.Schedules d (Near.feasible_gap hx), ∀ R : Bands.Region d,
    (P.localPlan R).Full ∧ ∃ row ∈ data, Describes row.1 R ∧
      family n row.2.1 = (P.localPlan R).final ∧ recordSet n row.2.2 = (P.localPlan R).steps

theorem schedules_spec (hn : 0 < n) (hc : Metric c) (hl : xs.length = (edgePairs n).length)
    (hx : IsHeldKarpFeasible (edgeVec n xs)) (hs : (s:ℝ) = d.u) :
    HasSchedules (schedules (input c,xs) s) d hx := by
  constructor
  · intro row hrow
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hrow
    obtain ⟨R,hR⟩ := region_sound hc hs hb
    exact ⟨R,hR,block_spec hn hc hl hx hR⟩
  · have h (R : Bands.Region d) : ∃ p : Bands.Region.Schedule R R.children,
        p.Full ∧ ∃ row ∈ schedules (input c,xs) s, Describes row.1 R ∧
          family n row.2.1 = p.final ∧ recordSet n row.2.2 = p.steps := by
      obtain ⟨b,hb,hR⟩ := region_complete hc hs R
      obtain ⟨p,hp,hfin,hsteps⟩ := block_spec hn hc hl hx hR
      exact ⟨p,hp,_,List.mem_map.mpr ⟨b,hb,rfl⟩,hR,hfin,hsteps⟩
    exact ⟨⟨fun R => (h R).choose⟩,fun R => (h R).choose_spec⟩

theorem schedules_machine :
    Machine layoutInput layoutEnc (fun p => schedules p.1 p.2) ∧
    ∀ {k : ℕ}, 0 < k → ∀ b : Prices k, Metric b → ∀ ys : List ℚ,
      ys.length = (edgePairs k).length → ∀ hx : IsHeldKarpFeasible (edgeVec k ys),
      ∀ g : Bands (realCost b) (edgeVec k ys), ∀ a : ℚ, (a:ℝ) = g.u →
        HasSchedules (schedules (input b,ys) a) g hx :=
  ⟨compile schedules_poly,fun hn _ hc _ hl hx _ _ hs => schedules_spec hn hc hl hx hs⟩

end Reservations.ShiftMachine
