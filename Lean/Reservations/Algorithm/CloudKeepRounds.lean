import PaperChoices
import PaperAdmissible
import CloudKeepEngine
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Global rounds for the retention agenda

A step reads fixed data, the current list of retained cells, and one cell
queried in the original hierarchy. Decisions use a shared snapshot.
The state is always a sublist of the original rows. After one round per
city, all ancestors have settled, even for nonmonotone local tests. -/
namespace Reservations.Paper.Keep
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine Laminar
set_option maxHeartbeats 2400000

abbrev Test (α : Type) := ((α × Probe) × Node) → Bool
abbrev Tick (α : Type) := (α × SweepRoot) × ℚ
abbrev ctxEnc {α : Type} (e : α ↪ List Bool) := encPair e sweepRootEnc
abbrev testEnc {α : Type} (e : α ↪ List Bool) :=
  encPair (encPair e probeEnc) natEncoding
abbrev tickEnc {α : Type} (e : α ↪ List Bool) := encPair (ctxEnc e) encRat
abbrev passEnc {α : Type} (e : α ↪ List Bool) := encPair (tickEnc e) toursEncoding
variable {α : Type} (test : Test α)

def guard (p : Tick α) (K : Nodes) (D : Node) : Bool :=
  !(D.contains p.1.2.2) && test ((p.1.1,p.1.2,K),D)

def next (p : Tick α) (K : Nodes) : Nodes :=
  let a := p.1.2
  cellRound (cellRows a.1.1) (useCell (a.1.1.1,a.1.2) a.2 p.2) (guard test p) K

def kept (p : Tick α) : Nodes :=
  let a := p.1.2
  (next test p)^[Prim.cities (normalize a.1.1.1)] (initial a p.2)

def complete (p : α × SweepRoot) : Agenda :=
  (sweep p.2.1).map fun m => (m,kept test (p,m))

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encRat encNat encList encPair cellRows marker sweep useCell
variable {test} {e : α ↪ List Bool}

theorem complete_poly (ht : ComputableInPolyTime test (testEnc e) encBool) :
    ComputableInPolyTime (complete test) (ctxEnc e) agendaEnc := by
  have level := snd e sweepRootEnc
  have count := Prim.cities_poly.comp (normalize_poly.comp level.fst'.fst'.fst')
  have rows := cellRows_poly.comp level.fst'.fst'
  have times := sweep_poly.comp level.fst'
  have p := fst (tickEnc e) natEncoding
  have d := snd (tickEnc e) natEncoding
  have a := p.fst'.snd'
  have raw := a.fst'.fst'.fst'.prod a.fst'.snd'
  have early := useCell_poly.comp ((raw.prod (a.snd'.prod p.snd')).prod d)
  have q := fst (encPair (ctxEnc e) toursEncoding) natEncoding
  have v := snd (encPair (ctxEnc e) toursEncoding) natEncoding
  have on := ht.comp ((q.fst'.fst'.prod (q.fst'.snd'.prod q.snd')).prod v)
  have off := bool_not.comp (contains v q.fst'.snd'.snd')
  exact Engine.collect_poly _ _ _ _ _ count rows early (bool_and' off on) times

theorem complete_machine (ht : ComputableInPolyTime test (testEnc e) encBool) :
    Machine (ctxEnc e) agendaEnc (complete test) := compile (complete_poly ht)

end

open Finset TSPGap
variable {n : ℕ} {c : Prices n} {xs : List ℚ} {s : ℚ}
  {d : Bands (realCost c) (edgeVec n xs)} {r : Fin n}
  {R : RetRule n} {m : ℚ} {z : ℝ} {data : α}

theorem reader (n : ℕ) : ReadsCells (readFamily n) (decode n) := read_iff

theorem pool_iff (hn : 0 < n) (hc : Metric c) (hs : (s:ℝ) = d.u) (D : Finset (Fin n)) :
    D ∈ readFamily n (cellRows (input c,s)) ↔ D ∈ (ofBands d hn).sets := by
  rw [read_iff]
  constructor
  · rintro (rfl|⟨v,rfl⟩|⟨row,hrow,rfl⟩)
    · exact (ofBands d hn).top
    · exact (ofBands d hn).single v
    by_cases top : decode n row = univ
    · rw [top];exact (ofBands d hn).top
    exact (mem_ofBands d hn).mpr (.inl (Bands.node_level (no_extra_cells hc hs hrow) top))
  intro h
  by_cases top : D = univ
  · exact .inl top
  rcases (mem_ofBands d hn).mp h with ⟨i,hi⟩|h|h
  · exact .inr (.inr (all_cells hc hs (cell_is_node hc hi) top))
  · exact .inl h
  exact .inr (.inl h)

/-- The interface for the special-wall calculation. No threshold or
initial-retention test needs to be supplied by the caller. -/
def Evaluates (hn : 0 < n) (d : Bands (realCost c) (edgeVec n xs)) (s : ℚ)
    (r : Fin n) (R : RetRule n) (data : α) :=
  ∀ K, readFamily n K ⊆ (ofBands d hn).sets →
    ∀ D ∈ cellRows (input c,s), r ∉ decode n D →
      (test ((data,(((input c,s),xs),r.val),K),D) = true ↔
        R (fun E => E ∈ readFamily n K) (decode n D))

theorem kept_correct (hn : 0 < n) (hc : Metric c) (hs : (s:ℝ) = d.u)
    (initial_eq : ∀ D, D ∈ readFamily n (initial (((input c,s),xs),r.val) m) ↔
      D ∈ (ofBands d hn).sets ∧ initKeep (edgeVec n xs) r (Retention.eta z) D)
    (localRule : R.Local) (within : R.Within (ofBands d hn).sets)
    (valid : Evaluates test hn d s r R data) (D : Finset (Fin n)) :
    D ∈ readFamily n (kept test ((data,(((input c,s),xs),r.val)),m)) ↔
      D ∈ (ofBands d hn).sets ∧ procKeep (edgeVec n xs) r R z D := by
  simp only [kept,normalize_input,Prim.cities_correct]
  let a := (((input c,s),xs),r.val)
  refine (reader n).rounds (cellRows (input c,s)) (useCell (input c,xs) r.val m)
    (guard test ((data,a),m)) (pool_iff hn hc hs) (ofBands d hn).ne initial_eq
    localRule within ?_ D
  intro K hk row hrow _
  simp only [guard,a,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    List.contains_iff_mem,← mem_decode (n:=n) (v:=r)]
  exact and_congr_right fun off => valid K hk row hrow off

/-- Every real retention threshold has its complete final retained
family represented in the output of the same finite computation. -/
theorem complete_covers (hn : 0 < n) (hc : Metric c) (hs : (s:ℝ) = d.u)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs))
    (localRule : R.Local) (within : R.Within (ofBands d hn).sets)
    (valid : Evaluates test hn d s r R data) (hz : z ∈ Set.Ico (0:ℝ) 1) :
    ∃ row ∈ complete test (data,(((input c,s),xs),r.val)),
      (row.1:ℝ) ∈ Set.Ioo (0:ℝ) 1 ∧ ∀ D, D ∈ readFamily n row.2 ↔
        D ∈ (ofBands d hn).sets ∧ procKeep (edgeVec n xs) r R z D := by
  obtain ⟨row,mem,inside,init⟩ := agenda_covers hn hc hl hx hs r hz
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
  exact ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,inside,
    kept_correct test hn hc hs init localRule within valid⟩

end Reservations.Paper.Keep
#print axioms Reservations.Paper.Keep.complete_covers
#print axioms Reservations.Paper.Keep.complete_machine
