import CloudJointResult
import Reservations.CloudJointTimed
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Marker comparisons as a single static parity pass

A connector record carries, in addition to the three candidate labels,
the displaced edge that must be returned to the forest exactly when
the connector is turned off. The ordinary pair rows never change. -/
namespace Reservations.Paper.Cable.MarkerPass

abbrev Record := Entry × Flex.Index
abbrev Program := Ordinary × List Record

def stub (r : Record) : Entry :=
  (r.1.1,(r.2,r.1.2.1.2),r.1.2.2)

def returned (b : Program) (s : History) : Rows :=
  ((b.2.map stub).filter (fun z => !(live s z))).map (·.2.1.1)

def build (q : Program × History) : Routine :=
  ((q.1.1.1 ++ returned q.1 q.2,q.1.1.2),q.1.2.map Prod.fst)

def run := result (fun b : Program => b.2.length) build

noncomputable section
open Finset TSPGap RecursiveTSP.Pricing Incidence Incidence.Plan
open Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 1050000
set_option maxRecDepth 8500
variable {n M m k : ℕ} {P : Plan n M} {D : SiteData P m k}
  {pos rk : (Fin k → Action) → Fin k → ℕ}
  {b : Program} {s : History}

structure Inputs (D : SiteData P m k) (b : Program) : Prop where
  base : Copies D.base b.1.1
  ordinary : ∃ p, ValidRows (fun j => P.a (D.ord j)) (fun j => P.b (D.ord j))
      (fun j => P.U (D.ord j)) p ∧ b.1.2 = (descending m m).map p
  rows : ∃ p : Fin k → Record, Prepared D.pair D.fixedOf
    (fun j => P.U (D.site j)) (fun j => P.W (D.site j)) (fun j => (p j).1) ∧
      (∀ j, Names (D.e j) (p j).2) ∧ b.2 = (List.finRange k).map p

namespace Inputs
variable (h : Inputs D b)
include h

theorem count : b.2.length = k := by
  obtain ⟨_,_,_,eq⟩ := h.rows
  rw [eq,List.length_map,List.length_finRange]

theorem labels : ∃ p, Prepared D.pair D.fixedOf
    (fun j => P.U (D.site j)) (fun j => P.W (D.site j)) p ∧
      b.2.map Prod.fst = (List.finRange k).map p := by
  obtain ⟨r,ok,_,eq⟩ := h.rows
  exact ⟨_,ok,by rw [eq,List.map_map]; rfl⟩

theorem start (s : History) :
    Copies (D.start (read k s)) (b.1.1 ++ returned b s) := by
  obtain ⟨p,ok,edge,eq⟩ := h.rows
  have list : b.2.map stub = (List.finRange k).map (fun j => stub (p j)) := by
    rw [eq,List.map_map]
    rfl
  have yes (i : Fin k) : (!live s (stub (p i))) = true ↔ i ∈ (activeOf (read k s))ᶜ := by
    change (!live s (p i).1) = true ↔ _
    rw [Bool.not_eq_true',←Bool.not_eq_true,ok.live_iff s,mem_compl]
  have same : ∑ l, D.offE l (read k s l) = copies (activeOf (read k s))ᶜ D.e := by
    have replace : (activeOf (read k s))ᶜ = univ.filter (fun i => i ∉ activeOf (read k s)) := by ext i; simp
    rw [SiteData.copies_eq_sum,replace,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp only [activeOf,mem_filter,mem_univ,true_and]
    cases e : read k s i <;> simp [SiteData.offE]
  rw [SiteData.start,same]
  exact h.base.append (copies_filter list (fun z => !(live s z)) (·.2.1.1) yes edge)

theorem core (s : History) :
    Copies (D.core (read k s)) (initEdges s (build (b,s))) := by
  obtain ⟨p,ok,list⟩ := h.labels
  have fixedList : Copies (copies univ (fun j => D.fixedOf j (read k s j)))
      ((b.2.map Prod.fst).map (fixed s)) := by
    rw [list]
    exact copies_map (List.finRange _) _ (ok.fixed_ok s)
  have pairs := copies_filter list (live s) (·.2.1.1) (ok.live_iff s) ok.cable
  exact ((h.start s).append fixedList).append pairs

variable (V : SiteValidTimed D pos rk)

theorem kept (s : History) :
    Copies (copies univ (V.family.KC (read k s))) (replay (initEdges s (build (b,s)), (build (b,s)).1.2)) := by
  obtain ⟨p,ok,list⟩ := h.ordinary
  exact replay_spec (D:=(prepare (build (b,s)) s).1) (h.core s) ok list

theorem bitTally (s : History) (i : Fin k) (size : s.length = i.val)
    {X : Finset (Fin n)} {Y : City} (side : Side X Y) :
    odd Y (probeEdges s (build (b,s)) ++ replay (initEdges s (build (b,s)), (build (b,s)).1.2)) =
      !decide (Even (crossings X (V.family.outside (read k s) i) +
        V.family.earlierCount (read k s) i X)) := by
  obtain ⟨p,ok,list⟩ := h.labels
  let a := read k s
  have keep : ∀ j, skipped s (p j) = true ↔ j ∈ univ.erase i := by
    intro j
    simp [skipped,ok.number j,size,Fin.ext_iff]
  have advance : ∀ j, advancing s (p j) = true ↔ j ∈ (activeOf a).filter (· < i) := by
    intro j
    simp only [advancing,Bool.and_eq_true,ok.live_iff s,ok.number j,size,
      decide_eq_true_eq,mem_filter,Fin.lt_def,a]
  have fixedList := copies_filter list (skipped s) (fixed s) keep (ok.fixed_ok s)
  have pair := copies_filter list (advancing s) (·.2.1.1) advance ok.cable
  have prior := ((h.start s).append fixedList).append pair
  have eq := (prior.append (h.kept V s)).odd_eq side
  have count : crossings X (copies ((activeOf a).filter (· < i)) D.pair) =
      V.family.earlierCount a i X := by
    rw [crossings_copies,←sum_filter,activeOf,filter_filter,filter_filter,
      FamilyR.earlierCount]
    have eqSet : (univ.filter fun j : Fin k => a j = .on ∧ j < i ∧
        D.pair j ∈ cutEdges X) =
        (univ.filter fun j : Fin k => j < i ∧ a j = .on ∧
          V.family.pairOf j ∈ cutEdges X) := by
      ext j
      simp only [mem_filter,mem_univ,true_and]
      change (a j = .on ∧ j < i ∧ D.pair j ∈ cutEdges X) ↔
        (j < i ∧ a j = .on ∧ D.pair j ∈ cutEdges X)
      tauto
    rw [eqSet]
    simp
  rw [crossings_add',crossings_add',count,Nat.add_right_comm,←crossings_add'] at eq
  exact eq

theorem probe (s : History) (i : Fin k) (size : s.length = i.val) :
    decode (check (prepare (build (b,s)) s)) = V.family.visible (read k s) i := by
  obtain ⟨p,ok,list⟩ := h.labels
  have side : ((build (b,s)).2.map (·.2.2)).getD s.length ([],[]) = (p i).2.2 :=
    entry_sides list i size
  simp only [check,prepare,side,h.bitTally V s i size (ok.left i),h.bitTally V s i size (ok.right i)]
  exact flags_eq .. 

end Inputs
end
end Reservations.Paper.Cable.MarkerPass
#print axioms Reservations.Paper.Cable.MarkerPass.Inputs.probe
