import CloudJointBoard
import CloudJointNetwork
import CloudJointDistrictSpec
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Reading the same active set for bands and quotient graphs -/
noncomputable section
namespace Reservations.Paper.Cable.Board
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Bands.Schedules.Realized Bands.Schedules.Realized.CableOrder
open Assembly.Discount.Cutoff Incidence Incidence.Plan Attachments Attachments.Connectors

set_option maxHeartbeats 700000
set_option maxRecDepth 7900
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {B : Batch W} {full : ∀ R, (L.localPlan R).Full}
  {code : ℤ ↪ ℕ} {w : Fin B.sites.card → Wire} {ws : Wires} {s : History}

structure Wiring (B : Batch W) (full : ∀ R, (L.localPlan R).Full) (code : ℤ ↪ ℕ)
    (w : Fin B.sites.card → Wire) (ws : Wires) : Prop where
  all : ws = (List.finRange B.sites.card).map w
  number : ∀ j, (w j).1.1.1 = j.val
  rank : ∀ j, (w j).2.1 = (B.pick j).val
  level : ∀ j, (w j).2.2.1 = code (L.site (B.pick j)).level
  arc : ∀ j, Records {B.ext full (B.pick j)} (w j).2.2.2

variable (wire : Wiring B full code w ws)
include wire

theorem Wiring.active_mem (s : History) (j : Fin B.sites.card) :
    enabled s (w j) = true ↔ j ∈ activeOf (read B.sites.card s) := by
  rw [activeOf,mem_filter]
  simp only [mem_univ,true_and,enabled,live,atEntry,wire.number,read,decode]
  cases s.reverse.getD j.val (false,false) with
  | mk l r => cases l <;> cases r <;> decide

theorem Wiring.mem {u : Wire} :
    u ∈ ws.filter (enabled s) ↔ ∃ j ∈ activeOf (read B.sites.card s), w j = u := by
  rw [wire.all,List.mem_filter,List.mem_map]
  constructor
  · rintro ⟨⟨j,_,rfl⟩,good⟩
    exact ⟨j,(wire.active_mem s j).mp good,rfl⟩
  rintro ⟨j,hj,rfl⟩
  exact ⟨⟨j,by simp,rfl⟩,(wire.active_mem s j).mpr hj⟩

theorem Wiring.same (j : Fin B.sites.card) (t : ℤ) :
    Board.same (code t) (w j) = true ↔ (L.site (B.pick j)).level = t := by
  simp [Board.same,wire.level]

theorem Wiring.strip (s : History) (t : ℤ) (r : Strip)
    (key : r.1 = code t)
    (tree : Records (T ∩ L.lowPrefix (d.s (t+1))) r.2.1.2) :
    Ledger Fin.val (subsetAt L (B.active (read B.sites.card s)) t) (B.ext full)
      (fun _ => T ∩ L.lowPrefix (d.s (t+1))) (band (ws.filter (enabled s)) r).2.2 := by
  refine ⟨?_,?_,fun _ _ h => h⟩
  · intro q hq
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
    obtain ⟨mem,level⟩ := List.mem_filter.mp hu
    obtain ⟨j,hj,rfl⟩ := wire.mem.mp mem
    rw [key,wire.same] at level
    exact ⟨B.pick j,mem_filter.mpr ⟨mem_image_of_mem B.pick hj,level⟩,
      wire.rank j,wire.arc j,tree⟩
  intro i hi
  obtain ⟨mem,level⟩ := mem_filter.mp hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp mem
  have hit : Board.same r.1 (w j) = true := by rw [key,wire.same];exact level
  have yes := wire.mem (s:=s) |>.mpr ⟨j,hj,rfl⟩
  exact ⟨place r (w j),List.mem_map.mpr ⟨w j,List.mem_filter.mpr ⟨yes,hit⟩,rfl⟩,
    wire.rank j,wire.arc j,tree⟩

theorem Wiring.later {r : Item} {i : Fin L.m}
    (rank : r.1.1 = i.val) (level : r.1.2 = code (L.site i).level)
    (j : Fin B.sites.card) :
    Board.later r (w j) = true ↔
      (L.site (B.pick j)).level = (L.site i).level ∧ i < B.pick j := by
  rw [Board.later,Bool.and_eq_true,level,rank,wire.same,wire.rank,decide_eq_true_eq]
  rfl

theorem Wiring.prefix (s : History) {r : Item} {i : Fin L.m}
    (rank : r.1.1 = i.val) (level : r.1.2 = code (L.site i).level)
    (pre : Records (L.pre i) r.2.2.2.2) :
    Records (groupedPrefix L (B.active (read B.sites.card s)) (B.ext full) i)
      (query (ws.filter (enabled s)) r).2.2 := by
  refine pre.append ?_
  intro u v
  constructor
  · intro present
    obtain ⟨z,hz,edge⟩ := List.mem_flatMap.mp present
    obtain ⟨hit,ok⟩ := List.mem_filter.mp hz
    obtain ⟨j,hj,rfl⟩ := wire.mem.mp hit
    obtain ⟨sameLevel,before⟩ := (wire.later rank level j).mp ok
    exact mem_image.mpr ⟨B.pick j,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_image_of_mem B.pick hj,before⟩,sameLevel⟩,
      (mem_singleton.mp ((wire.arc j u v).mp edge)).symm⟩
  intro present
  obtain ⟨k,hk,edge⟩ := mem_image.mp present
  obtain ⟨hk,sameLevel⟩ := mem_filter.mp hk
  obtain ⟨hit,before⟩ := mem_filter.mp hk
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hit
  exact List.mem_flatMap.mpr ⟨w j,List.mem_filter.mpr
    ⟨wire.mem.mpr ⟨j,hj,rfl⟩,(wire.later rank level j).mpr ⟨sameLevel,before⟩⟩,
    (wire.arc j u v).mpr (mem_singleton.mpr edge.symm)⟩

end Reservations.Paper.Cable.Board
#print axioms Reservations.Paper.Cable.Board.Wiring.strip
#print axioms Reservations.Paper.Cable.Board.Wiring.prefix
