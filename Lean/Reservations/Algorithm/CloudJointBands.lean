import CloudJointOmissions
import Reservations.CloudKruskalOmit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Assembling all cable omissions

One input per level with an active site suffices. The algorithm does
not iterate through a range of level numbers. Missing levels between
successive active levels incur no cost. -/
namespace Reservations.Paper.Cable

def collect (B : List Band) : Rows := B.flatMap omissions

noncomputable section
open Finset Classical TSPGap RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Bands.Schedules.Realized Bands.Schedules.Realized.CableOrder
set_option maxHeartbeats 1400000
set_option maxRecDepth 8100

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} (W : Realized L T)
  {A : Finset (Fin L.m)} {ext : Fin L.m → Label n}
  {h : ℝ} {prior : ℤ → Fin L.m → Labels n} {B : List Band}

structure Presents (L : d.Schedules hx) (T : Labels n) (A : Finset (Fin L.m))
    (ext : Fin L.m → Label n) (h : ℝ) (prior : ℤ → Fin L.m → Labels n)
    (j : ℤ) (D : Band) : Prop where
  cards : Ledger Fin.val (subsetAt L A j) ext (prior j) D.2.2
  size : D.1.1.length = n
  tree : Records (T ∩ L.lowPrefix (d.s (j+1))) D.1.2
  base : Records (T ∩ L.lowPrefix (ceiling d j h)) D.2.1

variable (hT : Bands.Greedy L.priorityKey T) (hh : h ∈ Set.Ioc 0 0.07204)
    (valid : L.CablesValid A ext) (order : CableOrder L T A ext h prior)
include hT hh valid order

theorem collect_spec (spec : ∀ D ∈ B, ∃ j, Presents L T A ext h prior j D)
    (all : ∀ i ∈ A, ∃ D ∈ B, Presents L T A ext h prior (L.site i).level D) :
    Records (W.omit A ext h prior) (collect B) := by
  intro u v
  have correct (D) (j : ℤ) (r : Presents L T A ext h prior j D) :
      (u.val,v.val) ∈ omissions D ↔
        s(u,v) ∈ W.omit A ext h prior ∧ d.band s(u,v) = d.s j := by
    rw [←mem_filter (p:=fun e => d.band e = d.s j),W.omit_at hT hh valid order]
    exact omissions_spec r.cards r.size r.tree r.base
      (local_order hT hh valid order j).labels u v
  constructor
  · intro mem
    obtain ⟨D,hd,hit⟩ := List.mem_flatMap.mp mem
    obtain ⟨j,r⟩ := spec D hd
    exact ((correct D j r).mp hit).1
  intro he
  obtain ⟨_,j,lev,hit⟩ := mem_filter.mp he
  have nz : (subsetAt L A j).Nonempty := by
    by_contra contra
    have eq := Finset.not_nonempty_iff_eq_empty.mp contra
    have count := (local_order hT hh valid order j).scan_exchange.2.1
    unfold localDrop at hit
    rw [eq] at hit count
    simp [Paths.Graphic.rank] at count
    exact (Finset.ne_empty_of_mem hit) (Finset.card_eq_zero.mp (by exact_mod_cast count.symm))
  obtain ⟨i,hi⟩ := nz
  obtain ⟨ha,eq⟩ := mem_filter.mp hi
  obtain ⟨D,hd,r⟩ := all i ha
  rw [eq] at r
  exact List.mem_flatMap.mpr ⟨D,hd,(correct D j r).mpr ⟨he,lev⟩⟩

end
end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.collect_spec
