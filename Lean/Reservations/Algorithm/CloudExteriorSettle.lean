import Deterministic.Costs
import CloudExteriorScript
import Reservations.Two
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Uniform pricing for the edited graphs. The exact list of reserved
rows and allowed labels is read by the same ranked repair algorithm
as for the proposal branch. -/
noncomputable section
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Paper.Cable RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 1270000
set_option maxRecDepth 8700

abbrev Demand := List Pair × List Source
def charge (n : ℕ) (book : List Pair) (rows : List ActionRow) : Demand :=
  (revised book rows,submitAll (n+1) rows)

variable {n : ℕ} {x c : Vec (n+1)} {d : Reservations.Prices (n+1)} {pay : Demand → List ℕ}

def Pays (d : Reservations.Prices (n+1)) (x : Vec (n+1)) (pay : Demand → List ℕ) : Prop :=
  ∀ {F : RecursiveTSP.Pricing.Edges (n+1)} {D : Finset (Shore (n+1))} {p : Shore (n+1) → Label (n+1)}
    {U : Shore (n+1) → Shore (n+1)} {es : List Pair} {rows : List Source},
    Copies F es → Instructions D p U (allowed U fun P => outer P (U P)) rows →
    Ready F D id U p →
    ∃ ht : MetricTSP.IsTour (n+1) (pay (es,rows)), cycleCost d ht ≤
      cost (realCost d) (F + copies D p) + lpCost (realCost d) x / 2 -
        ∑ P ∈ D, realCost d (p P) * (1 - pairSum x (U P) Pᶜ)

variable {S : Finset (Shore (n+1))} {U : Shore (n+1) → Shore (n+1)}
    {T : Sample n} {i j : RootLabel n} {book : List Pair} {m : Shore (n+1) → Move (n+1)}
    {f : Shore (n+1) → ActionRow} {A : List ActionRow}
local notation "G" => sampled T i j

theorem settle (hd : Pays d x pay) (costs : c = realCost d)
    (data : Ordered G book) (conn : (RecursiveTSP.Pricing.support G).Connected)
    (loop : ∀ e ∈ G, ¬e.IsDiag)
    (listing : Paint.Lists S f A) (wire : ∀ P ∈ S, RendersMove (f P) P (U P) (m P))
    (off : ∀ P ∈ S, j.val ∉ internalEdges P)
    (h : Hierarchy S id U) (hs : ∀ P ∈ S, (m P).Sound G P (U P))
    (protect : Shielded S id m)
    (odd : ∀ P ∈ S, (m P).hold → Odd (Exchange.count (result G S m) (outer P (U P)))) :
    ∃ ht : MetricTSP.IsTour (n+1) (pay (charge n book A)),
      cycleCost d ht ≤ cost c G + lpCost c x / 2 - ∑ P ∈ S, (m P).gain c x P (U P) := by
  have old := revised_spec (P:=id) listing wire data h hs off
  have orders := submitted (P:=id) listing wire
  have ready := assembled_ready h hs protect odd conn loop
  obtain ⟨tour,le⟩ := hd old.copies orders ready
  rw [←costs] at le
  have eq : cost c (result G S m + copies (tagged S m) (fun i => (m i).edge)) =
      cost c (G - ∑ i ∈ S, (m i).del) + ∑ i ∈ S, cost c ((m i).add + (m i).held) := by
    unfold result edited
    rw [add_assoc,← held_sum,cost_add,← cost_sum,sum_add_distrib]
  have past := congrArg (cost c) (Multiset.sub_add_cancel (del_le h hs))
  rw [cost_add,cost_sum] at past
  rw [eq,tagged,sum_filter] at le
  refine ⟨tour,le.trans ?_⟩
  simp only [Move.gain,sum_add_distrib,sum_sub_distrib]
  linarith only [past]

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.settle
