import CloudCoverChannels
import Reservations.ChainHeads
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The geometric enumeration never loses an eligible label. At a
paid adjacency all labels between its original children are allowed.
At a free adjacency those two sides are singletons. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset TSPGap Laminar RecursiveTSP Purchase Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 1850000
set_option maxRecDepth 8600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
    (hn : 0 < n) (C : ChildTrees d)
    (por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ)
    (ht : IsKruskal (-c) T) (r : Fin n)
    {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
local notation "H" => chainHeads hn (keep:=keep) (htop:=htop) (hsingle:=hsingle) C por ht r
local notation "Z" => zeroEdges c T

theorem complete_labels : CompleteLabels H (fullLabels d C (T:=T)) := by
  intro i b u v hu hv
  have hu' := (H i).inside b hu
  cases i using Fin.addCases with
  | left j =>
    rw [chainHeads_paid,chainPaid_side] at hu' hv
    rw [fullLabels,Fin.addCases_left,Adjacency.labels,mem_betweenEdges_pair]
    cases b
    · exact Or.inl ⟨hu',hv⟩
    exact Or.inr ⟨hv,hu'⟩
  | right k =>
    rw [chainHeads_free] at hu' hv
    rw [fullLabels,Fin.addCases_right,mem_singleton]
    obtain ⟨l,r⟩ := freeHeads_spec d hn (keep:=keep) (htop:=htop) (hsingle:=hsingle) ht k
    cases b
    · rw [l,mem_singleton] at hu'
      rw [Bool.not_false,r,mem_singleton] at hv
      rw [hu',hv]
      exact Quot.out_eq _
    rw [r,mem_singleton] at hu'
    rw [Bool.not_true,l,mem_singleton] at hv
    rw [hu',hv,Sym2.eq_swap]
    exact Quot.out_eq _

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.complete_labels
