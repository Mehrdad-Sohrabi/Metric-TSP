import CloudCoverFreeChannels
import CloudCoverPaidChannels
import CloudCoverComplete
import CloudKeepVirtualTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The two lists required at one retained threshold. The first
lists edges of the virtual trees. The second lists every direction
exactly once, with its eligible head and its original opposite side. -/
namespace Reservations.Paper.DirectedLP
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Bands Grid Cover Twins
open SmallCut Flex MetricTSP
set_option maxHeartbeats 1850000
set_option maxRecDepth 8900

abbrev FeedInput := PaidInput × List ℚ × Edges

def feed (p : FeedInput) : Sides × Sides :=
  let n := p.1.1.1.1.1
  let r := p.1.1.1.1.2
  let K := p.1.1.1.2
  let free := freeEdges (n,p.2.1) p.2.2
  (paidEdges p.1 ++ free,paidChannels n r K p.1.1.2 p.1.2 ++ free)

noncomputable section
open scoped Classical
variable {n : ℕ} {c : Prices n} {x : Vec n} {d : Bands (realCost c) x} {T : Finset (Label n)}
    {hn : 0 < n} {C : ChildTrees d}
    {por : Fin (Fintype.card C.Edge + (zeroEdges (realCost c) T).card) → Label n → ℝ}
    {r : Fin n} {K : Flex.Cells} {cs : List ℚ} {es : Edges} {U : List Route}
    {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
local notation "H" => chainHeads hn (keep:=keep) (htop:=htop) (hsingle:=hsingle) C por
local notation "R" => Ret d hn keep htop hsingle
local notation "Z" => zeroEdges (realCost c) T

theorem free_row (ht : IsKruskal (-realCost c) T) (i : Dir (Fin (Z).card)) :
    members n (freeChannel T c i).1 =
        ((((H ht r) (Fin.natAdd _ i.1)).head i.2).val) ∧
    members n (freeChannel T c i).2 =
        (((H ht r) (Fin.natAdd _ i.1)).side (!i.2)) := by
  rw [chainHeads_free]
  let F := freeHeads d hn (keep:=keep) (htop:=htop) (hsingle:=hsingle) ht i.1
  have side (b : Bool) : F.side b = {pointOf T c i.1 b} := by
    obtain ⟨l,r⟩ := freeHeads_spec d hn (keep:=keep) (htop:=htop) (hsingle:=hsingle) ht i.1
    cases b
    · exact l
    exact r
  have sub := F.inside i.2
  rw [side] at sub
  obtain ⟨x,hx⟩ := (R).ne _ (F.head i.2).property
  have eq : x = pointOf T c i.1 i.2 := mem_singleton.mp (sub hx)
  have fld : (F.head i.2).val = {pointOf T c i.1 i.2} :=
    Subset.antisymm sub (singleton_subset_iff.mpr (eq ▸ hx))
  exact ⟨(Flex.singleton_city _).trans fld.symm,(Flex.singleton_city _).trans (side _).symm⟩

theorem feed_spec (ht : IsKruskal (-realCost c) T) (h : Represents es T.val)
    (hk : ListsFamily R K) (hu : Routed hn C por r U)
    (hc : edgeVec n cs = realCost c) (tie : FirstMinimum d) :
    let q := feed (((((n,r.val),K),cs),U),table c,es)
    ListsHeads (H ht r) q.1 ∧ ∃ a, Channels (H ht r) q.2 a := by
  refine ⟨append_heads (paidEdges_spec ht hk hu hc tie)
    (free_edges_listed hn (htop:=htop) (hsingle:=hsingle) C por ht r h),?_⟩
  obtain ⟨f,hf,valid⟩ := paid_list ht hk hu hc tie
  obtain ⟨a,ha⟩ := (join_list hf (free_list h ht)).number ([],[])
  refine ⟨a,?_⟩
  change Channels (H ht r) (paidChannels n r.val K cs U ++ freeEdges (input c) es) a
  intro i
  dsimp only
  rw [ha]
  rcases i with ⟨i,b⟩
  cases i using Fin.addCases with
  | left j =>
    rw [joinRows]
    simp only [Fin.addCases_left]
    exact valid (j,b)
  | right j =>
    rw [joinRows]
    simp only [Fin.addCases_right]
    exact free_row ht (j,b)

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.feed_spec
