import CloudCoverBack
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Reading the geometric endpoint of each reverse channel at the
same index as its original channel. -/
namespace Reservations.Paper.DirectedLP
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Bands Grid Cover Twins
open SmallCut Flex MetricTSP
set_option maxHeartbeats 1850000
set_option maxRecDepth 8900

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


local notation "P" => ((((n,r.val),K),cs),U)
local notation "Q" => (((((n,r.val),K),cs),U),table c,es)

theorem read_reverse (ht : IsKruskal (-realCost c) T)
    (hk : ListsFamily R K) (hu : Routed hn C por r U)
    (hc : edgeVec n cs = realCost c) (tie : FirstMinimum d)
    {q : Route} {i : Rows C} (hq : RouteFor hn C por r i q) :
    members n (reverseChannel P q) = (((H ht r) (Fin.castAdd _ i.1)).head (!i.2)).val := by
  obtain ⟨I,f,_,ha,rfl,hf⟩ := hu
  let A := I.map f
  let p : PaidInput := ((((n,r.val),K),cs),A)
  let j : Rows C := (i.1,!i.2)
  have hj : f j ∈ A := List.mem_map.mpr ⟨j,List.mem_toFinset.mp
      (by rw [ha];exact mem_univ j),rfl⟩
  have mem : (locateHead p.1 q,locateHead p.1 (f j)) ∈ paidRow p q :=
    List.mem_map.mpr ⟨f j,List.mem_filter.mpr ⟨hj,(reversed_iff hq (hf j)).mpr rfl⟩,rfl⟩
  have first : (paidRow p q).getD 0 ([],[]) ∈ paidRow p q := by
    cases e : paidRow p q with
    | nil => simp [e] at mem
    | cons v _ => simp
  obtain ⟨q',hm,he⟩ := List.mem_map.mp first
  obtain ⟨hmem,hrev⟩ := List.mem_filter.mp hm
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hmem
  have eq := (reversed_iff hq (hf k)).mp hrev
  subst k
  change members n ((paidRow p q).getD 0 ([],[])).2 = _
  rw [←he,chainHeads_paid]
  exact readHead_spec hk (hf j) ((hf j).endpoint_eq hc tie)

theorem bind_list (ht : IsKruskal (-realCost c) T)
    (hk : ListsFamily R K) (hu : Routed hn C por r U)
    (hc : edgeVec n cs = realCost c) (tie : FirstMinimum d) :
    ∃ f : Rows C → Pack, Lists (U.map (bindBack P)) f ∧
      ∀ i, (members n (f i).1.1 = (((H ht r) (Fin.castAdd _ i.1)).head i.2).val ∧
        members n (f i).1.2 = ((H ht r) (Fin.castAdd _ i.1)).side (!i.2)) ∧
        members n (f i).2 = (((H ht r) (Fin.castAdd _ i.1)).head (!i.2)).val := by
  have rev := fun {q i} (hq : RouteFor hn C por r i q) => read_reverse ht hk hu hc tie hq
  obtain ⟨I,q,nd,ha,rfl,hq⟩ := hu
  let p : PaidInput := ((((n,r.val),K),cs),I.map q)
  let f := fun i => bindBack p (q i)
  refine ⟨f,?_,fun i => ⟨?_,rev (hq i)⟩⟩
  · have hp : I.Perm (univ : Finset (Rows C)).toList := by
      rw [List.perm_ext_iff_of_nodup nd (Finset.nodup_toList _)]
      intro i
      rw [← List.mem_toFinset,ha,mem_toList]
    rw [List.map_map]
    exact hp.map _
  rw [chainHeads_paid]
  refine ⟨readHead_spec hk (hq i) ((hq i).endpoint_eq hc tie),?_⟩
  rw [chainPaid_side]
  exact (hq i).opposite

theorem feed_back_spec (ht : IsKruskal (-realCost c) T) (h : Represents es T.val)
    (hk : ListsFamily R K) (hu : Routed hn C por r U)
    (hc : edgeVec n cs = realCost c) (tie : FirstMinimum d) :
    ∃ a, Channels (H ht r) (feed Q).2 a ∧
      ∀ i, members n ((backHeads Q).getD (a i).val []) = (((H ht r) i.1).head (!i.2)).val := by
  obtain ⟨f,hf,valid⟩ := bind_list ht hk hu hc tie
  obtain ⟨a,ha⟩ := map_pair (p:=Q)
    (stitch_list hf ((free_list h ht).map fun v => (v,v.2)))
  have ok (i : Dir (Fin (Fintype.card C.Edge + (Z).card))) :
      (members n ((feed Q).2.getD (a i).val ([],[])).1 = (((H ht r) i.1).head i.2).val ∧
       members n ((feed Q).2.getD (a i).val ([],[])).2 = ((H ht r) i.1).side (!i.2)) ∧
      members n ((backHeads Q).getD (a i).val []) = (((H ht r) i.1).head (!i.2)).val := by
    rw [(ha i).1,(ha i).2]
    rcases i with ⟨i,b⟩
    cases i using Fin.addCases with
    | left j =>
      simp only [stitch,Fin.addCases_left]
      exact valid (j,b)
    | right j =>
      simp only [stitch,Fin.addCases_right]
      exact ⟨free_row ht (j,b),(free_row ht (j,!b)).1⟩
  exact ⟨a,fun i => (ok i).1,fun i => (ok i).2⟩

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.feed_back_spec
