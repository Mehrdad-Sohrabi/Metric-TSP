import CloudKeepHead
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Pairing paid heads by the two original sides -/
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open SmallCut DirectedLP
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

def reversed (n : ℕ) (q q' : Route) :=
  equalCity n q.1.1 q'.1.2 && equalCity n q.1.2 q'.1.1

def virtualPaid (n r : ℕ) (K : Cells) (U : List Route) (city : Route → ℕ) : Sides :=
  U.flatMap fun q => (U.filter (reversed n q)).map fun q' =>
    (readHead n r K q (city q),readHead n r K q' (city q'))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
    {hn : 0 < n} {C : ChildTrees d}
    {por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ}
    {r : Fin n} {K : Cells} {q q' : Route} {i j : Rows C}
    {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
    {U : List Route} {city : Route → ℕ}

theorem pairSet (A : Adjacency d) (b : Bool) :
    A.endpoints = {sideOf A b,sideOf A (!b)} := by
  cases b
  · rfl
  exact pair_comm _ _

theorem reversed_iff (hq : RouteFor hn C por r i q) (hq' : RouteFor hn C por r j q') :
    reversed n q q' = true ↔ j = (i.1,!i.2) := by
  rw [reversed,Bool.and_eq_true,equalCity_iff,equalCity_iff,hq.start,hq.opposite,
    hq'.start,hq'.opposite]
  constructor
  · rintro ⟨a,b⟩
    have ep : (paidAdj C i.1).endpoints = (paidAdj C j.1).endpoints := by
      rw [pairSet _ i.2,pairSet _ j.2,a,b,pair_comm]
    have eq : i.1 = j.1 := (Fintype.equivFin C.Edge).symm.injective (C.adj_inj ep)
    refine Prod.ext eq.symm ?_
    rw [eq] at b
    have ne := (paidAdj C j.1).adjacent.ne
    cases hj : j.2 <;> cases hi : i.2 <;>
      simp [hi,hj,sideOf,ne,ne.symm] at b ⊢
  rintro rfl
  simp

def UsesCities (hn : 0 < n) (C : ChildTrees d)
    (por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ)
    (r : Fin n) (U : List Route) (city : Route → ℕ) :=
  ∀ i, ∀ q ∈ U, RouteFor hn C por r i q →
    city q = (fallbackCity (paidAdj C i.1) i.2).val

local notation "H" => chainHeads hn (keep:=keep) (htop:=htop) (hsingle:=hsingle) C por
local notation "R" => Ret d hn keep htop hsingle

theorem virtualPaid_spec (hT : IsKruskal (-c) T)
    (hk : ListsFamily R K) (hu : Routed hn C por r U)
    (hc : UsesCities hn C por r U city) :
    ListsPaid (H hT r) (virtualPaid n r.val K U city) := by
  have one (i : Rows C) (q : Route) (hm : q ∈ U) (hq : RouteFor hn C por r i q) :
      members n (readHead n r.val K q (city q)) =
        (((H hT r) (Fin.castAdd _ i.1)).head i.2).val := by
    rw [chainHeads_paid]
    exact readHead_spec hk hq (hc i q hm hq)
  have both (i : Rows C) : ∃ q ∈ U, RouteFor hn C por r i q := by
    obtain ⟨I,f,_,ha,rfl,hf⟩ := hu
    exact ⟨f i,List.mem_map.mpr ⟨i,List.mem_toFinset.mp (by rw [ha]; exact mem_univ _),rfl⟩,hf i⟩
  have sound (q : Route) (hm : q ∈ U) : ∃ i, RouteFor hn C por r i q := by
    obtain ⟨I,f,_,_,rfl,hf⟩ := hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact ⟨i,hf i⟩
  intro X Y
  constructor
  · rintro ⟨e,he,rfl,rfl⟩
    obtain ⟨q,hq,mem⟩ := List.mem_flatMap.mp he
    obtain ⟨q',hm,rfl⟩ := List.mem_map.mp mem
    obtain ⟨hq',rev⟩ := List.mem_filter.mp hm
    obtain ⟨i,h⟩ := sound q hq
    obtain ⟨j,h'⟩ := sound q' hq'
    obtain rfl := (reversed_iff h h').mp rev
    exact ⟨i.1,i.2,(one i q hq h).symm,(one _ q' hq' h').symm⟩
  rintro ⟨i,b,rfl,rfl⟩
  obtain ⟨q,hq,h⟩ := both (i,b)
  obtain ⟨q',hq',h'⟩ := both (i,!b)
  exact ⟨_,List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨q',List.mem_filter.mpr
    ⟨hq',(reversed_iff h h').mpr rfl⟩,rfl⟩⟩,one _ q hq h,one _ q' hq' h'⟩

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.virtualPaid_spec
