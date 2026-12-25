import CloudKeepOriginal
import CloudFlexAtlas
import CloudCoverHeadList
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Reading each paid virtual head after a retention sweep

Positive directions use their first retained stop. Directions with
zero mass use the retained child containing the prescribed cheapest
endpoint. A single test for larger retained sets inside the same
original side works for both rules.
-/
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open SmallCut
set_option maxHeartbeats 1450000
set_option maxRecDepth 7600

def reaches (n r : ℕ) (q : Route) :=
  decide (0 < mass n (ledger r q.1.2 q.2.2) q.1.1)

def representsHead (n r : ℕ) (K : Cells) (q : Route) (u : ℕ) (D : Cell) : Bool :=
  contained n D q.1.1 && (K.filter (blocks n D q.1.1)).isEmpty &&
    (if reaches n r q then atWall n D q else D.contains u)

def readHead (n r : ℕ) (K : Cells) (q : Route) (u : ℕ) : Cell :=
  (K.filter (representsHead n r K q u)).headD []

noncomputable section
open scoped Classical

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
    {hn : 0 < n} {C : ChildTrees d}
    {por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ}
    {r : Fin n} {K : Cells} {q : Route} {i : Rows C}
    {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
    {L : Laminar.Family n} {D B : Finset (Fin n)}

def Outermost (L : Laminar.Family n) (B D : Finset (Fin n)) :=
  D ⊆ B ∧ ∀ E ∈ L.sets, D ⊂ E → ¬ E ⊆ B

theorem head_outermost (H : Heads L) (b : Bool) :
    Outermost L (H.side b) (H.head b).val := by
  refine ⟨H.inside b,fun E hE hlt he => ?_⟩
  have off : Disjoint (H.side (!b)) (H.side b) := by
    cases b
    · exact H.apart.symm
    exact H.apart
  have proper : E ⊂ H.owner.val := by
    refine ⟨he.trans (H.within b),?_⟩
    intro hsub
    obtain ⟨v,hv⟩ := L.ne _ (H.head (!b)).property
    have hm := H.inside (!b) hv
    exact disjoint_left.mp off hm (he (hsub (H.within (!b) hm)))
  exact (L.mem_children.mp (H.isChild b)).2 ⟨E,hE⟩ (L.lt_iff.mpr hlt) (L.lt_iff.mpr proper)

theorem outermost_unique {E : Finset (Fin n)}
    (h : Outermost L B D) (h' : Outermost L B E) (hd : D ∈ L.sets) (he : E ∈ L.sets)
    {v : Fin n} (hv : v ∈ D) (hv' : v ∈ E) : D = E := by
  by_contra ne
  rcases L.laminar _ hd _ he with sub|sub|off
  · exact h.2 E he (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩) h'.1
  · exact h'.2 D hd (Finset.ssubset_iff_subset_ne.mpr ⟨sub,Ne.symm ne⟩) h.1
  exact disjoint_left.mp off hv hv'

local notation "A" => paidAdj C (Prod.fst i)
local notation "f" => paidWeights C por r (Prod.fst i)
local notation "R" => Ret d hn keep htop hsingle
local notation "H" => chainPaid hn (keep:=keep) (htop:=htop) (hsingle:=hsingle) A f r

def fallbackCity (Q : Adjacency d) (b : Bool) : Fin n :=
  if b then (least_ends d Q).choose.2 else (least_ends d Q).choose.1

theorem RouteFor.reaches_iff (hq : RouteFor hn C por r i q) :
    reaches n r.val q = true ↔ 0 < massIn A f r i.2 (sideOf A i.2) := by
  rw [reaches,decide_eq_true_eq,← Rat.cast_lt (K:=ℝ),Rat.cast_zero,mass_eq,hq.start,
    ledger_eq A r i.2 hq.portions hq.opposite (sideOf_disjoint A i.2)]

theorem representsHead_iff (hk : ListsFamily R K) (hq : RouteFor hn C por r i q)
    {u : ℕ} (hu : u = (fallbackCity A i.2).val) {D : Cell} (hd : D ∈ K) :
    representsHead n r.val K q u D = true ↔ members n D = ((H).head i.2).val := by
  have mem : members n D ∈ (R).sets := (hk _).mpr ⟨D,hd,rfl⟩
  have kept : keep (members n D) := (mem_filter.mp mem).2
  have nonempty := (R).ne _ mem
  have outer : Outermost R (sideOf A i.2) ((H).head i.2).val := by
    rw [← chainPaid_side hn (keep:=keep) (htop:=htop) (hsingle:=hsingle) A f r i.2]
    exact head_outermost _ _
  have search : (contained n D q.1.1 && (K.filter (blocks n D q.1.1)).isEmpty) = true ↔
      Outermost R (sideOf A i.2) (members n D) := by
    simp only [Bool.and_eq_true,contained_iff,List.isEmpty_iff,List.filter_eq_nil_iff,
      blocks_iff,hq.start,Outermost]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro h E hE hsub he
      obtain ⟨Z,hZ,rfl⟩ := (hk _).mp hE
      exact h Z hZ ⟨hsub,he⟩
    rintro h E hE ⟨hsub,he⟩
    exact h _ ((hk _).mpr ⟨E,hE,rfl⟩) hsub he
  simp only [representsHead,Bool.and_eq_true,search,hq.reaches_iff]
  split
  · rename_i pos
    rw [chainPaid_head_star hn A f r i.2 pos]
    change _ ↔ members n D = (starOf hn (keep:=keep) A f r i.2).val
    have hit : atWall n D q = true ↔ arrives hn A f r i.2 (members n D) := by
      rw [atWall_iff hn C por r hq nonempty,reaching,mem_filter,and_iff_right (mem_univ _)]
    rw [hit]
    constructor
    · rintro ⟨o,a⟩
      apply Eq.symm
      exact (arrival_iff hn A f r i.2 hsingle kept nonempty).mpr
        ⟨a,fun E hE he sub k => o.2 _ (mem_filter.mpr ⟨hE,k⟩) he sub⟩
    intro eq
    rw [chainPaid_head_star hn A f r i.2 pos] at outer
    exact ⟨eq.symm ▸ outer,((arrival_iff hn A f r i.2 hsingle kept nonempty).mp eq.symm).1⟩
  rename_i empty
  have key := chainPaid_city hn (keep:=keep) (htop:=htop) (hsingle:=hsingle) A f r i.2
  rw [chainCity,ite_eq_right empty] at key
  rw [hu,List.contains_iff_mem,← mem_members (i:=fallbackCity A i.2)]
  constructor
  · exact fun ⟨o,v⟩ => outermost_unique o outer mem ((H).head i.2).property v key
  intro eq
  rw [eq]
  exact ⟨outer,key⟩

theorem readHead_spec (hk : ListsFamily R K) (hq : RouteFor hn C por r i q)
    {u : ℕ} (hu : u = (fallbackCity A i.2).val) :
    members n (readHead n r.val K q u) = ((H).head i.2).val := by
  obtain ⟨D,hd,eq⟩ := (hk _).mp ((H).head i.2).property
  have mem : D ∈ K.filter (representsHead n r.val K q u) :=
    List.mem_filter.mpr ⟨hd,(representsHead_iff hk hq hu hd).mpr eq⟩
  have target : readHead n r.val K q u ∈ K.filter (representsHead n r.val K q u) := by
    unfold readHead
    cases he : K.filter (representsHead n r.val K q u) with
    | nil => simp [he] at mem
    | cons a t => simp
  obtain ⟨hD,hval⟩ := List.mem_filter.mp target
  exact (representsHead_iff hk hq hu hD).mp hval

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.readHead_spec
