import CloudJointChosen
import CloudJointPort
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Computing a bridge orientation from contact and member tables

A contact outside the final set exists exactly when there is at least
one admissible interval edge missing from the final-label list.
To compare deficits use every LP edge between the member and the
principal component, excluding the final labels. -/
namespace Reservations.Paper.Cable.Pins
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff
open Flex Market
set_option maxHeartbeats 1330000
set_option maxRecDepth 9800

def unseen (L : Rows) (e : Index) := !(L.contains e || L.contains e.swap)

def entryOff (v : Vectors) (p : PaidRow) (L : Rows) (e : Index) : ℚ :=
  if acrossRow p e && unseen L e then edgeEntry v.1 v.2.2 e.1 e.2 else 0

def principalRow (w : Contact) (Z : City) : PaidRow := (w.1.2.1,w.1.2.2,Z)

def deficit (w : Contact) (Z : City) : ℚ :=
  ((edgePairs w.1.1.1).map (entryOff w.1.1 (principalRow w Z) (marked w))).sum

def survived (w : Contact) (Z : City) : Bool :=
  ((priceList w.1.1 (principalRow w Z)).filter fun r => unseen (marked w) r.2).isEmpty

def moveRight (r : Occupied) : Bool :=
  let a := lhs r.1
  let b := rhs r.1
  let Z := r.1.2.2.2.1
  !(survived a Z) && (survived b Z || decide (deficit b Z ≤ deficit a Z))

noncomputable section
open Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {i : Fin L.m} {w : Contact}
  {U : Piece (n+1)} {Z : City}
  (raw : Raw L i U w) (endAt : U ∈ (L.step i).ends)
  (principal : Side (L.C i) Z) (sep : Disjoint U (L.C i))

theorem unseen_iff {m : ℕ} {E : Labels m} {l : Rows} {e : Label m} {r : Index}
    (marks : Marks E l) (ok : Names e r) : unseen l r = true ↔ e ∉ E := by
  obtain ⟨u,v,rfl,rfl⟩ := ok
  simp only [unseen,Bool.not_eq_true',←Bool.not_eq_true,Bool.or_eq_true,
    Prod.swap_prod_mk,List.contains_iff_mem,marks u v]

include endAt in
theorem all_survived :
    L.contactEdges i U (L.C i) ⊆ L.finalLabels i U ↔
    L.contactsAt i U ⊆ (L.localPlan (L.site i)).final := by
  constructor
  · intro all A hA
    obtain ⟨e,he⟩ := L.contact_nonempty hA
    have incl : e ∈ L.contactEdges i U (L.C i) := by
      obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp (mem_inter.mp he).1).2
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,u,hu,v,
        mem_biUnion.mpr ⟨A,(mem_filter.mp hA).1,hv⟩,rfl⟩,(mem_inter.mp he).2⟩
    obtain ⟨B,hB,h⟩ := mem_biUnion.mp (all incl)
    by_contra hbad
    have ne : A ≠ B := fun eq => hbad (eq.symm ▸ (mem_filter.mp hB).2)
    exact disjoint_left.mp (contact_apart endAt ((L.avail i).C_sub (mem_filter.mp hA).1)
      ((L.avail i).C_sub (mem_filter.mp (L.final_sub i _ hB)).1) ne) he h
  intro all e he
  obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp (mem_inter.mp he).1).2
  obtain ⟨K,hK,hb⟩ := mem_biUnion.mp hb
  have link : s(a,b) ∈ L.contactEdges i U K :=
    mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a,ha,b,hb,rfl⟩,(mem_inter.mp he).2⟩
  have hit : K ∈ L.contactsAt i U := mem_filter.mpr
    ⟨hK,(end_separate endAt ((L.avail i).C_sub hK)).1,_,link⟩
  exact mem_biUnion.mpr ⟨K,mem_filter.mpr ⟨hit,all hit⟩,link⟩

include raw endAt principal sep in
theorem survived_iff : survived w Z = true ↔
    L.contactsAt i U ⊆ (L.localPlan (L.site i)).final := by
  have prices : Represents (LabelCost (vector (n+1) w.1.1.2.1))
      (L.contactEdges i U (L.C i)) (priceList w.1.1 (principalRow w Z)) := by
    change Represents _ _ (priceList (w.1.1.1,w.1.1.2.1,w.1.1.2.2) _)
    rw [raw.n_eq]
    exact prices_correct (p:=principalRow w Z) raw.costs raw.top raw.member principal sep
  have marks := marked_spec raw endAt
  rw [← all_survived endAt,survived,List.isEmpty_iff]
  constructor
  · intro eq e he
    obtain ⟨r,hr,_,nm⟩ := prices.complete _ he
    by_contra miss
    have bad : r ∈ (priceList w.1.1 (principalRow w Z)).filter (fun v => unseen (marked w) v.2) :=
      List.mem_filter.mpr ⟨hr,(unseen_iff marks nm).mpr miss⟩
    simp [eq] at bad
  intro all
  by_contra ne
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨h,off⟩ := List.mem_filter.mp hr
  obtain ⟨e,he,_,nm⟩ := prices.valid _ h
  exact (unseen_iff marks nm).mp off (all he)

theorem off_sum {m : ℕ} {cs xs : List ℚ} {p : PaidRow} {U K : Piece m}
    {E : Labels m} {l : Rows} (marks : Marks E l)
    (hu : Side U p.2.1) (hk : Side K p.2.2) (dis : Disjoint U K) :
    ((edgePairs m).map (entryOff (m,cs,xs) p l)).sum =
      ∑ e ∈ betweenEdges U K \ E, vector m xs e := by
  let f := fun e : Label m => if e ∈ betweenEdges U K \ E then vector m xs e else 0
  have sub : betweenEdges U K \ E ⊆ completeEdges (Fin m) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have ne : u ≠ v := by
        rintro rfl
        rcases mem_betweenEdges_pair.mp (mem_sdiff.mp he).1 with yes|yes <;>
          exact disjoint_left.mp dis yes.1 yes.2
      simpa [completeEdges] using ne
  have rep : (∑ e ∈ betweenEdges U K \ E, vector m xs e) =
      ∑ e ∈ completeEdges (Fin m), f e := by
    unfold f
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  rw [rep,sum_completeEdges_eq_sum_fin_edgePairs m]
  conv_rhs => rw [←List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
  conv_lhs => rw [←List.map_get_finRange (edgePairs m),List.map_map]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  let e := (edgePairs m).get j
  have bounds := mem_edgePairs_prod.mp (List.get_mem (edgePairs m) j)
  let u : Fin m := ⟨e.1,bounds.1.trans bounds.2⟩
  let v : Fin m := ⟨e.2,bounds.2⟩
  change entryOff (m,cs,xs) p l (u.val,v.val) = f s(u,v)
  rw [entryOff]
  refine if_congr ?_ rfl rfl
  rw [Bool.and_eq_true,across_iff hu hk u v,
    unseen_iff marks (show Names s(u,v) (u.val,v.val) from ⟨u,v,rfl,rfl⟩)]
  exact mem_sdiff.symm

include raw endAt principal sep in
theorem deficit_eq : (deficit w Z:ℝ) =
    ∑ e ∈ betweenEdges U (L.C i) \ L.finalLabels i U, x e := by
  change (((edgePairs w.1.1.1).map (entryOff (w.1.1.1,w.1.1.2.1,w.1.1.2.2)
    (principalRow w Z) (marked w))).sum:ℝ) = _
  rw [raw.n_eq,off_sum (p:=principalRow w Z) (marked_spec raw endAt) raw.member principal sep]
  simp only [Rat.cast_sum,vector_cast,raw.lp]
end
end Reservations.Paper.Cable.Pins
#print axioms Reservations.Paper.Cable.Pins.survived_iff
#print axioms Reservations.Paper.Cable.Pins.deficit_eq
