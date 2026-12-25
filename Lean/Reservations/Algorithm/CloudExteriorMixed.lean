import CloudExteriorActual
import CloudExteriorBid
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The executable coloring returns exactly three groups. At least
one group admits the joint deletion certificate and earns the required
third of the positive realized score. -/
namespace Reservations.Exterior.Code
open Finset TSPGap RecursiveTSP.Pricing Trees Exchange Paper.Flex Paper.SmallCut
  Paper.Proposals Proposals Paint
open MetricTSP (edgeVec)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1850000
set_option maxRecDepth 8300

section
variable {n : ℕ} {ι : Type} [DecidableEq ι] {c x : Vec n} {r : Fin n}
    {D : Finset ι} {P I C U : ι → Shore n} {p : ι → Label n} {G : Edges n}
    {f : ι → Bid} {K : List Bid} {w : ι → ℝ}

theorem good_color (b : Batch x r G D P U I C p)
    (h : Lists D f K) (ok : ∀ i ∈ D, Interprets (f i) (p i) (P i) (U i) (I i) (C i))
    (pay : ∀ i ∈ D, w i ≤ proposalCharge c x P U I C p i) :
    ∃ W ∈ eligible n K, ∃ E ⊆ D, ∃ F,
    Lists E f W ∧ F + copies E p = G ∧ Joint x r F E P U I C p ∧
    (∑ i ∈ D, w i) / 3 ≤ ∑ i ∈ E, proposalCharge c x P U I C p i := by
  let R := Clash P U C p
  let col := color D R (n+1)
  have render : ∀ i ∈ D, ∀ j ∈ D, conflict n (f i) (f j) = true ↔ R i j :=
    fun _ hi _ hj => conflict_iff (ok _ hi) (ok _ hj)
  have result : Describes D f (paint (conflict n) K (n+1)) col :=
    describes render h _
  obtain ⟨a,le⟩ := best D w col
  let E := D.filter fun i => col i = a
  obtain ⟨W,hw,list⟩ := result.group a
  have sub : E ⊆ D := filter_subset _ _
  have nonconflict (i) (hi : i ∈ E) (j) (hj : j ∈ E) : ¬R i j := by
    intro clash
    have high : ∀ i ∈ D, ∀ j ∈ D, R i j → (P i).card < (P j).card :=
      fun _ _ _ _ e => card_lt_card e.1
    have lim : ∀ i ∈ D, (P i).card ≤ n := fun i _ =>
      (card_le_univ _).trans_eq (Fintype.card_fin _)
    exact distinct (s:=fun i => (P i).card) lim high (degree b) i (sub hi) j (sub hj) clash
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  obtain ⟨F,eq,joint⟩ := b.delete sub nonconflict
  exact ⟨W,hw,E,sub,F,list,eq,joint,le.trans (sum_le_sum fun i hi => pay i (sub hi))⟩

end
variable {n : ℕ} {xs : List ℚ} {c : Vec (n+1)} {d : Bands c (edgeVec (n+1) xs)}
    {B : Listing d} {L : List Pair} {Z : List Scored} {o : Outcome n}
local notation "M" => members (n+1)
local notation "G" => sampled (Prod.fst o) (Prod.fst (Prod.snd o)) (Prod.snd (Prod.snd o))
local notation "x" => edgeVec (n+1) xs

theorem read_offers (h : Planned B) (rep : OnListing B Z) (data : Ordered G L) :
    let P := fun i : d.Region => i.P
    let A := fun i : d.Region => pole G i.P (B.inner i) (B.first i) (B.second i)
    let w := weightAt (x) G P B.inner B.parent B.first B.second (fun i => i.price)
    let E := B.regions.filter fun i => 0 < w i
    ∃ p f, Batch (x) (Fin.last n) G E P A B.inner B.parent p ∧
      Lists E f (bids (n+1) L xs Z) ∧
      (∀ i ∈ E, Interprets (f i) (p i) (P i) (A i) (B.inner i) (B.parent i)) ∧
      ∀ i ∈ E, w i ≤ proposalCharge c (x) P A B.inner B.parent p i := by
  intro P A w E
  obtain ⟨p,batch,pay⟩ := actual h (sampled_connected _ _ _) (sampled_loopless _ _ _)
    (fun _ he hr => sample_split he hr)
  have good := h.good rep
  obtain ⟨S,nd,all,eq⟩ := rep
  obtain ⟨z,list,valid⟩ := lift_list nd eq
  have mem (i) (hi : i ∈ B.regions) : i ∈ S := List.mem_toFinset.mp (all.symm ▸ hi)
  have seen (i) (hi : i ∈ B.regions) := good (z i)
    (by rw [←list]; exact List.mem_map_of_mem (mem i hi))
  have rows : Lists B.regions z Z := ⟨S,nd,all,list⟩
  have pos : Lists E z (Z.filter (positive (n+1) L xs)) := by
    apply rows.filter
    intro i hi
    rw [positive_iff data xs (z i) (seen i hi),valid i (mem i hi)]
    rfl
  refine ⟨p,fun i => offer (n+1) L (z i),batch,?_,?_,pay⟩
  · obtain ⟨Y,nd,eq,hY⟩ := pos
    exact ⟨Y,nd,eq,by rw [bids,←hY,List.map_map]; rfl⟩
  intro i hi
  have hi' : i ∈ B.regions := (mem_filter.mp hi).1
  have q := valid i (mem i hi')
  simp only [unpack,fields,Prod.mk.injEq] at q
  obtain ⟨_,hp,hu,hc,hf,hs⟩ := q
  have pole_eq : M (selectPole (n+1) L (z i)) = A i := by
    rw [selected_eq data (z i) (seen i hi'),hp,hu,hf,hs]
  refine ⟨?_,hp,pole_eq,hu,hc⟩
  have mark := inward_renders (n+1) (z i).2.1 (selectPole (n+1) L (z i))
  rw [hp,pole_eq] at mark
  exact reserved data mark (batch.edge i hi) (batch.link i hi) (batch.one i hi)

theorem affordable (h : Planned B) (rep : OnListing B Z) (data : Ordered G L) :
    let P := fun i : d.Region => i.P
    ∃ W ∈ eligible (n+1) (bids (n+1) L xs Z), ∃ D A p f F,
      Lists D f W ∧ (∀ i ∈ D, Interprets (f i) (p i) (P i) (A i) (B.inner i) (B.parent i)) ∧
      F + copies D p = G ∧ Joint (x) (Fin.last n) F D P A B.inner B.parent p ∧
      cost c (F + copies D p) + lpCost c (x) / 2 - (∑ i ∈ D, proposalCharge c (x) P A B.inner B.parent p i) ≤
        Proposals.value c (x) B.regions P B.inner B.parent B.first B.second (fun i => i.price)
          o.1 o.2.1 o.2.2 := by
  intro P
  obtain ⟨p,f,batch,rows,ok,pay⟩ := read_offers h rep data
  obtain ⟨W,hw,E,sub,F,list,eq,hj,le⟩ := good_color batch rows ok pay
  refine ⟨W,hw,E,_,p,f,F,list,fun i hi => ok i (sub hi),eq,hj,?_⟩
  rw [eq,sampled_cost,Proposals.value]
  refine sub_le_sub_left ((div_le_div_of_nonneg_right ?_ (by norm_num : (0:ℝ) ≤ 3)).trans le) _
  rw [sum_filter]
  refine sum_le_sum fun i _ => ?_
  split
  · exact le_rfl
  exact not_lt.mp (by assumption)

end
end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.affordable
