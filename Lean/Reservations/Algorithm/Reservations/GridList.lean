import Reservations.Components

/-!
# The exterior hierarchy attached to the full removal schedule

Every region and child cell is retained for merge ownership. Only a
root-free region offers proposals. The tested children come directly
from the final candidate list of the schedule, with the prescribed
geometric grid price and ratio.
-/
noncomputable section
namespace Reservations.Bands
open Finset TSPGap
open Exterior.Exchange Exterior.Trees
open scoped Classical
set_option maxHeartbeats 1700000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
    {A B U : Piece n} {i : ℤ}

def nodes (d : Bands c x) : Finset (Piece n) :=
  insert univ (univ.biUnion fun R : Region d => insert R.P R.children)

theorem node_region (R : Region d) : R.P ∈ d.nodes :=
  mem_insert_of_mem (mem_biUnion.mpr ⟨R,mem_univ _,mem_insert_self ..⟩)

theorem node_child (R : Region d) (hu : U ∈ R.children) : U ∈ d.nodes :=
  mem_insert_of_mem (mem_biUnion.mpr ⟨R,mem_univ _,mem_insert_of_mem hu⟩)

theorem node_level (ha : A ∈ d.nodes) (hp : A ≠ univ) : ∃ i, d.Cell i A := by
  obtain ⟨R,_,hr⟩ := mem_biUnion.mp ((mem_insert.mp ha).resolve_left hp)
  rcases mem_insert.mp hr with rfl|hr
  · exact ⟨_,R.upper⟩
  · exact ⟨_,(R.mem_children.mp hr).1⟩

theorem nodes_nested (d : Bands c x) : Nested d.nodes := by
  intro A ha B hb ne
  by_cases eq : A = univ
  · subst A; exact .inr (.inr (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,ne.symm⟩))
  by_cases eq' : B = univ
  · subst B; exact .inr (.inl (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,ne⟩))
  obtain ⟨_,ca⟩ := node_level ha eq
  obtain ⟨_,cb⟩ := node_level hb eq'
  rcases ca.nested cb with h|h|h
  · exact .inr (.inl (Finset.ssubset_iff_subset_ne.mpr ⟨h,ne⟩))
  · exact .inr (.inr (Finset.ssubset_iff_subset_ne.mpr ⟨h,ne.symm⟩))
  · exact .inl h

theorem below_child (R : Region d) (hu : U ∈ R.children)
    (ha : A ∈ d.nodes) (hlt : A ⊂ R.P) : A ⊆ U ∨ Disjoint A U := by
  obtain ⟨i,ca⟩ := node_level ha (fun e => hlt.2 (by rw [e]; exact subset_univ _))
  obtain ⟨v,hv⟩ := ca.nonempty
  have h : i ≤ R.level := by
    by_contra! he
    exact hlt.2 (R.upper.mono ca (by omega) (hlt.1 hv) hv)
  by_cases hd : Disjoint A U
  · exact .inr hd
  obtain ⟨w,hw,hw'⟩ := not_disjoint_iff.mp hd
  exact .inl (ca.mono (R.mem_children.mp hu).1 h hw hw')

def atNode {α : Type} [Zero α] (d : Bands c x) (f : Region d → α) (P : Piece n) :=
  if h : ∃ R : Region d, R.P = P then f h.choose else 0

theorem atNode_eq {α : Type} [Zero α] (f : Region d → α) (R : Region d) :
    d.atNode f R.P = f R := by
  have h : ∃ S : Region d, S.P = R.P := ⟨R,rfl⟩
  rw [atNode,dite_eq_left h,Region.P_injective h.choose_spec]

theorem atNode_sum (f : Region d → ℝ) :
    ∑ P ∈ d.nodes, d.atNode f P = ∑ R, f R := by
  let S := (univ : Finset (Region d)).image Region.P
  have sub : S ⊆ d.nodes := by
    intro P hp
    obtain ⟨R,_,rfl⟩ := mem_image.mp hp
    exact node_region R
  rw [← sum_subset sub (fun P _ hp => ?_)]
  · unfold S
    rw [sum_image Region.P_injective.injOn]
    exact sum_congr rfl fun R _ => atNode_eq f R
  · exact dite_eq_right fun h => hp (mem_image.mpr ⟨h.choose,mem_univ _,h.choose_spec⟩)

end Reservations.Bands

namespace Reservations.Bands
open Finset TSPGap
open Exterior.Exchange Exterior.Trees
open scoped Classical
set_option maxHeartbeats 1700000

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {R : Region d}
    {A B U : Piece (n+1)} {hx : x ∈ subtourLP (n+1)}

def rootFree (Q : Piece (n+1)) := (univ : Finset (Fin n)).filter fun i => i.castSucc ∈ Q

theorem lift_back (h : Fin.last n ∉ A) : (rootFree A).image Fin.castSucc = A := by
  ext i
  cases i using Fin.lastCases with
  | last => simp [h]
  | cast j => simp [rootFree]

theorem physical (R : Region d) (ho : Fin.last n ∉ R.P)
    (q : Region.Schedule R R.children) (hu : U ∈ q.candidates) :
    ∃ t : Candidate c x, R.P = t.P.image Fin.castSucc ∧ U = t.U.image Fin.castSucc ∧
      R.price = t.s ∧ (Column.rho:ℝ) = t.ρ := by
  obtain ⟨hfinal,hconn,_,hb⟩ := mem_filter.mp hu
  have hchild := q.final_sub hfinal
  obtain ⟨cell,sub⟩ := R.mem_children.mp hchild
  have p := lift_back ho
  have u := lift_back (show Fin.last n ∉ U from fun h => ho (sub h))
  have dif : (rootFree R.P \ rootFree U).image Fin.castSucc = R.P \ U := by
    rw [image_sdiff _ _ (Fin.castSucc_injective n),p,u]
  have child : rootFree U ⊆ rootFree R.P := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp hi).2⟩
  have hn : (rootFree U).Nonempty := image_nonempty.mp (u.symm ▸ cell.nonempty)
  have hr : (rootFree R.P \ rootFree U).Nonempty :=
    image_nonempty.mp (dif.symm ▸ R.proper hchild)
  refine ⟨⟨rootFree R.P,rootFree U,R.price,(Column.rho:ℝ),child,hn,hr,
    (d.positive _).le,by norm_num [Column.rho],?_,?_,?_,?_⟩,p.symm,u.symm,rfl,rfl⟩
  · rw [u]; exact cell.available
  · rw [dif]; exact R.repair_available hchild hconn
  · rw [p,u]; exact R.floors hchild
  · rw [p,u]; exact hb.le

namespace Schedules
variable (H : Schedules d hx)

def tested (P : Piece (n+1)) : Finset (Piece (n+1)) :=
  if h : ∃ R : Region d, R.P = P ∧ Fin.last n ∉ P then
    (H.localPlan h.choose).candidates else ∅

theorem tested_eq (R : Region d) (h : Fin.last n ∉ R.P) :
    H.tested R.P = (H.localPlan R).candidates := by
  have he : ∃ Q : Region d, Q.P = R.P ∧ Fin.last n ∉ R.P := ⟨R,rfl,h⟩
  rw [tested,dite_eq_left he,Region.P_injective he.choose_spec.1]

theorem tested_some (hu : U ∈ H.tested A) :
    ∃ R : Region d, R.P = A ∧ Fin.last n ∉ A ∧ U ∈ (H.localPlan R).candidates := by
  unfold tested at hu
  split at hu
  · rename_i h
    exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2,hu⟩
  · simp at hu

def regionList : RegionList c x d.nodes where
  nested := d.nodes_nested
  top := mem_insert_self ..
  children := H.tested
  siblings := by
    intro P _ U hu V hv ne
    obtain ⟨R,rfl,h,hu⟩ := H.tested_some hu
    rw [H.tested_eq R h] at hv
    exact R.children_disjoint ((H.localPlan R).final_sub (mem_filter.mp hu).1)
      ((H.localPlan R).final_sub (mem_filter.mp hv).1) ne
  sides := by
    intro P _ U hu Q hq lt
    obtain ⟨R,rfl,_,hu⟩ := H.tested_some hu
    exact below_child R ((H.localPlan R).final_sub (mem_filter.mp hu).1) hq lt
  price := d.atNode Region.price
  ρ := (Column.rho:ℝ)
  checked := by
    intro P _ U hu
    obtain ⟨R,rfl,h,hu⟩ := H.tested_some hu
    rw [atNode_eq]
    exact physical R h (H.localPlan R) hu

theorem region_price (R : Region d) : H.regionList.price R.P = R.price := atNode_eq _ _

theorem price_nonneg (P : Piece (n+1)) : 0 ≤ H.regionList.price P := by
  change 0 ≤ d.atNode Region.price P
  unfold atNode
  split
  · exact (d.positive _).le
  · exact le_rfl

theorem target (hn : 2 ≤ n) (hc : IsMetric c)
    (h : lpCost c x ≤ 128 * ∑ Q ∈ d.nodes, H.regionList.weight Q) : DraftTour c x :=
  H.regionList.moderate_target hn hc hx (by change (Column.rho:ℝ) ≤ _; norm_num [Column.rho]) h

end Schedules
end Reservations.Bands
