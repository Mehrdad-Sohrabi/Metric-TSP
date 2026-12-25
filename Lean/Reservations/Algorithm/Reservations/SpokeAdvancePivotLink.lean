import Reservations.SpokeAdvancePivotPieces
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! One edge choice allowing a subsequent switch of tested member. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Pivot
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Route
set_option maxHeartbeats 850000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i j : Fin L.m}
  {S : Finset (Fin L.m)} {h : ℝ} {e : Label (n+1)} {u v : Fin (n+1)}
  {a b : Fin L.m → Fin (n+1)} {A K : Piece (n+1)}
open Bypass
open Matching Spokes.PieceBudget RecursiveTSP.Price.Exposure
variable {E F : Labels (n+1)} {Z : Piece (n+1)}


def localEdges (W : Realized L T) (i : Fin L.m) (h : ℝ) :=
  kept W {i} h

def costly (W : Realized L T) (i : Fin L.m) (h : ℝ) :=
  eligible W i h (chamber L h i)

def rest (W : Realized L T) (i : Fin L.m) (h : ℝ) (e : Label (n+1)) :=
  localEdges W i h ∪ (costly W i h).erase e

def Link (W : Realized L T) (i : Fin L.m) (h : ℝ) (e : Label (n+1)) : Prop :=
  ∃ X Y, Joined (rest W i h e).val X ∧ Joined (rest W i h e).val Y ∧
    (∀ Q : L.Anchor i (L.U i) (anchorMass L i), Q.A ⊆ X) ∧
    (∀ Q : L.Anchor i (L.V i) (anchorMass L i), Q.A ⊆ Y) ∧
    Links X Y e ∧ ((∀ A ∈ L.finalContactsAt i (L.U i), A ⊆ X) ∨
      (∀ A ∈ L.finalContactsAt i (L.V i), A ⊆ Y))

theorem thin (hh : h ∈ Set.Ioc 0 0.07204) :
    rest W i h e ⊆ L.lowPrefix (top L i) := by
  intro f hf
  rcases mem_union.mp hf with small|big
  · obtain ⟨j,hj,mem⟩ := mem_biUnion.mp small
    have eq : j = i := mem_singleton.mp hj
    subst j
    have sub : f ∈ L.lowPrefix (splitAt L i h) := (mem_inter.mp (mem_inter.mp mem).1).2
    have le : splitAt L i h ≤ top L i := (window _ _ hh).2
    obtain ⟨low,stage⟩ := mem_filter.mp sub
    obtain ⟨label,cost⟩ := mem_filter.mp low
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨label,cost.trans_le le⟩,
      stage.imp_right (fun r => r.trans_le le)⟩
  exact (mem_inter.mp (mem_inter.mp (mem_filter.mp (mem_erase.mp big).2).1).1).2

theorem local_active (R : Active L S h) (hi : i ∈ S) : Active L {i} h := by
  refine ⟨R.band,?_,?_⟩
  · intro j hj
    rw [mem_singleton.mp hj]
    exact R.good _ hi
  intro j hj
  rw [mem_singleton.mp hj]
  exact R.ready _ hi

theorem child (R : Active L {i} h) (hT : Bands.Greedy L.priorityKey T)
    (hA : A ∈ (L.localPlan (L.site i)).final)
    (inside : A ∈ shores d (L.site i).level (component (rest W i h e) u)) :
    A ⊆ component (rest W i h e) u := by
  obtain ⟨v,hv,eq⟩ := mem_image.mp inside
  have ha : v ∈ A := eq ▸ own_vertex d _ _
  have sub : localEdges W i h ⊆ rest W i h e := subset_union_left
  have a : A ⊆ component (localEdges W i h) v := by
    rw [localEdges,R.whole W hT (mem_singleton_self i) hA ha]
    exact part_contains (window _ _ R.band) hA
  intro z hz
  exact mem_component.mpr ((mem_component.mp hv).trans
    (mem_component.mp (Route.sub sub _ (a hz))))

theorem pick (R : Active L {i} h) (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) :
    ∃ e ∈ costly W i h, Link W i h e := by
  have hi := mem_singleton_self i
  have good := R.good i hi
  obtain ⟨X,Y,ex,ey,ne⟩ := (R.ready i hi).pieces
  have fx := (mem_filter.mp X.final).2
  have fy := (mem_filter.mp Y.final).2
  obtain ⟨p,hp⟩ := (final_cell fx).1.nonempty
  obtain ⟨q,hq⟩ := (final_cell fy).1.nonempty
  have xeq : component (localEdges W i h) p = part L (splitAt L i h) X.A :=
    R.whole W hT hi fx hp
  have yeq : component (localEdges W i h) q = part L (splitAt L i h) Y.A :=
    R.whole W hT hi fy hq
  have origin : spanAt (L.lowPrefix (top L i)) p = chamber L h i :=
    (part_eq (top_band L i) (i:=i) rfl (final_cell fx).1 hp).symm.trans ex
  have top_all (v : Fin (n+1)) (hv : v ∈ chamber L h i) :
      (support (localEdges W i h ∪ costly W i h).val).Reachable p v := by
    have r := R.top_link W hT hi ((final_cell fx).2 hp) origin hv
    simpa only [pool,singleton_biUnion,localEdges,costly] using r
  have path := top_all q (ey ▸ part_contains (top_band L i) fy hq)
  have no : ¬ (support (localEdges W i h).val).Reachable p q := by
    intro r
    apply ne
    rw [←xeq,←yeq]
    ext z
    rw [mem_component,mem_component]
    exact ⟨fun y => r.symm.trans y,fun y => r.trans y⟩
  obtain ⟨e,he,links⟩ := Route.choose path no
  let G := rest W i h e
  let K := component G p
  let M := component G q
  have sub : localEdges W i h ⊆ G := subset_union_left
  refine ⟨e,he,K,M,Route.joined _ p,Route.joined _ q,?_,?_,links,?_⟩
  · intro X'
    have same : X'.A = X.A := (anchor_exists good (full _) (mem_insert_self ..)).unique
      ⟨X'.final,X'.heavy⟩ ⟨X.final,X.heavy⟩
    refine Subset.trans ?_ (Route.sub sub p)
    rw [same,xeq]
    exact part_contains (window _ _ R.band) fx
  · intro Y'
    have same : Y'.A = Y.A := (anchor_exists good (full _)
      (mem_insert_of_mem (mem_singleton_self _))).unique
      ⟨Y'.final,Y'.heavy⟩ ⟨Y.final,Y.heavy⟩
    refine Subset.trans ?_ (Route.sub sub q)
    rw [same,yeq]
    exact part_contains (window _ _ R.band) fy
  by_cases hit : ∃ A ∈ L.finalContactsAt i (L.V i), A ∈ shores d (L.site i).level K
  · obtain ⟨A,hA,inside⟩ := hit
    left
    intro B hB
    exact child R hT (mem_filter.mp hB).2
      (lock_component good (full _) X (thin (W:=W) (i:=i) (e:=e) R.band) hp hA inside B hB)
  right
  intro B hB v hv
  have fb := (mem_filter.mp hB).2
  have eq := (coincidence X Y good (full _) (top_band L i)
    (ex.trans ey.symm)).2.own B hB
  have at_top : v ∈ chamber L h i := eq.trans ey ▸ part_contains (top_band L i) fb hv
  rcases mem_union.mp (erase_split he links (mem_component.mpr (top_all v at_top))) with a|b
  · exact (hit ⟨B,hB,mem_image.mpr ⟨v,a,vertex_eq (final_cell fb).1 hv⟩⟩).elim
  exact b

end Reservations.Assembly.Discount.Cutoff.Pivot
#print axioms Reservations.Assembly.Discount.Cutoff.Pivot.pick
