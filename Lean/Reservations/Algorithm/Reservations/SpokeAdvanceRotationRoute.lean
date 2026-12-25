import Reservations.SpokeAdvanceRotationGain
import Reservations.SiteNextTwo
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The reversed physical route. We choose one original edge on a path
between anchor pieces. All final contacts of V are allowed, including
a contact which is also incident with U. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Rotation
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 6400
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}
  {F : Finset (Fin L.m)}
open Route
variable {Z A : Piece (n+1)} {h : ℝ} {e : Label (n+1)}
  {S : Finset (Fin L.m)} {F' : Fin L.m → Piece (n+1)}

theorem RightReady.located (R : RightReady L i h Z) : Located L (L.site i).level (top L i) Z := by
  obtain ⟨X,_,eq,_⟩ := R.pieces
  exact ⟨i,X.A,rfl,(mem_filter.mp X.final).2,eq⟩

theorem RightReady.endpoints (R : RightReady L i h Z) (he : e ∈ eligible W i h Z) :
    Realized.FinalLabel (P:=L) i e := by
  obtain ⟨X,_,eq,_⟩ := R.pieces
  exact eligible_final (mem_filter.mp X.final).2 eq he

def FitsRight (W : Realized L T) (i : Fin L.m) (h : ℝ) (Z : Piece (n+1)) (e : Label (n+1)) :=
  let G := (Route.retained W i h ∪ (eligible W i h Z).erase e).val
  ∃ X Y, Joined G X ∧ Joined G Y ∧
    (∀ A ∈ L.finalContactsAt i (L.V i), A ⊆ Y) ∧
    (∀ U : L.Anchor i (L.U i) (anchorMass L i), U.A ⊆ X) ∧ Links X Y e

theorem RightReady.pick (R : RightReady L i h Z)
    (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (hi : farClass L i) (full : (L.localPlan (L.site i)).Full)
    (hh : h ∈ Set.Ioc 0 0.07204) :
    ∃ e ∈ eligible W i h Z, FitsRight W i h Z e := by
  obtain ⟨X,Y,ex,ey,ne,all⟩ := R.pieces
  have fx := (mem_filter.mp X.final).2
  have fy := (mem_filter.mp Y.final).2
  obtain ⟨a,ha⟩ := (final_cell fx).1.nonempty
  obtain ⟨b,hb⟩ := (final_cell fy).1.nonempty
  have x := whole fx R.plain W hT hh ha
  have y := whole fy R.plain W hT hh hb
  have hu : L.U i ∈ (L.step i).ends := mem_insert_self ..
  have eq : spanAt (L.lowPrefix (top L i)) a = Z :=
    (part_eq (top_band L i) (i:=i) rfl (final_cell fx).1 ha).symm.trans ex
  have path := top_path W hT R.plain hh ((final_cell fx).2 ha) eq
    (ey ▸ part_contains (top_band L i) fy hb)
  have no : ¬ (support (Route.retained W i h).val).Reachable a b := by
    intro r
    apply ne
    rw [←x,←y]
    ext z
    rw [mem_component,mem_component]
    exact ⟨fun h => r.symm.trans h,fun h => r.trans h⟩
  obtain ⟨e,he,links⟩ := Route.choose path no
  have sub : Route.retained W i h ⊆ Route.retained W i h ∪ (eligible W i h Z).erase e := subset_union_left
  refine ⟨e,he,_,_,Route.joined _ a,Route.joined _ b,?_,?_,links⟩
  · intro A hA
    refine Subset.trans ?_ (Route.sub sub b)
    rw [y,←all A hA]
    exact part_contains (window _ _ hh) (mem_filter.mp hA).2
  intro X'
  refine Subset.trans ?_ (Route.sub sub a)
  have same : X'.A = X.A := (anchor_exists hi full hu).unique
    ⟨X'.final,X'.heavy⟩ ⟨X.final,X.heavy⟩
  rw [same,x]
  exact part_contains (window _ _ hh) fx

theorem RightReady.order {k : Fin L.m} (lt : i < k) (hh : h ∈ Set.Ioc 0 0.07204)
    (p : RightReady L i h Z) (q : RightReady L k h A)
    (sep : (L.site i).level = (L.site k).level → Z ≠ A) :
    Disjoint (Route.retained W i h ∪ eligible W i h Z) (eligible W k h A) := by
  refine disjoint_left.mpr fun e he h' => ?_
  have le := (mem_filter.mp h').2
  rcases L.rank lt with levels|⟨levels,_⟩
  · have below : c e < top L i := by
      rcases mem_union.mp he with he|he
      · exact (mem_filter.mp (mem_filter.mp (mem_inter.mp he).2).1).2.trans_le (window _ _ hh).2
      · exact (internal he).1
    have cross : top L i ≤ d.s (L.site k).level := d.monotone (by omega)
    exact le.not_gt ((below.trans_le cross).trans (window _ _ hh).1)
  have eq : splitAt L i h = splitAt L k h := by rw [splitAt,levels];rfl
  rcases mem_union.mp he with he|he
  · have cost : c e < splitAt L i h := (mem_filter.mp (mem_filter.mp (mem_inter.mp he).2).1).2
    exact le.not_gt (cost.trans_eq eq)
  have same : top L i = top L k := by rw [top,levels];rfl
  have z := p.located
  rw [levels,same] at z
  have apart := z.apart q.located (sep levels)
  induction e using Sym2.ind with
  | _ a b =>
    exact disjoint_left.mp apart
      ((mem_insideEdges.mp (internal he).2).2 a (Sym2.mem_mk_left _ _))
      ((mem_insideEdges.mp (internal h').2).2 a (Sym2.mem_mk_left _ _))

end Reservations.Assembly.Discount.Cutoff.Rotation
#print axioms Reservations.Assembly.Discount.Cutoff.Rotation.RightReady.pick
