import Reservations.SiteNextLevel
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Constructing a passage from the actual anchor pieces

The test uses the ordinary Kruskal components at two thresholds.
The two anchors lie together at the upper threshold, and apart at
the lower. At the lower threshold, every final contact of the tested
member lies in its own anchor piece.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 4000
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)} {W : Realized L T} {D : SiteData W.plan m k}
variable {i : Fin L.m} {rx : RationalData x}
  {a p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w
namespace Route
variable {e : Label (n+1)} {h τ : ℝ} {Z A : Piece (n+1)} {u v : Fin (n+1)}

structure Ready (L : d.Schedules hx) (i : Fin L.m) (h : ℝ) (Z : Piece (n+1)) : Prop where
  plain : Plain L i
  pieces : ∃ X : L.Anchor i (L.U i) (anchorMass L i),
    ∃ Y : L.Anchor i (L.V i) (anchorMass L i),
      part L (top L i) X.A = Z ∧ part L (top L i) Y.A = Z ∧
      part L (splitAt L i h) X.A ≠ part L (splitAt L i h) Y.A ∧
      ∀ A ∈ L.finalContactsAt i (L.U i),
        part L (splitAt L i h) A = part L (splitAt L i h) X.A

theorem final_cell (hf : A ∈ (L.localPlan (L.site i)).final) :
    d.Cell (L.site i).level A ∧ A ⊆ (L.site i).P :=
  (L.site i).mem_children.mp ((L.localPlan _).final_sub hf)

theorem part_contains (w : Band d (L.site i).level τ)
    (hf : A ∈ (L.localPlan (L.site i)).final) : A ⊆ part L τ A := by
  intro a ha
  rw [part_eq w (i:=i) rfl (final_cell hf).1 ha,spanAt_mem]


theorem whole (hf : A ∈ (L.localPlan (L.site i)).final) (flat : Plain L i)
    (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (hh : h ∈ Set.Ioc 0 0.07204) (ha : u ∈ A) :
    component (retained W i h) u = part L (splitAt L i h) A := by
  rw [prefix_retained W hT flat hh ((final_cell hf).2 ha)]
  exact (part_eq (window _ _ hh) (i:=i) rfl (final_cell hf).1 ha).symm

theorem Ready.located (R : Ready L i h Z) : Located L (L.site i).level (top L i) Z := by
  obtain ⟨X,_,eq,_⟩ := R.pieces
  exact ⟨i,X.A,rfl,(mem_filter.mp X.final).2,eq⟩

theorem Ready.endpoints (R : Ready L i h Z) (he : e ∈ eligible W i h Z) :
    Realized.FinalLabel (P:=L) i e := by
  obtain ⟨X,_,eq,_⟩ := R.pieces
  exact eligible_final (mem_filter.mp X.final).2 eq he

theorem Ready.route (R : Ready L i h Z)
    (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (hi : farClass L i) (full : (L.localPlan (L.site i)).Full)
    (hh : h ∈ Set.Ioc 0 0.07204) :
    Passage L i (retained W i h) (eligible W i h Z) := by
  obtain ⟨X,Y,ex,ey,ne,all⟩ := R.pieces
  have fx := (mem_filter.mp X.final).2
  have fy := (mem_filter.mp Y.final).2
  obtain ⟨a,ha⟩ := (final_cell fx).1.nonempty
  obtain ⟨b,hb⟩ := (final_cell fy).1.nonempty
  have x := whole fx R.plain W hT hh ha
  have y := whole fy R.plain W hT hh hb
  have hu : L.U i ∈ (L.step i).ends := mem_insert_self ..
  have hv : L.V i ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  refine ⟨apart W i h Z,end_joined W hT R.plain hh hu,end_joined W hT R.plain hh hv,a,b,?_,?_,?_,?_⟩
  · intro A hA
    rw [x,←all A hA]
    exact part_contains (window _ _ hh) (mem_filter.mp hA).2
  · intro Y'
    have eq : Y'.A = Y.A := (anchor_exists hi full hv).unique
      ⟨Y'.final,Y'.heavy⟩ ⟨Y.final,Y.heavy⟩
    rw [eq,y]
    exact part_contains (window _ _ hh) fy
  · have eq : spanAt (L.lowPrefix (top L i)) a = Z :=
      (part_eq (top_band L i) (i:=i) rfl (final_cell fx).1 ha).symm.trans ex
    exact top_path W hT R.plain hh ((final_cell fx).2 ha) eq
      (ey ▸ part_contains (top_band L i) fy hb)
  intro r
  apply ne
  rw [←x,←y]
  ext z
  rw [mem_component,mem_component]
  exact ⟨fun h => r.symm.trans h,fun h => r.trans h⟩

end Route
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Route.Ready.route
