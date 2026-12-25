import Reservations.SpokeAdvanceMatchedWires
import Reservations.SpokeAdvanceBypassPieces
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
At the split there can be final contacts in a third piece. Reintroduce
the costly original edges up to the first one joining the two anchors.
The two shores just then contain every contact, with all contacts of at
least one member together on its own shore.
-/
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


theorem component_eq (E : Labels (n+1)) (u : Fin (n+1)) :
    component E u = spanAt E u := by
  ext a
  rw [mem_component,spanAt_mem] <;> rfl

theorem erase_split (he : e ∈ F)
    (links : Links (component (E ∪ F.erase e) u) (component (E ∪ F.erase e) v) e) :
    component (E ∪ F) u ⊆ component (E ∪ F.erase e) u ∪ component (E ∪ F.erase e) v := by
  let G := E ∪ F.erase e
  have ins : insert e G = E ∪ F := by rw [show G = E ∪ F.erase e from rfl,←union_insert,insert_erase he]
  intro w hw
  by_cases hu : (support G.val).Reachable u w
  · exact mem_union_left _ (mem_component.mpr hu)
  have r : (support (insert e G).val).Reachable w u := by
    rw [ins]
    exact (mem_component.mp hw).symm
  obtain ⟨p,hp,q,eq⟩ := leave r (fun y => hu y.symm)
  obtain ⟨a,ha,b,hb,link⟩ := links
  have h : (support G.val).Reachable w p := mem_component.mp hp
  rcases Sym2.eq_iff.mp (eq.symm.trans link) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact mem_union_left _ (mem_component.mpr ((mem_component.mp ha).trans h.symm))
  exact mem_union_right _ (mem_component.mpr ((mem_component.mp hb).trans h.symm))

/-- The prefix may be thinned to a subgraph. This allows arbitrary
edge tie-breaking, provided that the known contacts are joined. -/
theorem lock_shore {U V : Piece (n+1)} (hU : U ∈ (L.step i).ends)
    (hV : V ∈ (L.step i).ends) (ne : V ≠ U)
    (X : L.Anchor i U (anchorMass L i)) (vis : MustVisit L i U V X.A)
    (thin : E ⊆ L.lowPrefix (top L i)) (hu : u ∈ X.A)
    (hB : A ∈ L.finalContactsAt i (V))
    (inB : A ∈ shores d (L.site i).level (component E u)) :
    ∀ C ∈ L.finalContactsAt i (U),
      C ∈ shores d (L.site i).level (component E u) := by
  let K := component E u
  let H := shores d (L.site i).level K
  have fx := (mem_filter.mp X.final).2
  have sub : K ⊆ part L (top L i) X.A := by
    rw [part_eq (top_band L i) (i:=i) rfl (final_cell fx).1 hu]
    rw [←component_eq]
    exact Route.sub thin u
  have inX : X.A ∈ H := mem_image.mpr ⟨u,center E u,vertex_eq (final_cell fx).1 hu⟩
  have fin : H ⊆ (L.localPlan (L.site i)).final :=
    (image_mono (vertex d (L.site i).level) sub).trans (Cutoff.final (top_band L i) (i:=i) rfl fx rfl)
  have rest : H ⊆ (L.step i).rest := fin.trans ((L.localPlan _).after _ (L.in_plan i))
  have conn : Spokes.PieceBudget.Connected (link c (top L i)) H := by
    dsimp only [H,K]
    rw [component_eq]
    exact Cutoff.connected d _ E (thin.trans (filter_subset _ _)) u
  intro C hC
  by_contra off
  let G := ((L.step i).live.erase (U)).erase C
  have incl : H ⊆ G := by
    intro B hY
    exact mem_erase.mpr ⟨fun e => off (e ▸ hY),mem_erase.mpr
      ⟨(end_separate hU (rest hY)).1.symm,(L.step i).rest_sub (rest hY)⟩⟩
  have rC := (L.localPlan _).after _ (L.in_plan i) (mem_filter.mp hC).2
  have v : V ∈ G := mem_erase.mpr ⟨(end_separate hV rC).1,mem_erase.mpr
    ⟨ne,Bands.Region.Step.ends_sub (L.avail i) hV⟩⟩
  have edge : (remaining (L.site i).graph G).Adj (V) A :=
    ⟨(mem_filter.mp (mem_filter.mp hB).1).2,v,incl inB⟩
  exact vis C (L.final_sub _ _ hC)
    (edge.reachable.trans (shore_path (top_band L i) (K:=K) incl (conn A inB X.A inX)))

theorem lock_component (hi : farClass L i) (full : (L.localPlan (L.site i)).Full)
    (X : L.Anchor i (L.U i) (anchorMass L i))
    (thin : E ⊆ L.lowPrefix (top L i)) (hu : u ∈ X.A)
    (hB : A ∈ L.finalContactsAt i (L.V i))
    (inB : A ∈ shores d (L.site i).level (component E u)) :
    ∀ C ∈ L.finalContactsAt i (L.U i),
      C ∈ shores d (L.site i).level (component E u) :=
  lock_shore (mem_insert_self ..) (mem_insert_of_mem (mem_singleton_self _))
    (L.avail i).adj.ne.symm X (Bypass.left hi full X) thin hu hB inB

end Reservations.Assembly.Discount.Cutoff.Pivot
#print axioms Reservations.Assembly.Discount.Cutoff.Pivot.lock_component
