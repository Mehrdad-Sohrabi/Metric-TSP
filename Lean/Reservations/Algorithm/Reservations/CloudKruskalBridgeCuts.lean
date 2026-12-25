import Reservations.CloudJointBridge
import Reservations.CloudJointMatching
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The final partition controls prefix classes and a mandatory
contact separates one anchor from the opposite final contacts. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Triangle
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Assembly Discount.Cutoff Bands.Residual RecursiveTSP.Price.Exposure
open Route
set_option maxHeartbeats 2400000
set_option maxRecDepth 9600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {R : d.Region} {i j : Fin L.m} {U V X Y Z : Piece (n+1)}
  {A S : Finset (Fin L.m)} {T : Labels (n+1)} {W : Realized L T} {pay : Fin L.m → ℝ}
  {u v : Fin (n+1)} {e : Label (n+1)}

theorem prefix_key {t : ℝ} (w : Band d (L.site i).level t)
    (hu : U ∈ (L.localPlan (L.site i)).final) (hv : V ∈ (L.localPlan (L.site i)).final)
    (same : part L t U = part L t V) :
    finalKey L (L.site i) U = finalKey L (L.site i) V := by
  let K := part L t U
  have loc : Located L (L.site i).level t K := ⟨i,U,rfl,hu,rfl⟩
  have u := part_member w (i:=i) rfl hu (show part L t U = K from rfl)
  have v := part_member w (i:=i) rfl hv same.symm
  have sub := Discount.Cutoff.final w (i:=i) rfl hu (show part L t U = K from rfl)
  exact cluster_eq (mem_cluster.mpr ⟨hv,Bypass.shore_path w (K:=K) sub (loc.connected U u V v)⟩)

theorem cut_off (hu : U ∈ (L.step i).ends) (hv : V ∈ (L.step i).ends) (ne : V ≠ U)
    (B : L.Anchor i U (anchorMass L i)) (must : Bypass.MustVisit L i U V B.A)
    (hz : Z ∈ L.contactsAt i U) (off : Z ∉ (L.localPlan (L.site i)).final)
    (hX : X ∈ L.finalContactsAt i V) :
    ¬ (graph L i Z).Reachable B.A X := by
  intro path
  let G := ((L.step i).live.erase U).erase Z
  have v : V ∈ G := mem_erase.mpr ⟨(end_separate hv ((L.avail i).C_sub
    (mem_filter.mp hz).1)).1,mem_erase.mpr ⟨ne,Bands.Region.Step.ends_sub (L.avail i) hv⟩⟩
  have x : X ∈ (L.step i).rest.erase Z := mem_erase.mpr
    ⟨fun e => off (e ▸ (mem_filter.mp hX).2),(L.localPlan _).after _ (L.in_plan i) (mem_filter.mp hX).2⟩
  have edge : (remaining (L.site i).graph G).Adj V X :=
    ⟨(mem_filter.mp (mem_filter.mp hX).1).2,v,avoid Z hu x⟩
  exact must Z hz (edge.reachable.trans (path.symm.mono (remaining_mono _ (avoid Z hu))))

end Reservations.Manuscript.Sparse.Triangle
#print axioms Reservations.Manuscript.Sparse.Triangle.prefix_key
#print axioms Reservations.Manuscript.Sparse.Triangle.cut_off
