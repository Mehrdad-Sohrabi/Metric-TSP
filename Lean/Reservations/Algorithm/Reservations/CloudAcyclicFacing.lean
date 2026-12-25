import Reservations.CloudAcyclicPorts
import Reservations.CloudJointLayout
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Either orientation realizes the same abstract cable and admits
all final contacts on the chosen side. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Batch
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Incidence.Plan.SiteData
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T Q : Labels (n+1)} {W : Realized L T}
  (B : Batch W) (full : ∀ R, (L.localPlan R).Full) (F : Finset (Fin L.m))
local notation "D" => B.layout full F
local notation "P" => Rotation.plan W F

theorem orient_ends (i : Fin L.m) : L.Ends i ((P).U i) ((P).W i) := by
  by_cases h : i ∈ F
  · exact .inr ⟨(Rotation.rotated W h).1,(Rotation.rotated W h).2.1⟩
  exact .inl ⟨(Orient.unchanged W h).1,(Orient.unchanged W h).2.1⟩

theorem both (l : Fin B.sites.card) :
    ∃ X Y, X ∈ L.finalContactsAt (B.pick l) ((P).U (B.pick l)) ∧
      Y ∈ L.finalContactsAt (B.pick l) ((P).W (B.pick l)) ∧
      Links ((P).W (B.pick l)) Y ((D).keepOn l) ∧
      Links ((P).U (B.pick l)) X ((D).reserveOn l) ∧
      Links X Y (B.ext full (B.pick l)) ∧
      (D).S l .on = L.finalLabels (B.pick l) ((P).U (B.pick l)) := by
  by_cases h : B.pick l ∈ F
  · rw [(Rotation.rotated W h).1,(Rotation.rotated W h).2.1]
    simp only [layout,ite_eq_left h]
    exact ⟨_,_,(B.second full l).final,(B.first full l).final,anchor_link (B.first full l),
      anchor_link (B.second full l),flip_links (B.ends full l),rfl⟩
  rw [(Orient.unchanged W h).1,(Orient.unchanged W h).2.1]
  simp only [layout,ite_eq_right h]
  exact ⟨_,_,(B.first full l).final,(B.second full l).final,anchor_link (B.second full l),
    anchor_link (B.first full l),B.ends full l,rfl⟩

theorem active_path (hT : Bands.Greedy L.priorityKey T) (l : Fin B.sites.card) :
    ConnectedEnds ((T ∩ d.F (L.site (B.pick l)).level).val +
      {(D).pair l} + {(D).keepOn l} + {(D).reserveOn l}) (B.ext full (B.pick l)) := by
  obtain ⟨_,_,x,y,k,r,e,_⟩ := B.both full F l
  exact cable_path hT (orient_ends (W:=W) F (B.pick l)) x y ((P).pair _) k r e

theorem cross (hT : Bands.Greedy L.priorityKey T)
    (a : Fin B.sites.card → Action) (Q : Labels (n+1)) (l : Fin B.sites.card)
    (contacts : ∃ Z, Joined (L.priorFrame T Q (B.active a) (B.ext full) (B.pick l)).val Z ∧
      ∀ X ∈ L.finalContactsAt (B.pick l) ((P).U (B.pick l)), X ⊆ Z) :
    ∃ X Y,
      Joined ((L.priorFrame T Q (B.active a) (B.ext full) (B.pick l)).val +
        {(D).pair l} + {(D).keepOn l}) X ∧
      Joined ((L.priorFrame T Q (B.active a) (B.ext full) (B.pick l)).val +
        {(D).pair l} + {(D).keepOn l}) Y ∧
      Links X Y ((D).reserveOn l) ∧ ∀ f ∈ (D).S l .on, Links X Y f := by
  obtain ⟨_,_,x,y,k,r,_,s⟩ := B.both full F l
  rw [s]
  exact span_contacts hT (fun _ h => mem_union_left _ (mem_union_left _ h))
    (orient_ends (W:=W) F (B.pick l)) x y ((P).pair _) k r contacts

theorem off_l (l : Fin B.sites.card) (f : Label (n+1)) (hf : f ∈ (D).S l .offLeft) :
    Links ((P).U (B.pick l)) ((P).W (B.pick l) ∪ (P).C (B.pick l)) f := by
  have cc : (P).C = L.C := W.principal
  rw [cc]
  by_cases h : B.pick l ∈ F
  · rw [(Rotation.rotated W h).1,(Rotation.rotated W h).2.1]
    simp only [layout,ite_eq_left h] at hf
    exact (mem_filter.mp hf).2
  rw [(Orient.unchanged W h).1,(Orient.unchanged W h).2.1]
  simp only [layout,ite_eq_right h] at hf
  exact (mem_filter.mp hf).2

theorem off_r (l : Fin B.sites.card) (f : Label (n+1)) (hf : f ∈ (D).S l .offRight) :
    Links ((P).W (B.pick l)) ((P).U (B.pick l) ∪ (P).C (B.pick l)) f := by
  have cc : (P).C = L.C := W.principal
  rw [cc]
  by_cases h : B.pick l ∈ F
  · rw [(Rotation.rotated W h).1,(Rotation.rotated W h).2.1]
    simp only [layout,ite_eq_left h] at hf
    exact (mem_filter.mp hf).2
  rw [(Orient.unchanged W h).1,(Orient.unchanged W h).2.1]
  simp only [layout,ite_eq_right h] at hf
  exact (mem_filter.mp hf).2

end Reservations.Assembly.Discount.Cutoff.Batch
#print axioms Reservations.Assembly.Discount.Cutoff.Batch.cross
