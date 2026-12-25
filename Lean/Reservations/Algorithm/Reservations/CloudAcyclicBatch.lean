import Reservations.CloudAcyclicFacing
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Assemble the dynamic purchases, active-cable paths, and test cuts
into the variable-slot replay certificate. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Batch
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Incidence.Plan.SiteData
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  (B : Batch W) (full : ∀ R, (L.localPlan R).Full) (F : Finset (Fin L.m))
local notation "D" => B.layout full F
local notation "P" => Rotation.plan W F

theorem progressive (hT : Bands.Greedy L.priorityKey T)
    (primary : ∀ i ∈ B.sites, L.Principal i)
    (a : Fin B.sites.card → Action) (Q : Labels (n+1))
    (frame : Realized.FrameData (T:=T) Q (B.active a) (B.ext full))
    (contacts : ∀ l, a l = .on →
      ∃ Z, Joined (L.priorFrame T Q (B.active a) (B.ext full) (B.pick l)).val Z ∧
        ∀ X ∈ L.finalContactsAt (B.pick l) ((P).U (B.pick l)), X ⊆ Z)
    (lev : Fin L.m → ℕ)
    (hle : ∀ {i j}, (L.site i).level ≤ (L.site j).level → lev i ≤ lev j)
    (hlt : ∀ {i j}, (L.site i).level < (L.site j).level → lev i < lev j) :
    ((D).rebuild W (B.active a) (B.ext full) Q).Progressive
      W lev a (B.active a) (B.ext full) Q where
  greedy := hT
  level_le := hle
  level_lt := hlt
  cover := (D).cover_of_card B.card
  full_anchors := by
    intro i hi
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
    exact ⟨l,(mem_filter.mp hl).2,rfl⟩
  primary := fun l => primary _ (B.mem l)
  orbit := fun l => orient_ends (W:=W) F (B.pick l)
  area := fun l => congrFun W.principal (B.pick l)
  base := by
    intro e h hz he
    exact Multiset.mem_add.mpr (.inl (mem_val.mpr (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨Multiset.mem_toFinset.mpr h,hz⟩,he⟩)))
  extra := by
    intro j hj e h
    refine Multiset.mem_add.mpr (.inr (Multiset.mem_sum.mpr ⟨(D).ord j,mem_univ _,?_⟩))
    change e ∈ (W.leftover (B.active a) (B.ext full) ((D).ord j)).val
    rw [Realized.leftover,ite_eq_right hj]
    exact h
  original := by
    intro j hj
    simp only [rebuild,Realized.row,ite_eq_left hj,Slot.original,W.left,W.right,W.principal,
      and_self]
  slots := by
    intro j hj
    simp only [rebuild,Realized.row,ite_eq_right hj,and_self]
  frame := frame
  live := fun l _ => B.active_path full F hT l
  cross := fun l hl => B.cross full F hT a Q l (contacts l hl)
  left := by
    intro l hl f h
    rw [hl] at h
    exact B.off_l full F l f h
  right := by
    intro l hl f h
    rw [hl] at h
    exact B.off_r full F l f h

end Reservations.Assembly.Discount.Cutoff.Batch
#print axioms Reservations.Assembly.Discount.Cutoff.Batch.progressive
