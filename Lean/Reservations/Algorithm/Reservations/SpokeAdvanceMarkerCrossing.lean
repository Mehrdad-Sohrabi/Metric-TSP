import Reservations.SpokeAdvanceMarkerLink
import Reservations.SpokeAdvancePivotPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! The tested shore may be selected after all costly paths have been
chosen. The two orientations have the same displacement and the same
previous graph. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Marker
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
open Pivot (costly)
variable {E F : Labels (n+1)} {Z : Piece (n+1)}


theorem cut_of_crossing {m k M : ℕ} {Q : Incidence.Plan (n+1) M}
    (D : SiteData Q m k) (ok : ∀ l, D.Crossing l) : D.CutPass := by
  intro K miss hit
  let S := univ.filter fun j => D.e j ∈ cutEdges K
  have hn : S.Nonempty := by
    obtain ⟨j,hj⟩ := hit
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨j,hj,least⟩ := exists_min_image S D.site hn
  have he := (mem_filter.mp hj).2
  refine ⟨j,he,?_⟩
  by_contra! no
  have prior : ∀ f ∈ D.previous j, f ∉ cutEdges K := by
    intro f hf
    rcases Multiset.mem_add.mp hf with a|b
    · exact miss _ a
    obtain ⟨l,hl,rfl⟩ := mem_copies.mp b
    exact fun hit => (mem_filter.mp hl).2.not_ge (least l (mem_filter.mpr ⟨mem_univ _,hit⟩))
  have frame : ∀ f ∈ D.frame j, f ∉ cutEdges K := by
    intro f hf
    simp only [SiteData.frame,Multiset.mem_add,Multiset.mem_singleton] at hf
    rcases hf with (hf|rfl)|rfl
    · exact prior _ hf
    · exact no.1
    exact no.2.1
  obtain ⟨X,Y,x,y,res,disp,_⟩ := ok j
  obtain ⟨u,hu,v,hv,eq⟩ := res
  obtain ⟨p,hp,q,hq,e⟩ := disp
  have a := side frame (x p hp u hu)
  have b := (Pivot.same_side _ eq).mp no.2.2
  have c := side frame (y v hv q hq)
  exact (Pivot.same_side _ e).mpr (a.trans (b.trans c)) he

namespace Switch
variable (B : Selection W) (full : ∀ R, (L.localPlan R).Full)
  (F : Finset (Fin L.m))
local notation "D" => Orient.layout B full F

theorem cut (ok : ∀ j, (D).Crossing j) : (B.family full).CutPass := by
  intro K miss hit
  obtain ⟨j,he,h⟩ := cut_of_crossing (D) ok K miss hit
  refine ⟨j,he,?_⟩
  change W.plan.a (B.pick j) ∈ cutEdges K ∨
    (if B.pick j ∈ F then B.leftLink full j else B.rightLink full j) ∈ cutEdges K ∨
    (if B.pick j ∈ F then B.rightLink full j else B.leftLink full j) ∈ cutEdges K at h
  by_cases yes : B.pick j ∈ F
  · rw [if_pos yes,if_pos yes] at h
    exact h.imp_right Or.symm
  rw [if_neg yes,if_neg yes] at h
  exact h

theorem ordinary (j : Fin B.sites.card) (no : B.pick j ∉ F)
    (ok : (B.family full).Crossing j) : (D).Crossing j := by
  have fixed : (D).keepOn j = (B.family full).keepOn j := if_neg no
  have test : (D).reserveOn j = (B.family full).reserveOn j := if_neg no
  have labels : (D).S j = (B.family full).S j := if_neg no
  unfold SiteData.Crossing SiteData.frame
  rw [fixed,test,labels]
  exact ok

theorem swapped (j : Fin B.sites.card) (yes : B.pick j ∈ F)
    (ok : (Rotation.family B full).Crossing j) : (D).Crossing j := by
  have fixed : (D).keepOn j = (Rotation.family B full).keepOn j := if_pos yes
  have test : (D).reserveOn j = (Rotation.family B full).reserveOn j := if_pos yes
  have labels : (D).S j = (Rotation.family B full).S j := if_pos yes
  unfold SiteData.Crossing SiteData.frame
  rw [fixed,test,labels]
  exact ok

def reversals :=
  (univ.filter fun j => ¬(B.family full).Crossing j).image B.pick

theorem choose (either : ∀ j, (B.family full).Crossing j ∨ (Rotation.family B full).Crossing j) :
    ∃ F ⊆ B.sites, ∀ j, (Orient.layout B full F).Crossing j := by
  refine ⟨reversals B full,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact B.mem _
  intro j
  by_cases ok : (B.family full).Crossing j
  · refine ordinary B full _ j ?_ ok
    intro h
    obtain ⟨l,hl,eq⟩ := mem_image.mp h
    exact (mem_filter.mp hl).2 ((B.reverse.injective eq).symm ▸ ok)
  exact swapped B full _ j (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,ok⟩,rfl⟩)
    ((either j).resolve_left ok)

theorem financed (ok : ∀ j, (D).Crossing j) (sub : F ⊆ B.sites)
    (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1) :
    (∑ l, (Orient.rates B full F).gain l) ≤ tourRoom W :=
  Orient.exact_financed B full F (cut B full F ok) sub
    (fun _ _ hit => ((D).crossing_mixed ok hit).2) hn hc unit

end Switch
end Reservations.Assembly.Discount.Cutoff.Marker
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.Switch.financed
