import Reservations.SpokeAdvancePivotRow
import Reservations.SpokeAdvanceOrient
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! Arbitrary binary activation for the edge chosen at the first merge. -/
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

variable {edge : Fin L.m → Label (n+1)}

theorem same_side (e : Label (n+1)) (he : e = s(u,v)) :
    e ∉ cutEdges A ↔ (u ∈ A ↔ v ∈ A) := by
  constructor
  · intro miss
    constructor
    · intro hu
      by_contra hv
      exact miss (mem_cutEdges_iff''.mpr ⟨_,hu,_,mem_compl.mpr hv,he⟩)
    intro hv
    by_contra hu
    exact miss (mem_cutEdges_iff''.mpr ⟨_,hv,_,mem_compl.mpr hu,he.trans Sym2.eq_swap⟩)
  intro same hit
  obtain ⟨p,hp,q,hq,eq⟩ := mem_cutEdges_iff''.mp hit
  rcases Sym2.eq_iff.mp (he.symm.trans eq) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact mem_compl.mp hq (same.mp hp)
  exact mem_compl.mp hq (same.mpr hp)

def Cover (W : Realized L T) (i : Fin L.m) (h : ℝ) (e : Label (n+1))
    (U : Piece (n+1)) : Prop :=
  ∃ K, Joined (rest W i h e).val K ∧ ∀ A ∈ L.finalContactsAt i U, A ⊆ K

def swaps (W : Realized L T) (S : Finset (Fin L.m)) (h : ℝ)
    (edge : Fin L.m → Label (n+1)) :=
  S.filter fun i => ¬ Cover W i h (edge i) (L.U i)

namespace Row
variable (R : Row W S h edge) (full : ∀ R, (L.localPlan R).Full)
    (hT : Bands.Greedy L.priorityKey T)
local notation "Q" => R.selection
local notation "F" => swaps W S h edge
local notation "D" => Orient.layout (Q) full (F)
include hT

theorem cut : ((Q).family full).CutPass := by
  intro K avoid hit
  obtain ⟨j,hj⟩ := hit
  refine ⟨j,hj,?_⟩
  let i := (Q).pick j
  have hi : i ∈ S := (Q).mem j
  have P := local_active R.active hi
  obtain ⟨X,Y,jx,jy,ax,ay,bridge,_⟩ := R.link i hi
  have hu := P.member_joined W hT (mem_singleton_self i)
    (show L.U i ∈ (L.step i).ends from mem_insert_self ..)
  have hv := P.member_joined W hT (mem_singleton_self i)
    (show L.V i ∈ (L.step i).ends from mem_insert_of_mem (mem_singleton_self _))
  have left := anchor_to ((Q).first full j) (ax _)
  have right := anchor_to ((Q).second full j) (ay _)
  have pair := W.plan.pair i
  rw [W.left,W.right] at pair
  obtain ⟨p,hp,q,hq,pq⟩ := left
  obtain ⟨r,hr,s,hs,rs⟩ := right
  obtain ⟨a,ha,b,hb,ab⟩ := pair
  obtain ⟨w,hw,z,hz,wz⟩ := bridge
  by_contra! miss
  have u : p ∈ K ↔ a ∈ K :=
    side avoid (joined_mono hu (R.retained full hi) p hp a ha)
  have v : b ∈ K ↔ r ∈ K :=
    side avoid (joined_mono hv (R.retained full hi) b hb r hr)
  have x : w ∈ K ↔ q ∈ K :=
    side avoid (joined_mono jx (R.base full hi) w hw q hq)
  have y : s ∈ K ↔ z ∈ K :=
    side avoid (joined_mono jy (R.base full hi) s hs z hz)
  refine (same_side _ wz).mpr ?_ hj
  exact x.trans (((same_side _ pq).mp miss.2.2).symm.trans (u.trans
    (((same_side _ ab).mp miss.1).trans (v.trans (((same_side _ rs).mp miss.2.1).trans y)))))

theorem stable : (D).StableLabels := by
  intro j
  let i := (Q).pick j
  have hi : i ∈ S := (Q).mem j
  have P := local_active R.active hi
  by_cases r : i ∈ (F)
  · have yes : Cover W i h (edge i) (L.V i) := by
      obtain ⟨X,Y,jx,jy,_,_,_,a⟩ := R.link i hi
      rcases a with a|a
      · exact ((mem_filter.mp r).2 ⟨X,jx,a⟩).elim
      exact ⟨Y,jy,a⟩
    obtain ⟨Y,jy,all⟩ := yes
    have hv := P.member_joined W hT (mem_singleton_self i)
      (show L.V i ∈ (L.step i).ends from mem_insert_of_mem (mem_singleton_self _))
    have link : (D).reserveOn j = (Q).rightLink full j := if_pos r
    have labels : (D).S j .on = L.finalLabels i (L.V i) := by
      change (if i ∈ (F) then Rotation.allow (Q) j else (Q).allow j) .on = _
      rw [if_pos r]
      rfl
    refine ⟨L.V i,Y,joined_mono hv (R.retained full hi),joined_mono jy (R.base full hi),?_,?_⟩
    · rw [link]
      exact anchor_to ((Q).second full j) (all _ ((Q).second full j).final)
    intro f hf
    rw [labels] at hf
    obtain ⟨A,hA,hf⟩ := mem_biUnion.mp hf
    obtain ⟨u,hu,v,hv,eq⟩ := (mem_filter.mp (mem_inter.mp hf).1).2
    exact ⟨u,hu,v,all _ hA hv,eq⟩
  have yes : Cover W i h (edge i) (L.U i) := by_contra fun no => r (mem_filter.mpr ⟨hi,no⟩)
  obtain ⟨X,jx,all⟩ := yes
  have hu := P.member_joined W hT (mem_singleton_self i)
    (show L.U i ∈ (L.step i).ends from mem_insert_self ..)
  have link : (D).reserveOn j = (Q).leftLink full j := if_neg r
  have labels : (D).S j .on = L.finalLabels i (L.U i) := by
    change (if i ∈ (F) then Rotation.allow (Q) j else (Q).allow j) .on = _
    rw [if_neg r]
    rfl
  refine ⟨L.U i,X,joined_mono hu (R.retained full hi),joined_mono jx (R.base full hi),?_,?_⟩
  · rw [link]
    exact anchor_to ((Q).first full j) (all _ ((Q).first full j).final)
  intro f hf
  rw [labels] at hf
  exact final_links all hf

end Row
end Reservations.Assembly.Discount.Cutoff.Pivot
#print axioms Reservations.Assembly.Discount.Cutoff.Pivot.Row.stable
