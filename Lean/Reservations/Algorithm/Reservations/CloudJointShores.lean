import Reservations.CloudJointSchedule
import Reservations.SpokeAdvanceRotationBatch
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A crossing in the original and the reversed layout, allowing lower
tree links restored by the timed algorithm. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 6400
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}

local notation "ℓ" => Orient.Timed.bandNum L

namespace Selection
variable (B : Selection W) (full : ∀ R, (L.localPlan R).Full)

theorem past_lowerFrame (j : Fin B.sites.card) {f : Label (n+1)}
    (h : f ∈ (B.family full).lowerPrevious (ℓ) W.plan.b j) :
    f ∈ (B.family full).lowerFrame (ℓ) W.plan.b j :=
  Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl h)))

theorem lower_shores (j : Fin B.sites.card) {X Y : Piece (n+1)}
    (hu : Joined ((B.family full).lowerPrevious (ℓ) W.plan.b j) (L.U (B.pick j)))
    (hv : Joined ((B.family full).lowerPrevious (ℓ) W.plan.b j) (L.V (B.pick j)))
    (hx : Joined ((B.family full).lowerPrevious (ℓ) W.plan.b j) X)
    (hy : Joined ((B.family full).lowerPrevious (ℓ) W.plan.b j) Y)
    (contacts : ∀ A ∈ L.finalContactsAt (B.pick j) (L.U (B.pick j)), A ⊆ X)
    (mate : (B.second full j).A ⊆ Y)
    (between : Links X Y (B.edge (B.pick j))) :
    (B.family full).LowerCrossing (ℓ) W.plan.b j := by
  let N := (B.family full).lowerFrame (ℓ) W.plan.b j
  have sub : ∀ f ∈ (B.family full).lowerPrevious (ℓ) W.plan.b j, f ∈ N :=
    fun _ h => B.past_lowerFrame full j h
  have pair : W.plan.a (B.pick j) ∈ N :=
    Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton.mpr rfl))))
  have fixed : B.rightLink full j ∈ N := Multiset.mem_add.mpr (.inr (Multiset.mem_singleton.mpr rfl))
  have pp := W.plan.pair (B.pick j)
  rw [W.left,W.right] at pp
  have partners := joined_union_link (joined_mono hu sub) (joined_mono hv sub) pair pp
  have tube : Joined N ((L.U (B.pick j) ∪ L.V (B.pick j)) ∪ Y) := by
    apply joined_union_link partners (joined_mono hy sub) fixed
    obtain ⟨v,hv,y,hy,h⟩ := anchor_to (B.second full j) mate
    exact ⟨v,mem_union_right _ hv,y,hy,h⟩
  refine ⟨_,_,tube,joined_mono hx sub,?_,?_,?_⟩
  · obtain ⟨u,hu,x,hx,h⟩ := anchor_to (B.first full j) (contacts _ (B.first full j).final)
    exact ⟨u,mem_union_left _ (mem_union_left _ hu),x,hx,h⟩
  · obtain ⟨x,hx,y,hy,h⟩ := between
    exact ⟨y,mem_union_right _ hy,x,hx,h.trans Sym2.eq_swap⟩
  intro f hf
  obtain ⟨u,hu,x,hx,h⟩ := final_links contacts hf
  exact ⟨u,mem_union_left _ (mem_union_left _ hu),x,hx,h⟩

end Selection

namespace Rotation
theorem lower_shores (B : Selection W) (full : ∀ R, (L.localPlan R).Full)
    (j : Fin B.sites.card) {X Y : Piece (n+1)}
    (hu : Joined ((B.family full).lowerPrevious (ℓ) W.plan.b j) (L.U (B.pick j)))
    (hv : Joined ((B.family full).lowerPrevious (ℓ) W.plan.b j) (L.V (B.pick j)))
    (hx : Joined ((B.family full).lowerPrevious (ℓ) W.plan.b j) X)
    (hy : Joined ((B.family full).lowerPrevious (ℓ) W.plan.b j) Y)
    (contacts : ∀ A ∈ L.finalContactsAt (B.pick j) (L.V (B.pick j)), A ⊆ Y)
    (mate : (B.first full j).A ⊆ X)
    (between : Links X Y (B.edge (B.pick j))) :
    (family B full).LowerCrossing (ℓ) W.plan.b j := by
  let N := (family B full).lowerFrame (ℓ) W.plan.b j
  have sub : ∀ f ∈ (B.family full).lowerPrevious (ℓ) W.plan.b j, f ∈ N :=
    fun _ h => Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl h)))
  have pair : W.plan.a (B.pick j) ∈ N :=
    Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton.mpr rfl))))
  have fixed : B.leftLink full j ∈ N := Multiset.mem_add.mpr (.inr (Multiset.mem_singleton.mpr rfl))
  have pp := W.plan.pair (B.pick j)
  rw [W.left,W.right] at pp
  have partners := joined_union_link (joined_mono hu sub) (joined_mono hv sub) pair pp
  have tube : Joined N ((L.U (B.pick j) ∪ L.V (B.pick j)) ∪ X) := by
    apply joined_union_link partners (joined_mono hx sub) fixed
    obtain ⟨u,hu,x,hx,h⟩ := anchor_to (B.first full j) mate
    exact ⟨u,mem_union_left _ hu,x,hx,h⟩
  refine ⟨_,_,tube,joined_mono hy sub,?_,?_,?_⟩
  · obtain ⟨v,hv,y,hy,h⟩ := anchor_to (B.second full j) (contacts _ (B.second full j).final)
    exact ⟨v,mem_union_left _ (mem_union_right _ hv),y,hy,h⟩
  · obtain ⟨x,hx,y,hy,h⟩ := between
    exact ⟨x,mem_union_right _ hx,y,hy,h⟩
  intro f hf
  change f ∈ L.finalLabels (B.pick j) (L.V (B.pick j)) at hf
  obtain ⟨A,hA,hf⟩ := mem_biUnion.mp hf
  obtain ⟨v,hv,y,hy,h⟩ := (mem_filter.mp (mem_inter.mp hf).1).2
  exact ⟨v,mem_union_left _ (mem_union_right _ hv),y,contacts _ hA hy,h⟩

end Rotation
end Reservations.Assembly.Discount.Cutoff
