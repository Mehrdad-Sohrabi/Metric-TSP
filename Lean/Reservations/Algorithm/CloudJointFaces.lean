import CloudJointDispatch
import CloudJointNetwork
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Selecting the active side from the same history as the forest -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Batch.Network
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Paper.Cable

set_option maxHeartbeats 620000
set_option maxRecDepth 7800
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {B : Batch W} {full : ∀ R, (L.localPlan R).Full} {h : ℝ}
  (N : B.Network full h) (hT : Bands.Greedy L.priorityKey T)
  {s : History} {p : Fin B.sites.card → Paper.Cable.Face}

structure AnchorsAt (a : Fin B.sites.card → Action) (p : Fin B.sites.card → Paper.Cable.Face) : Prop where
  number : ∀ j, (p j).1.1 = j.val
  pair : ∀ j, Names (W.plan.a (B.pick j)) (p j).1.2.1.1
  rightLink : ∀ j, Names (B.rightLink full j) (p j).1.2.1.2.1
  leftLink : ∀ j, Names (B.leftLink full j) (p j).2.1
  second : ∀ j, Names (W.plan.b (B.pick j)) (p j).1.2.1.2.2.1
  alternate : ∀ j, Names (W.plan.alt (B.pick j)) (p j).1.2.1.2.2.2
  left : ∀ j, Side (L.U (B.pick j)) (p j).1.2.2.1
  right : ∀ j, Side (L.V (B.pick j)) (p j).1.2.2.2
  side : ∀ j, (p j).2.2 = true ↔ B.pick j ∈ N.side (B.active a)

local notation "action" => Paper.Cable.read B.sites.card s

theorem orientation (ok : N.AnchorsAt action p) (j : Fin B.sites.card) :
    (Paper.Cable.live s (p j).1 && (p j).2.2) = true ↔ B.pick j ∈ N.faces action := by
  rw [Bool.and_eq_true,ok.side j,faces,mem_inter]
  apply and_congr_left
  intro _
  have site : B.pick j ∈ B.active action ↔ j ∈ activeOf action := by
    refine ⟨fun hit => ?_,fun a => mem_image_of_mem B.pick a⟩
    obtain ⟨k,hk,eq⟩ := mem_image.mp hit
    exact B.reverse.injective eq ▸ hk
  rw [site,activeOf,mem_filter]
  simp only [mem_univ,true_and,Paper.Cable.live,atEntry,ok.number j,Paper.Cable.read,
    Paper.Cable.decode]
  cases s.reverse.getD j.val (false,false) with
  | mk l r => cases l <;> cases r <;> decide

theorem oriented_faces (ok : N.AnchorsAt action p) :
    Prepared (fun j => W.plan.a (B.pick j)) ((N.play hT).data action).fixedOf
      (fun j => L.U (B.pick j)) (fun j => L.V (B.pick j)) (fun j => showSide s (p j)) := by
  constructor
  · intro j
    unfold showSide
    split <;> exact ok.number j
  · intro j
    unfold showSide
    split <;> exact ok.pair j
  · intro j
    change Names (if B.pick j ∈ N.faces action then B.leftLink full j else B.rightLink full j)
      (showSide s (p j)).2.1.2.1
    rw [showSide,if_congr (N.orientation ok j) rfl rfl]
    split
    · exact ok.leftLink j
    exact ok.rightLink j
  · intro j
    change Names (if B.pick j ∈ N.faces action then W.plan.alt (B.pick j) else W.plan.b (B.pick j))
      (showSide s (p j)).2.1.2.2.1
    rw [showSide,if_congr (N.orientation ok j) rfl rfl]
    split
    · exact ok.alternate j
    exact ok.second j
  · intro j
    change Names (if B.pick j ∈ N.faces action then W.plan.b (B.pick j) else W.plan.alt (B.pick j))
      (showSide s (p j)).2.1.2.2.2
    rw [showSide,if_congr (N.orientation ok j) rfl rfl]
    split
    · exact ok.second j
    exact ok.alternate j
  · intro j
    unfold showSide
    split <;> exact ok.left j
  intro j
  unfold showSide
  split <;> exact ok.right j

end Reservations.Assembly.Discount.Cutoff.Batch.Network
#print axioms Reservations.Assembly.Discount.Cutoff.Batch.Network.oriented_faces
