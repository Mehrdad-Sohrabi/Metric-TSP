import CloudCoverOffers
import CloudCoverAnySlots
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The split-side search in the numbered wire list is exactly
the rule for purchasing the arm opposite the retained primary. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Matrix Classical Cover Multi Purchase Purchase.Offer TSPGap
set_option maxHeartbeats 1650000
set_option maxRecDepth 8050
variable {n : ℕ} {P I C : Type} [Fintype C] [Fintype I] [DecidableEq I]
  {u : P → ℕ} {d : Dir I → ℕ} {label : Edge n → ℕ} {c : Edge n → ℝ}
  {F : Offer n I P C} {B : Sheet} {a : C ≃ Fin (priceTags B).length}

namespace SlotsValid
variable (h : SlotsValid F c label u d B a)
include h

theorem mem_rule (j : C) (b : Bool) (p : Pair) :
    p ∈ (armRule (strings B) (arm (B.getD (a j).val stub) b)).2 ↔
    ∃ k, hit F j b k ∧ (code d (F.scope k).direction,(a k).val) = p := by
  have hp := h.strings_perm
  unfold Lists at hp
  simp only [armRule,List.mem_map,List.mem_filter,hp.mem_iff,mem_toList,mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨⟨k,rfl⟩,hk⟩,ep⟩
    exact ⟨k,((h j).locate b k).mp hk,ep⟩
  · rintro ⟨k,hk,rfl⟩
    exact ⟨_,⟨⟨k,rfl⟩,((h j).locate b k).mpr hk⟩,rfl⟩

theorem same (j : C) (b : Bool) :
    SameRule (armRule (strings B) (arm (B.getD (a j).val stub) b))
      (ticketRule F a d label j b) := by
  constructor
  · change (arm (B.getD (a j).val stub) b).1 = _
    rw [(h j).emit]
    cases hi : F.buy j <;> simp [face,ticketRule,hi]
  intro p
  rw [h.mem_rule]
  cases hi : F.buy j with
  | primary t e => simp [ticketRule,hit,hi]
  | extra e => simp [ticketRule,hit,hi]
  | auxiliary A =>
    simp only [ticketRule,hit,hi,List.mem_map,mem_toList,mem_filter,mem_univ,true_and]
    apply exists_congr
    intro k
    apply and_congr_right
    intro hk
    obtain ⟨e,he,_⟩ := hk
    simp [scope,he,code,Wall.Scope.direction]

def tickets : ReadTickets F a d label (slips B) where
  row i := receiptFor (strings B) (a i).val (B.getD (a i).val stub)
  all := (tags_perm a).map (fun k => receiptFor (strings B) k (B.getD k stub))
  position _ := rfl
  left j := h.same j false
  right j := h.same j true

end SlotsValid
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.SlotsValid.tickets
