import Reservations.CloudCyclePolicy
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The screened wall tests

The last test quantifies over every admissible cut before the retained
ancestor filter. Its monetary amount is computed at the actual family.
The two-source check is repeated with no retained strict ancestor. -/
noncomputable section
namespace Reservations.Laminar.WallAudit.Checked
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadTripod
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n}
  (L M : d.Schedules hx) (hc : IsMetric c) {K₀ : Finset (Label n)}
  (hK : IsKruskal (-c) K₀) (r : Fin n) (m : Finset (Fin n) → ℝ)
  (B : Finset (Fin n) → Prop) {D : Finset (Fin n)}

variable (loss : Finset (Fin n) → Prop)
local notation "𝕗" => portionAt (T:=T) C L hc hK

def fullStop (R : d.Region) (a b : Fin R.children.card) : Prop :=
  cutSum x R.P - 2 ≤ flexTotal hn C 𝕗 r B R.P R a b ∧
  ¬ ∃ I, Witness.admissible (d:=d) hn r (fun _ => False) R.P I ∧
    Witness.shortfall (x:=x) R.P (Witness.amount (T:=T) hn C L hc hK r B R a b) I

theorem fullStop_pass (R : d.Region) (a b : Fin R.children.card)
    (h : fullStop (T:=T) hn C L hc hK r B R a b) :
    Witness.stop (T:=T) hn C L hc hK r B R a b := by
  refine ⟨h.1,?_⟩
  rintro ⟨I,⟨left,_,right⟩,short⟩
  exact h.2 ⟨I,⟨left,fun _ _ _ no => False.elim no,right⟩,short⟩

def rule (due : Finset (Fin n) → Prop) (enable other : RetRule n)
    (pick : (Finset (Fin n) → Prop) → (P : d.Region) →
     Fin P.children.card → Fin P.children.card → Prop) : RetRule n := fun A D =>
  let B := aboveKeep A D
  due D ∧ ((enable B D ∧ RuleI hn C 𝕗 r B D) ∨ (enable B D ∧ other B D) ∨
    ∃ S : WallSplit C D, pick B S.R S.a S.a' ∧
      fullStop (T:=T) hn C L hc hK r B S.R S.a S.a')

def fires (S : WallSplit C D) (rem : Bool) (incoming : ℝ) : Prop :=
  let a := enabled (r ∉ D) (cutSum x D - 2) (poles M S.R).card rem incoming 0
  (a.2.1 → second (T:=T) hn C L hc hK r (aboveKeep (fun _ => False) D) D) ∧
  ((a.1 ∧ first (T:=T) hn C L hc hK r B D) ∨
  (a.2.1 ∧ second (T:=T) hn C L hc hK r B D) ∨
  (a.2.2 ∧ fullStop (T:=T) hn C L hc hK r B S.R S.a S.a'))

def wall : RetRule n := fun K D =>
  loss D ∧ cutSum x D ≤ 4 ∧ ∃ S : WallSplit C D, selected C M S ∧
    fires (T:=T) hn C L M hc hK r (aboveKeep K D) S (decide (D ∉ M.removals)) (m D)

local notation "𝕨" => wall (T:=T) hn C L M hc hK r m loss

theorem local_wall : (𝕨).Local := by
  intro A A' D h
  unfold wall
  rw [aboveKeep_congr h]

private theorem chain_eq {F : Family n} {P Q : Finset (Fin n) → Prop}
    (h : ∀ E ∈ F.sets, P E ↔ Q E)
    (w : Finset (Fin n) → ℝ) (p : F.Node) :
    F.chain P w p = F.chain Q w p := by
  have eq : F.chainNext P w = F.chainNext Q w :=
    funext fun a => Family.chainNext_congr_keep (h _ a.property)
  simp only [Family.chain,Family.chainSeq,eq]

private theorem flex_eq {P Q : Finset (Fin n) → Prop}
    (h : ∀ E ∈ (ofBands d hn).sets, P E ↔ Q E) (D : Finset (Fin n))
    (R : d.Region) (u v : Fin R.children.card) :
    flexDirs hn C 𝕗 r P D R u v = flexDirs hn C 𝕗 r Q D R u v := by
  ext i
  rw [flexDirs,flexDirs,mem_filter,mem_filter]
  simp only [starOf,chain_eq h]

private theorem sides_eq {P Q : Finset (Fin n) → Prop}
    (h : ∀ E ∈ (ofBands d hn).sets, P E ↔ Q E) (D I : Finset (Fin n)) :
    Witness.admissible (d:=d) hn r P D I ↔ Witness.admissible (d:=d) hn r Q D I := by
  unfold Witness.admissible
  apply and_congr Iff.rfl
  apply and_congr _ Iff.rfl
  exact forall_congr' fun E => forall_congr' fun he => forall_congr' fun _ =>
    imp_congr_left (h E he)

theorem within_wall : (𝕨).Within (ofBands d hn).sets := by
  intro A A' D _ eq
  have hh : ∀ E ∈ (ofBands d hn).sets, aboveKeep A D E ↔ aboveKeep A' D E := by
    intro E he
    exact or_congr Iff.rfl (or_congr (and_congr_right fun lt => eq E he lt) Iff.rfl)
  simp only [wall,fires,first,second,fits,fullStop,Witness.shortfall,Witness.amount,flexTotal,flexIn,
    flex_eq (T:=T) hn C L hc hK r hh,sides_eq hn r hh]

end Reservations.Laminar.WallAudit.Checked
#print axioms Reservations.Laminar.WallAudit.Checked.within_wall
