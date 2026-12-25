import CloudCoverGrouped
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The elementary cuts already determine the exact size of the
transversal. This also holds after exchanging the two sides of any
subset of groups in the displayed input. -/
noncomputable section
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset TSPGap Cover Cover.CycleTree Purchase
open scoped Classical
set_option maxHeartbeats 1550000
set_option maxRecDepth 8800

variable {n : ℕ} {I K E : Type} {G : Groups n I K}
    {A : Physical G E} {f : Physical.Sides (n := n) (I := I)}

theorem order_count [Fintype I] (hs : Spans G Set.univ) (cut : A.Elementary f) :
    Fintype.card I + 1 = n := by
  let v := Fin.last n
  let t := A.basis.tree
  let L : (Fin (n+1) → F) → Option (Option I) → F :=
    fun u a => a.elim (u v) (fun k => diff u (t k))
  have inj : Function.Injective L := by
    intro u w eq
    have h₀ : u v = w v := congrFun eq none
    have hs₀ : ∀ i, (u - w) (t i).1 = (u - w) (t i).2 := by
      intro i
      have h : diff u (t i) = diff w (t i) := congrFun eq (some i)
      exact sub_eq_sub_iff_sub_eq_sub.mp h
    funext z
    have h := A.connected hs _ hs₀ z v
    simpa only [Pi.sub_apply,h₀,sub_self,sub_eq_zero] using h
  have surj : Function.Surjective L := by
    intro b
    let y := fun x => ∑ i : Option I, b (some i)*f i x
    refine ⟨fun x => b none + (y x-y v),?_⟩
    funext k
    cases k with
    | none => exact show b none + (y v-y v) = b none by simp
    | some i =>
      change b none + (y (t i).1-y v) - (b none + (y (t i).2-y v)) = b (some i)
      have eq : y (t i).1-y (t i).2 = ∑ j : Option I, b (some j)*diff (f j) (t i) := by
        simp only [y,diff,mul_sub,sum_sub_distrib]
      have he : y (t i).1-y (t i).2 = b (some i) := by
        rw [eq];unfold Physical.Elementary at cut
        simp only [t,cut,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
      rw [← he]; ring
  have h := Fintype.card_congr (Equiv.ofBijective L ⟨inj,surj⟩)
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_option,F,ZMod.card] at h
  exact Nat.succ.inj ((pow_right_strictMono₀ (show 1 < (2:ℕ) by decide)).injective h.symm)

def turn (G : Groups n I K) (b : I → Bool) : Groups n I K where
  left i := if b i then G.right i else G.left i
  right i := if b i then G.left i else G.right i
  extra := G.extra
  repair := G.repair

theorem turn_spans (b : I → Bool) {S : Set (Fin n)} (hs : Spans G S) :
    Spans (turn G b) S := by
  induction hs with
  | singleton u => exact .singleton u
  | merge i _ _ l r m a c =>
    apply Spans.merge i a c _ _ m
    · unfold turn; dsimp; split <;> assumption
    · unfold turn; dsimp; split <;> assumption

theorem turn_loopless (b : I → Bool) (hl : G.Loopless) : (turn G b).Loopless := by
  refine ⟨?_,?_,hl.2.2⟩
  · intro i; simp only [turn]; split; exact hl.2.1 i; exact hl.1 i
  intro i; simp only [turn]; split; exact hl.1 i; exact hl.2.1 i

theorem turn_cheapest (b : I → Bool) {c : Edge n → ℝ} (hc : G.Cheapest c) :
    (turn G b).Cheapest c := by
  intro i
  cases h : b i <;> simp only [turn,h,ite_true,Bool.false_eq_true,ite_false]
  · exact hc i
  exact (hc i).symm

theorem turn_physical [Fintype I] [Fintype K] (b : I → Bool) (c : Edge n → ℝ) :
    (turn G b).physical c = G.physical c := by
  simp only [Groups.physical,←sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  cases h : b i <;> simp [turn,h,add_comm]

end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.order_count
