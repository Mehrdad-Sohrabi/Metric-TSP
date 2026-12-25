import CloudSecondAwardOutcome
import CloudAwardPair
import CloudAwardEmptyZero
import CloudAwardCat
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Slot acceptance under the bounded refresh law, including the strengthened
conditional estimates used by the joint gain and collapse calculations. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9800
set_option linter.unusedSectionVars false


open scoped Classical
namespace Select
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A}

namespace Award
variable {d : Option A} {E G : Event J A} (H : FairLaw C μ) (g : D.Regular)
    (hb : ∀ i, D.Below D.n (D.raw i))


variable {j k : J}
include H g hb

theorem represented (j : J) (b : Bool) (hr : D.Represented (D.mark j)) :
    ForcedResult C μ j b := by
  by_cases hd : D.Double j
  · by_cases hc : (D.forcedW (C.δ.red j b) j).card = 2
    · exact forced H g hb hd b hc
    exact duo_result H g hb hd b hc
  obtain ⟨p⟩ := Descending.single_of_repr hd hr
  exact single_result H g hb p b

theorem zero_mass (b : Bool) {d : A} (hd : Short D 6 d) (h : D.ZeroRow j d)
    (exc : ¬D.Represented (D.mark j) → ∀ mm,
      D.Top (D.ht mm) (D.mark j) → D.mark mm ≠ d + D.mark j) :
    1/32 ≤ μ (fun z => miss d z.x * ind (C.inSpan z (D.value j b))) := by
  by_cases hr : D.Represented (D.mark j)
  · exact (show (1:ℝ)/32 ≤ 5/128 by norm_num).trans ((represented H g hb j b hr).2.2.2.1 d hd h)
  exact unrep_zero H g hb b hd h hr (exc hr)

theorem extra {t : J} (b : Bool) (h : D.IndepAt j t) (hr : D.Represented (D.mark j)) :
    5/128 ≤ μ (fun z => miss (D.mark t) z.x * ind (C.inSpan z (D.value j b))) :=
  (represented H g hb j b hr).2.2.2.2 t h

theorem accept_unrep (j : J) (b : Bool) (hu : ¬D.Represented (D.mark j)) :
    9/64 ≤ C.picked μ j b := by
  have le := unrep_loss H g hb (narrow_none D) j b hu
  have eq := slot_id H g hb (narrow_none D).good (j:=j) (by simp [ValidAt]) b
  rw [cost_none] at eq
  change 2 * C.picked μ j b = _ at eq
  linarith only [le,eq]

theorem accept (j : J) (b : Bool) : 15/128 ≤ C.picked μ j b := by
  by_cases hr : D.Represented (D.mark j)
  · have le := (represented H g hb j b hr).1
    have eq := slot_id H g hb (narrow_none D).good (j:=j) (by simp [ValidAt]) b
    rw [cost_none] at eq
    change 2 * C.picked μ j b = _ at eq
    linarith only [le,eq]
  exact (show (15:ℝ)/128 ≤ 9/64 by norm_num).trans (accept_unrep H g hb j b hr)

theorem conditional_unrep (j l : J) (b : Bool) (h : l ≠ j)
    (hu : ¬D.Represented (D.mark j)) :
    9/128 ≤ μ (fun z => (1 - miss (D.mark l) z.x) * ind (C.inSpan z (D.value j b))) := by
  have le := unrep_loss H g hb (narrow_mark D l) j b hu
  linarith only [le,conditional_id H g hb j l b h]

theorem conditional (j l : J) (b : Bool) (h : l ≠ j) :
    3/64 ≤ μ (fun z => (1 - miss (D.mark l) z.x) * ind (C.inSpan z (D.value j b))) := by
  by_cases hr : D.Represented (D.mark j)
  · have le := (represented H g hb j b hr).2.1 l h
    linarith only [le,conditional_id H g hb j l b h]
  exact (show (3:ℝ)/64 ≤ 9/128 by norm_num).trans (conditional_unrep H g hb j l b h hr)

theorem sharp_rep_Z (b : Bool) (h : j ≠ k) (rep : D.Represented (D.mark j))
    (nc : D.NoComplement j k) (nl : D.NoLowerPair j k) :
    7/128 ≤ μ (fun z => (1 - miss (D.mark k) z.x) * ind (C.inSpan z (D.value j b))) := by
  have le := (represented H g hb j b rep).2.2.1 k h.symm nc nl
  linarith only [le,conditional_id H g hb j k b h.symm]

theorem accepted : AcceptFacts C μ :=
  ⟨accept H g hb,accept_unrep H g hb,
    fun j b k => conditional H g hb j k b,fun j b k => conditional_unrep H g hb j k b⟩

theorem category : CatFacts C μ :=
  ⟨fun p => single_accept H g hb p,fun b => extra H g hb b⟩

end Award

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.Award.accepted
#print axioms Reservations.Paper.Fair.Search.Select.Award.category
#print axioms Reservations.Paper.Fair.Search.Select.Award.sharp_rep_Z
#print axioms Reservations.Paper.Fair.Search.Select.Award.zero_mass
