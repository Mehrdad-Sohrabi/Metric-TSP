import CloudSecondAward
import CloudSecondMeanMask
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Homogeneous mask intersections and optional inhomogeneous equations. -/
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


def ValidAt (D : System I J A) (j : J) (d : Option A) :=
  ∀ a, d = some a → a ≠ 0 ∧ a ≠ D.mark j

include H g hb

theorem dry_cost (hd : Good D d) {j : J} (hj : ValidAt D j d) :
    cost μ d (dry D j) = 1 / 2 := by
  let f (x : Mask A) := wt d x * miss (D.mark j) x
  change μ (fun z => f z.x) = _
  rw [H.mask_eq g hb (f:=f) ((hd.knows C 0).mul
    (Knows.miss' C (Short.mark D j) (by decide))) (by decide)]
  have eq := D.miss_mean 0 (D.mark j)
  rw [D.fair_mark C.hh g.complete j] at eq
  cases d with
  | none =>
    simp only [f,wt,one_mul]
    linarith only [eq]
  | some a =>
    obtain ⟨ha,haj⟩ := hj a rfl
    have pair := D.fair_pairP g.complete ((hd a rfl).below hb) (D.mark_below j)
      ha (C.hh.nz _) haj
    have expand (x : Mask A) : f x = 2*(miss (D.mark j) x - miss a x * miss (D.mark j) x) := by
      simp only [f,wt]; ring
    rw [funext expand,D.E_mul,D.E_sub,pair]
    linarith only [eq]

theorem pair_cost {i j : J} (hij : i ≠ j) :
    cost μ none (fun z => dry D i z ∧ dry D j z) = 1/4 := by
  rw [cost_none]
  simp only [ind_and]
  change μ (fun z => miss (D.mark i) z.x * miss (D.mark j) z.x) = _
  rw [H.mask_eq g hb (f:=fun x => miss (D.mark i) x * miss (D.mark j) x)
    ((Knows.miss' C (Short.mark D i) (by decide)).mul
    (Knows.miss' C (Short.mark D j) (by decide))) (by decide)]
  exact D.fair_two C.hh g.complete hij

theorem pair_le (hd : Good D d) {i j : J} (hij : i ≠ j) :
    cost μ d (fun z => dry D i z ∧ dry D j z) ≤ 1/4 := by
  cases d with
  | none => exact (pair_cost H g hb hij).le
  | some a =>
    simp only [cost,ind_and]
    let f (x : Mask A) := wt (some a) x * (miss (D.mark i) x * miss (D.mark j) x)
    change μ (fun z => f z.x) ≤ _
    rw [H.mask_eq g hb (f:=f) ((hd.knows C 0).mul
      ((Knows.miss' C (Short.mark D i) (by decide)).mul
      (Knows.miss' C (Short.mark D j) (by decide)))) (by decide)]
    have h := D.E_halving_two g.complete (D.mark_below i) (D.mark_below j)
      ((hd a rfl).below hb)
    rw [D.fair_two C.hh g.complete hij] at h
    have expand (x : Mask A) : f x = 2*(miss (D.mark i) x * miss (D.mark j) x -
        miss (D.mark i) x * miss (D.mark j) x * miss a x) := by simp only [f,wt]; ring
    rw [funext expand,D.E_mul,D.E_sub,D.fair_two C.hh g.complete hij]
    linarith only [h]

theorem triple_cost (hd : Good D d) {i j k : J} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hx : D.mark k ≠ D.mark i + D.mark j) :
    cost μ d (fun z => (dry D i z ∧ dry D j z) ∧ dry D k z) ≤ 1/8 := by
  simp only [cost,ind_and]
  let f (x : Mask A) := miss (D.mark i) x * miss (D.mark j) x * miss (D.mark k) x
  change μ (fun z => wt d z.x * f z.x) ≤ _
  rw [H.mask_eq g hb (f:= fun x => wt d x * f x) ((hd.knows C 0).mul
    (((Knows.miss' C (Short.mark D i) (by decide)).mul
    (Knows.miss' C (Short.mark D j) (by decide))).mul
    (Knows.miss' C (Short.mark D k) (by decide)))) (by decide)]
  have eq : D.E 0 f = 1/8 := D.fair_three C.hh g.complete hij hik hjk hx
  cases d with
  | none => simp only [wt,one_mul,eq,le_refl]
  | some a =>
    have h := D.E_halving_three g.complete (D.mark_below i) (D.mark_below j) (D.mark_below k)
      ((hd a rfl).below hb)
    change D.E 0 f / 2 ≤ D.E 0 (fun x => f x * miss a x) at h
    have expand (x : Mask A) : wt (some a) x * f x = 2*(f x - f x * miss a x) := by
      simp only [wt]; ring
    rw [funext expand,D.E_mul,D.E_sub]
    linarith only [eq,h]

theorem triple_halving (i j k : J) :
    cost μ none (fun z => dry D i z ∧ dry D j z) / 2 ≤
      cost μ none (fun z => (dry D i z ∧ dry D j z) ∧ dry D k z) := by
  simp only [cost_none,ind_and]
  let f (x : Mask A) := miss (D.mark i) x * miss (D.mark j) x
  have know : Knows C 0 2 (fun z => f z.x) :=
    (Knows.miss' C (Short.mark D i) (by decide)).mul (Knows.miss' C (Short.mark D j) (by decide))
  change μ (fun z => f z.x) / 2 ≤ μ (fun z => f z.x * miss (D.mark k) z.x)
  rw [H.mask_eq g hb (f:=f) know (by decide),
    H.mask_eq g hb (f:=fun x => f x * miss (D.mark k) x)
      (know.mul (Knows.miss' C (Short.mark D k) (by decide))) (by decide)]
  exact D.E_halving_two g.complete (D.mark_below i) (D.mark_below j) (D.mark_below k)

theorem quad_halving (i j k l : J) :
    cost μ none (fun z => (dry D i z ∧ dry D j z) ∧ dry D k z) / 2 ≤
      cost μ none (fun z => ((dry D i z ∧ dry D j z) ∧ dry D k z) ∧ dry D l z) := by
  simp only [cost_none,ind_and]
  let f (x : Mask A) := miss (D.mark i) x * miss (D.mark j) x * miss (D.mark k) x
  have know : Knows C 0 3 (fun z => f z.x) :=
    ((Knows.miss' C (Short.mark D i) (by decide)).mul
      (Knows.miss' C (Short.mark D j) (by decide))).mul (Knows.miss' C (Short.mark D k) (by decide))
  change μ (fun z => f z.x) / 2 ≤ μ (fun z => f z.x * miss (D.mark l) z.x)
  rw [H.mask_eq g hb (f:=f) know (by decide),
    H.mask_eq g hb (f:=fun x => f x * miss (D.mark l) x)
      (know.mul (Knows.miss' C (Short.mark D l) (by decide))) (by decide)]
  exact D.E_halving_three g.complete (D.mark_below i) (D.mark_below j) (D.mark_below k) (D.mark_below l)

end Award

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.Award.triple_cost
