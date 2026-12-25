import CloudAwardLateOwn
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A postponed translate away from both witness tops. The designation
at its top is still fresh, so both witness savings survive. -/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2300000
set_option maxRecDepth 11000
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {n : ℕ}
    {j t m a : J} {e u v : Bool} {y : A} {f : Price J A}
namespace Late
variable (H : FairLaw C μ) (g : D.Regular) (hb : ∀ i, D.Below D.n (D.raw i))
include H g hb

theorem outside {l : J} (tj : D.ht t < D.ht j) (lt : D.ht l < D.ht t)
    (ma : m ≠ a) (hx : D.mark l ≠ D.mark j + D.mark t) (u v : Bool) :
    μ (fun z => miss (D.mark j) z.x * miss (D.mark t) z.x *
      ind (¬ D.designPair m a u v z.x z.s) * miss (D.mark l) z.x) ≤ 5/64 := by
  let F := fun x s => miss (D.mark j) x * miss (D.mark t) x *
    ind (¬ D.designPair m a u v x s) * miss (D.mark l) x
  have k : Knows C 0 7 (fun z => F z.x z.s) :=
    (((knowMark C j).mul (knowMark C t)).mul ((knowDesign C m a u v).map
      (fun p => ind (¬p)))).mul (knowMark C l)
  rw [H.local_mean g hb (f:=F) k (by decide),div_le_iff₀ samples_pos]
  let Q := fun x => miss (D.mark j) x * miss (D.mark t) x * miss (D.mark l) x
  have avg (x : Mask A) : ∑ s, F x s ≤
      samples J * Q x - (3*samples J/8) * (Q x * miss (D.mark m) x) -
      (3*samples J/8) * (Q x * miss (D.mark a) x) := by
    have part (s) : F x s = Q x * (1-ind (D.designPair m a u v x s)) := by
      by_cases h : D.designPair m a u v x s <;>
        simp [F,Q,h,ind]
    simp only [part,←mul_sum,sum_sub_distrib,sum_oneP,D.design_xor ma]
    have q0 : 0 ≤ Q x := mul_nonneg (mul_nonneg (miss_bounds _ _).1
      (miss_bounds _ _).1) (miss_bounds _ _).1
    have p := mul_nonneg (mul_nonneg q0 (samples_pos (J:=J)).le)
      (sub_nonneg.mpr (miss_bounds (D.mark m + D.mark a) x).2)
    linarith only [p]
  have eval := D.ev_mono 0 (fun _ => fair) D.n avg
  have mean : D.E 0 Q = 1/8 :=
    D.fair_three C.hh g.complete (D.ht_ne tj) (D.ht_ne (lt.trans tj)) (D.ht_ne lt) hx
  have h (i : J) : D.E 0 Q / 2 ≤ D.E 0 (fun x => Q x * miss (D.mark i) x) :=
    D.E_halving_three g.complete (D.mark_below j) (D.mark_below t) (D.mark_below l) (D.mark_below i)
  change D.E 0 _ ≤ D.E 0 _ at eval
  rw [D.E_sub,D.E_sub,D.E_mul,D.E_mul,D.E_mul,mean] at eval
  rw [mean] at h
  linarith only [eval,mul_le_mul_of_nonneg_left (h m) (samples_pos (J:=J)).le,
    mul_le_mul_of_nonneg_left (h a) (samples_pos (J:=J)).le]

variable (R : Readable C)
include R

theorem away (tj : D.ht t < D.ht j) (low : D.Below (D.ht t) (D.mark j))
    (mt : D.ht m < D.ht t) (at' : D.ht a < D.ht t) (ma : m ≠ a)
    (nm : ¬ D.Top (D.ht m) (D.mark j + D.mark t))
    (na : ¬ D.Top (D.ht a) (D.mark j + D.mark t)) (e u v : Bool) :
    Award.cost μ none (unpaid C j (D.value t e) (fun z => D.designPair m a u v z.x z.s)) ≤
      5/256 := by
  let y := D.mark j + D.mark t
  let G : Price J A := fun z => miss (D.mark j) z.x * miss (D.mark t) z.x *
    ind (¬D.designPair m a u v z.x z.s)
  have kg : Knows C 0 6 G := ((knowMark C j).mul (knowMark C t)).mul
    ((knowDesign C m a u v).map (fun p => ind (¬p)))
  have pos (z) : 0 ≤ G z :=
    mul_nonneg (mul_nonneg (miss_bounds _ _).1 (miss_bounds _ _).1) (ind_nonneg _)
  have sy : Short D 64 y := ((Short.mark D j).add (Short.mark D t)).mono (by decide)
  have lt : D.Below (D.ht t) y := D.below_add low (D.mark_lower t)
  have nz : y ≠ 0 := fun h => D.ht_ne tj (C.hh.inj (add_right_cancel (h.trans (double_zero _).symm)))
  let B : Price J A := fun z => G z * ind (C.inSpan z y)
  have bound : 2 * μ B ≤ 5/64 := by
    obtain ⟨l,top⟩ := g.complete y nz
    cases ho : D.owner l with
    | none =>
      have notin (z : Outcome J A) : ind (C.inSpan z y) = 0 :=
        ind_zeroP (D.outsideR (C.rule z) z.x z.s top ho)
      simp only [B,notin,mul_zero,H.unit]
      norm_num
    | some r =>
      obtain rfl := (D.owner_eq _ _).mp ho
      have mr : m ≠ r := fun h => nm (h.symm ▸ top)
      have ar : a ≠ r := fun h => na (h.symm ▸ top)
      have hx : D.mark r ≠ D.mark j + D.mark t := by
        intro h
        have bad : D.test (D.ht r) (D.mark j + D.mark t) = 1 := top.2
        rw [←h,D.mark_lower r _ le_rfl] at bad
        exact zero_ne_one bad
      refine le_trans (cap H R top sy (kg.mono (Nat.zero_le _) le_rfl) (by decide) pos ?_)
        (outside H g hb tj (D.lower_top top lt) ma hx u v)
      intro z
      simp only [G,designPair,Selection.flip,mr,ar,↓reduceIte]
  have kt : Knows C (D.ht t) 7 B := (kg.mono (Nat.zero_le _) le_rfl).mul (knowSpan C lt sy)
  have ctr := coin H (!e) kt (by decide) (fun z => by
    simp only [B,G,flip_span C lt,designPair,Selection.flip,(D.ht_ne mt).symm,(D.ht_ne at').symm,
      ↓reduceIte])
  rw [Award.cost_none]
  refine le_trans (b:=μ (fun z => B z * ind (z.s t = !e))) (H.mono ?_) ?_
  · intro z
    by_cases h : unpaid C j (D.value t e) (fun w => D.designPair m a u v w.x w.s) z
    · obtain ⟨ht,te,hz⟩ := hit low h.2.1
      have hj : z.x (D.mark j) = 0 := h.1
      rw [ind_oneP h]
      have n : ¬D.designPair m a u v z.x z.s := h.2.2
      simp [B,G,ind,miss,hj,ht,n,y,hz,te]
    rw [ind_zeroP h]
    exact mul_nonneg (mul_nonneg (pos z) (ind_nonneg _)) (ind_nonneg _)
  linarith only [ctr,bound]

end Late
end Reservations.Paper.Fair.Search.Select
#print axioms Reservations.Paper.Fair.Search.Select.Late.away
