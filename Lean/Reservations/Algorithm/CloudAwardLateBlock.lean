import CloudAwardLateUnion
import CloudAwardLateAway
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The partner test can be charged to two mask and designation pairs.
For early tests the original failure already has the needed orientation. -/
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
open Award
variable (H : FairLaw C μ) (g : D.Regular) (hb : ∀ i, D.Below D.n (D.raw i))
    {q : D.SinglePair j}
include H

theorem absorbed {V B : Event J A} {c : A} {r : ℝ}
    (known : Knows C (D.ht q.i) 8 B) (flip : safe q B)
    (sub : ∀ z, opp C q.k c z → B z) (price : toll μ q (fun z => B z ∧ ¬V z) ≤ r) :
    Priced C μ q V c r := by
  refine ⟨B,known,flip,?_⟩
  have h (z) : ind (unpaid C q.k c (fun w => V w ∨ B w) z) = 0 :=
    ind_zeroP fun x => x.2.2 (.inr (sub z x.2.1))
  simpa only [cost_none,h,H.unit,mul_zero,add_zero] using price

theorem early {V : Event J A} {c : A} (low : D.Below (D.ht q.i) (D.mark q.k))
    (small : D.Below (D.ht q.i) c) (sc : Short D 1 c)
    (first : cost μ none (unpaid C q.k c V) ≤ 3/128)
    (cond : cost μ (some (D.mark q.i)) (unpaid C q.k c V) ≤ 1/32) :
    Priced C μ q V c (5/128) := by
  have below := D.below_add low small
  have read : Knows C (D.ht q.i) 2 (opp C q.k c) :=
    (Award.knows_span C ((Short.mark D q.k).add sc) (by decide) below).pair
      (Award.knows_span C (Short.mark D q.k) (by decide) low) (fun p r => p ∧ ¬r)
  refine absorbed H (read.mono le_rfl (by decide)) ?_ (fun _ => id) ?_
  · intro z _ active
    exact ⟨(D.flip_lowerR (C.rule z) z.x z.s _ below).mp active.1,
      mt (D.flip_lowerR (C.rule z) z.x z.s _ low).mpr active.2⟩
  rw [toll_eq H]
  have one : μ (fun z => miss (D.mark q.k) z.x * ind (opp C q.k c z ∧ ¬V z)) ≤ 3/128 := by
    rw [cost_none] at first
    simpa only [unpaid,Award.ind_and,dry,miss] using first
  simp only [cost,wt,unpaid,dry,Award.ind_and,mul_assoc,H.mul] at cond
  simp only [miss,Award.ind_and] at one ⊢
  simp only [miss] at cond
  linarith only [one,cond]

include g hb

theorem block (mk : D.ht m < D.ht q.i) (ak : D.ht a < D.ht q.i) (ma : m ≠ a)
    (kt : D.ht q.i ≤ D.ht t) (ti : D.ht t < D.ht q.k)
    (low : D.Below (D.ht t) (D.mark q.k)) (z : D.mark q.k + D.mark t = D.value m (!u))
    (correct : t = q.i → (!e) = q.b) (v : Bool) :
    Priced C μ q (fun w => D.designPair m a u v w.x w.s) (D.value t e) (5/128) := by
  let B := fun w : Outcome J A => D.blockingPair t m e u w.x w.s
  have safeB : safe q B := by
    intro w orient h
    have ht : w.s t = !e := by
      by_cases eq : t = q.i
      · exact (congrArg w.s eq).trans (orient.trans (correct eq).symm)
      simpa only [Selection.flip,eq,↓reduceIte] using h.1.2
    exact ⟨⟨h.1.1,ht⟩,h.2.1,by simpa only [Selection.flip,(D.ht_ne mk).symm,↓reduceIte] using h.2.2⟩
  refine absorbed H ((knowBlock C t m e u).mono le_rfl (by decide)) safeB ?_ ?_
  · intro w h
    obtain ⟨ht,te,hz⟩ := hit low h
    rw [z] at hz
    exact ⟨⟨ht,te⟩,D.falls_designP _ hz⟩
  let f := fun x s => (2 - miss (D.mark q.i) x) * (miss (D.mark q.k) x *
    ind (D.blockingPair t m e u x s ∧ ¬ D.designPair m a u v x s))
  have known : Knows C 0 10 (fun w => f w.x w.s) :=
    ((knowMark C q.i).map (fun x => 2-x)).mul ((knowMark C q.k).mul
      ((knowBlock C t m e u).pair (knowDesign C m a u v) (fun p r => ind (p ∧ ¬r))))
  rw [toll,H.local_mean g hb (f:=f) known (by decide),div_le_iff₀ samples_pos]
  have eq (x) : ∑ s, f x s = miss (D.mark q.k) x *
      ∑ s, (2 - miss (D.mark q.i) x) *
        ind (D.blockingPair t m e u x s ∧ ¬D.designPair m a u v x s) := by
    simp only [f,←mul_sum]
    ring
  simp only [eq]
  linarith only [D.block_charge C.hh g (k:=q.i) (mk.trans_le kt) (ak.trans_le kt) ma ti e u v z]

end Late
end Reservations.Paper.Fair.Search.Select
#print axioms Reservations.Paper.Fair.Search.Select.Late.early
#print axioms Reservations.Paper.Fair.Search.Select.Late.block
