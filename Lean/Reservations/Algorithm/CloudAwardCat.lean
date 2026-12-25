import CloudAwardBase
import Reservations.PaperCatBoth
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Category zero under bounded local refresh

Charge the acceptance of the upper slot only when the specified witness
has not been designated. This allows the pointwise category inequality
to use the actual event instead of an explicit union bound.
-/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2100000
set_option maxRecDepth 11000
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {j i k t : J} {b d e : Bool}
    {a v : A} {m n : ℕ}

structure CatFacts (C : Source D) (μ : Mean J A) : Prop where
  single_accept : ∀ {j : J} (q : D.SinglePair j) (b : Bool) (t : J) (e : Bool),
    (t = q.k ∧ e = q.c) ∨ (t = q.i ∧ e = q.b) →
    15/128 ≤ μ (fun z => ind (C.inSpan z (D.value j b)) *
      (1 - miss (D.mark t) z.x * ind (z.s t = e)))
  extra : ∀ {j t : J} (b : Bool), D.IndepAt j t → D.Represented (D.mark j) →
    5/128 ≤ μ (fun z => miss (D.mark t) z.x * ind (C.inSpan z (D.value j b)))

namespace FairLaw
variable (H : FairLaw C μ)
include H

theorem cat_coin (j : J) (b : Bool) {f : Price J A} (hf : Knows C (D.ht j) n f)
    (hn : n ≤ 1000) (inv : ∀ z, f {z with s := Selection.flip j z.s} = f z) :
    μ (fun z => ind (z.s j = b) * f z) = μ f / 2 := by
  have h := H.pair_coin (((Knows.coin C j).map (fun a => ind (a = b))).mul hf)
    (by unfold lengthLimit;omega)
  have eq (z : Outcome J A) :
      ind (z.s j = b) * f z + ind (Selection.flip j z.s j = b) *
        f {z with s := Selection.flip j z.s} = f z := by
    rw [inv]
    cases b <;> cases he : z.s j <;> simp [ind,Selection.flip,he]
  change 2 * μ (fun z => ind (z.s j = b) * f z) = μ (fun z =>
    ind (z.s j = b) * f z + ind (Selection.flip j z.s j = b) *
      f {z with s := Selection.flip j z.s}) at h
  simp only [eq] at h
  linarith only [h]

omit H in
theorem cat_slot_flip (C : Source D) (j : J) (b : Bool) (lt : D.ht j < D.ht t)
    (z : Outcome J A) :
    ind (C.inSpan {z with s := Selection.flip t z.s} (D.value j b)) =
      ind (C.inSpan z (D.value j b)) :=
  congrArg ind (propext (D.flip_lowerR (C.rule z) z.x z.s t
    (fun l hl => (D.top j b).1 l (lt.trans_le hl))))

omit H in
theorem cat_block (C : Source D) (q : D.SinglePair j) (t : J) (e : Bool) (z : Outcome J A) :
    ind (C.inSpan z (D.value q.k q.c)) * (1 - miss (D.mark t) z.x * ind (z.s t = e)) +
      ind (C.inSpan z (D.value q.i q.b)) -
      3 * (ind (z.s q.k = q.c) * (miss (D.mark q.k) z.x * ind (C.inSpan z (D.value q.i q.b)))) +
      ind (z.s q.k = q.c) * (ind (z.s t = e) * (miss (D.mark q.k) z.x *
        (miss (D.mark t) z.x * ind (C.inSpan z (D.value q.i q.b))))) ≤
    ind (C.inSpan z (D.value q.k q.c)) + ind (C.inSpan z (D.value q.i q.b)) -
      3 * ind (C.inSpan z (D.mark j)) := by
  have eq := q.pair.trans (add_comm _ _)
  have hr : D.value q.k q.c + D.value q.i q.b ∈ C.δ.H := eq ▸ C.δ.marks j
  have prod : ind (C.inSpan z (D.mark j)) =
      ind (C.inSpan z (D.value q.k q.c)) * ind (C.inSpan z (D.value q.i q.b)) := by
    unfold Source.inSpan Source.rule
    rw [eq,D.productM z.x z.s C.δ.toDescentM _ (fun _ _ => Subset.rfl) q.c q.b q.earlier hr,
      ind_and]
  let p := ind (C.inSpan z (D.value q.k q.c))
  let s := miss (D.mark q.k) z.x * ind (z.s q.k = q.c)
  let w := miss (D.mark t) z.x * ind (z.s t = e)
  have hs : s * p = p := by
    by_cases hit : C.inSpan z (D.value q.k q.c)
    · have m := (D.slotR_iff (C.rule z) z.x z.s q.k q.c).mp hit
      simp [s,miss,ind,m.1.1,m.2]
    simp [p,ind,hit]
  have hp : p = 0 ∨ p = 1 := ind01P _
  have hw : w = 0 ∨ w = 1 := miss_ind01P _ _ _
  have bound : p*(1-w) + w ≤ 1 := by
    rcases hp with h|h <;> rcases hw with u|u <;> norm_num [h,u]
  have hit : p ≤ s := by
    rcases hp with h|h
    · rw [h]; exact mul_nonneg (miss_bounds _ _).1 (ind_nonneg _)
    rw [h,mul_one] at hs
    exact h.trans hs.symm |>.le
  have h := cat0_algP hp (ind01P (C.inSpan z (D.value q.i q.b))) (miss_ind01P _ _ _)
    hit (show s*(p*(1-w)) ≤ p by
      rw [← mul_assoc,hs]
      exact mul_le_of_le_one_right (ind_nonneg _) (sub_le_self _ (mul_nonneg
        (miss_bounds _ _).1 (ind_nonneg _)))) bound
  rw [prod]
  rw [← mul_assoc s p,hs] at h
  dsimp only [s,p,w] at h
  linarith only [h]

end FairLaw
end Reservations.Paper.Fair.Search.Select
#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.cat_block
#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.cat_coin
