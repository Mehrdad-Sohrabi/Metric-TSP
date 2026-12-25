import CloudAwardLoss
import CloudSecondMeanMask
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Saving from one or two earlier blocking slots -/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2000000
set_option maxRecDepth 10500
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {j i k : J} {b d : Bool}
    {a v : A} {m n : ℕ}

variable {t : J} {c : Bool}

theorem stop_out (C : Source D) (z : Outcome J A) (hl : D.ht t < D.ht k)
    (hs : D.Stops (C.δ.tests C.hh z.ω) k b t c)
    (p : C.inSpan z (D.value k b)) : ¬ C.inSpan z (D.value t c) := by
  have hp := (D.slotR_iff _ _ _ _ _).mp p
  have allow : D.AllowedAt (C.rule z) z.x z.s k b := by
    rw [← hp.2]
    exact hp.1
  intro h
  rcases hs with hs|hs
  · exact D.blocks_out _ ⟨hl,hs⟩ z.x z.s b h allow
  have low : D.Below (D.ht k) (D.value t c) := fun u hu => (D.top t c).1 u (hl.trans_le hu)
  exact allow.2.2.2.1 _ hs ((D.stableR _ z.x z.s low (D.bound k).le).mp h)

theorem stopped (C : Source D) (q : D.SinglePair j) (below : D.ht t < D.ht q.i)
    (stop : (C.δ.scan C.hh).EitherStop q t c) (z : Outcome J A)
    (hk : C.inSpan z (D.value q.k q.c)) (hi : C.inSpan z (D.value q.i q.b)) :
    ¬ C.inSpan z (D.value t c) := by
  rcases stop z.ω with hs|hs
  · exact stop_out C z (below.trans q.earlier) hs hk
  exact stop_out C z below hs hi

theorem earlier_flip (C : Source D) (z : Outcome J A) (lt : D.ht i < D.ht k) (b : Bool) :
    ind (C.inSpan {z with s := Selection.flip k z.s} (D.value i b)) =
      ind (C.inSpan z (D.value i b)) :=
  congrArg ind (propext (D.flip_lowerR (C.rule z) z.x z.s k (a:=D.value i b)
    (fun u hu => (D.top i b).1 u (lt.trans_le hu))))

namespace FairLaw
variable (H : FairLaw C μ) (g : D.Regular) (hb : ∀ i,D.Below D.n (D.raw i)) (R : Readable C)
include H g hb

theorem pair_miss (ne : k ≠ i) :
    μ (fun z => miss (D.mark k) z.x * miss (D.mark i) z.x) = 1/4 := by
  refine (H.mask_eq (f:=fun x => miss (D.mark k) x * miss (D.mark i) x) g hb
    ((Knows.miss' C (Short.mark D k) (by decide)).mul
      (Knows.miss' C (Short.mark D i) (by decide))) (by decide)).trans ?_
  exact D.fair_two C.hh g.complete ne

include R
theorem stop_general (q : D.SinglePair j) {f : Price J A}
    (hf : Knows C (D.ht q.i) 64 f)
    (under : ∀ z, f z ≤ 1)
    (first : ∀ z, f {z with s := Selection.flip q.k z.s} = f z)
    (second : ∀ z, f {z with s := Selection.flip q.i z.s} = f z)
    (stop : ∀ z, C.inSpan z (D.value q.k q.c) → C.inSpan z (D.value q.i q.b) → f z = 0) :
    4*C.collapse μ j + μ (fun z => miss (D.mark q.k) z.x * miss (D.mark q.i) z.x * f z) ≤ 1/4 := by
  have h₁ := H.pin_cap g hb q.k (D.top q.k q.c) ((Short.value D q.k q.c).mono (by decide))
    ((((R.slot q.i q.b).mul (hf.map (1 - ·))).mono q.earlier.le (by decide)))
    (fun z => mul_nonneg (ind_nonneg _) (sub_nonneg.mpr (under z)))
    (fun z => by simp only [first,earlier_flip C z q.earlier])
  have h₂ := H.pin_cap g hb q.i (D.top q.i q.b) ((Short.value D q.i q.b).mono (by decide))
    (((Knows.miss' C (Short.mark D q.k) (by decide)).mul
      (hf.map (1 - ·))).mono le_rfl (by decide))
    (fun z => mul_nonneg (miss_bounds _ _).1 (sub_nonneg.mpr (under z)))
    (fun z => by simp only [second])
  have eq (z : Outcome J A) :
      ind (C.inSpan z (D.value q.i q.b)) * (1 - f z) * ind (C.inSpan z (D.value q.k q.c)) =
      ind (C.inSpan z (D.value q.k q.c)) * ind (C.inSpan z (D.value q.i q.b)) := by
    by_cases hk : C.inSpan z (D.value q.k q.c)
    · by_cases hi : C.inSpan z (D.value q.i q.b)
      · rw [stop z hk hi,sub_zero,mul_one,mul_comm]
      simp [ind_zeroP hi]
    simp [ind_zeroP hk]
  have e₁ (z : Outcome J A) :
      ind (C.inSpan z (D.value q.i q.b)) * (1 - f z) * miss (D.mark q.k) z.x =
      miss (D.mark q.k) z.x * (1 - f z) * ind (C.inSpan z (D.value q.i q.b)) := by ring
  have e₂ (z : Outcome J A) :
      miss (D.mark q.k) z.x * (1 - f z) * miss (D.mark q.i) z.x =
      miss (D.mark q.k) z.x * miss (D.mark q.i) z.x -
      miss (D.mark q.k) z.x * miss (D.mark q.i) z.x * f z := by ring
  simp only [eq,e₁] at h₁
  simp only [e₂,H.sub,H.pair_miss g hb (k:=q.k) (i:=q.i) (fun h => q.earlier.ne (congrArg D.ht h.symm))] at h₂
  rw [H.single_collapse q]
  linarith only [h₁,h₂]

theorem stop_bound (q : D.SinglePair j) (below : D.ht t < D.ht q.i)
    (stop : (C.δ.scan C.hh).EitherStop q t c) :
    4*C.collapse μ j + μ (fun z => miss (D.mark q.k) z.x * miss (D.mark q.i) z.x *
      ind (C.inSpan z (D.value t c))) ≤ 1/4 := by
  have low : D.Below (D.ht q.i) (D.value t c) := fun u hu => (D.top t c).1 u (below.trans_le hu)
  exact H.stop_general g hb R q
    ((Knows.pin C (Short.value D t c) (by decide) low).mono le_rfl (by decide))
    (fun z => by unfold ind; split <;> norm_num)
    (fun z => earlier_flip C z (below.trans q.earlier) c) (fun z => earlier_flip C z below c)
    (fun z hk hi => ind_zeroP (stopped C q below stop z hk hi))

end FairLaw
end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.stop_bound
