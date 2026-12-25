import CloudAwardDouble
import CloudAwardStop
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Deductions 66 and 132 for the single representations with blockers -/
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

namespace FairLaw
variable (H : FairLaw C μ) (g : D.Regular)
    (hb : ∀ i, D.Below D.n (D.raw i)) (R : Readable C) (acc : AcceptFacts C μ)
    {t : J} {c : Bool}
include H g

theorem two_mark_draw (hk : D.ht i ≤ D.height (D.mark k)) (hi : D.ht t ≤ D.height (D.mark i))
    (c : Bool) :
    μ (fun z => miss (D.mark k) z.x * miss (D.mark i) z.x * ind (C.inSpan z (D.value t c))) =
      C.picked μ t c / 4 := by
  have hi' := D.height_top g (C.hh.nz i)
  have hk' := D.height_top g (C.hh.nz k)
  have lt := D.lower_top hi' (D.mark_lower i)
  have lk := D.lower_top hk' (D.mark_below k)
  have low := hi.trans (lt.le.trans hk)
  have hv : D.Below (D.height (D.mark k)+1) (D.value t c) :=
    fun u hu => (D.top t c).1 _ (by omega)
  have eq := H.fresh_draw hk' lk ((Short.mark D k).mono (by decide))
    ((Knows.miss' C (Short.mark D i) (by decide)).mul
      (Knows.pin C (Short.value D t c) (by decide) hv)) (by decide)
    (fun z => by
      rw [earlier_mask C z lk low c]
      simp only [miss,LinearMap.add_apply,D.mark_lower i _ hk,add_zero])
  rw [H.fresh_pick hi' (D.lower_top hi' (D.mark_below i)) ((Short.mark D i).mono (by decide))
    hi] at eq
  simp only [mul_assoc,eq]
  ring

include hb R acc
theorem block_counts (q : D.SinglePair j) {both : Bool}
    (B : (C.δ.scan C.hh).BlockData q both) :
    C.collapse μ j ≤ 1/16 - (if both then 132 else 66)/(4*16384*(Signed.T:ℝ)) := by
  have stop : (C.δ.scan C.hh).EitherStop q B.t B.c := fun ω => .inl (.inl (B.high ω).2)
  cases both
  · have z := H.stop_bound g hb R q B.below stop
    rw [H.two_mark_draw g B.upper B.fresh] at z
    norm_num [Signed.T]
    linarith only [z,acc.accepted B.t B.c]
  have stop' : (C.δ.scan C.hh).EitherStop q B.t (!B.c) := fun ω => .inr (.inl (B.low rfl ω).2)
  let f := fun z => ind (C.inSpan z (D.value B.t B.c)) + ind (C.inSpan z (D.value B.t (!B.c)))
  have pin (b : Bool) : Knows C (D.ht q.i) 1 (fun z => ind (C.inSpan z (D.value B.t b))) :=
    Knows.pin C (Short.value D B.t b) (by decide)
      (fun u hu => (D.top B.t b).1 u (B.below.trans_le hu))
  have hf : Knows C (D.ht q.i) 64 f :=
    ((pin B.c).pair (pin (!B.c)) (· + ·)).mono le_rfl (by decide)
  have under (z) : f z ≤ 1 := by
    have ne := C.δ.partners C.hh B.t B.c z.ω z.x z.s
    by_cases e : C.inSpan z (D.value B.t B.c)
    · have bad : ¬ C.inSpan z (D.value B.t (!B.c)) := fun he => ne ⟨e,he⟩
      simp [f,ind,e,bad]
    simp [f,ind,e]
    split <;> norm_num
  have stable (k : J) (hk : D.ht B.t < D.ht k) (z) :
      f {z with s := Selection.flip k z.s} = f z := by
    simp only [f,earlier_flip C z hk]
  have z := H.stop_general g hb R q hf under (stable _ (B.below.trans q.earlier)) (stable _ B.below)
    (fun z hk hi => by
      simp only [f,ind_zeroP (stopped C q B.below stop z hk hi),
        ind_zeroP (stopped C q B.below stop' z hk hi),add_zero])
  simp only [f,mul_add,H.add,H.two_mark_draw g B.upper B.fresh] at z
  norm_num [Signed.T]
  linarith only [z,acc.accepted B.t B.c,acc.accepted B.t (!B.c)]

end FairLaw
end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.block_counts
