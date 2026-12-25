import CloudAwardBase
import Reservations.PaperThirtyFiveAll
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A fresh equation in the count 35 comparison

Average the product of the stopping event with two mask equations.
One equation can be removed by a single local refresh. The other is
controlled either by slot acceptance or by the homogeneous estimate.
-/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {j i k t v : J} {b c : Bool}
    {d : A}

structure ZeroFacts (C : Source D) (μ : Mean J A) : Prop where
  zero_mass : ∀ {j : J} (b : Bool) {d : A}, Short D 6 d → D.ZeroRow j d →
    (¬D.Represented (D.mark j) → ∀ mm, D.Top (D.ht mm) (D.mark j) →
      D.mark mm ≠ d + D.mark j) →
    1/32 ≤ μ (fun z => miss d z.x * ind (C.inSpan z (D.value j b)))

structure Stop35Facts (C : Source D) (μ : Mean J A) : Prop where
  stop_bound : ∀ {j t : J} {c : Bool} (q : D.SinglePair j), D.ht t < D.ht q.i →
    (C.δ.scan C.hh).EitherStop q t c →
    4*C.collapse μ j + μ (fun z => miss (D.mark q.k) z.x * miss (D.mark q.i) z.x *
      ind (C.inSpan z (D.value t c))) ≤ 1/4

theorem ZeroFacts.zero_slot (zero : ZeroFacts C μ) (j : J) (b : Bool) (k : J) (c : Bool) :
    1/32 ≤ μ (fun z => miss (D.value k c) z.x * ind (C.inSpan z (D.value j b))) := by
  have hh := C.hh
  have h : D.ZeroRow j (D.value k c) := by
    refine ⟨fun l hl => (D.top k c).1 l ((D.bound k).trans_le hl),D.slot_neP k c,
      fun i _ e => hh.sep i k c e.symm,?_⟩
    rintro ⟨i,v,a,d,_,eq⟩
    exact D.two_slots_neP hh i v k a d c eq.symm
  apply zero.zero_mass b ((Short.value _ _ _).mono (by decide)) h
  intro _ mm ht he
  have eq : D.value k c = D.mark j + D.mark mm := by
    rw [he,add_comm (D.value k c),← add_assoc,double_zero,zero_add]
  have top : D.Top (D.ht mm) (D.value k c) := by
    rw [eq]
    exact D.top_add_belowP ht (D.mark_lower mm)
  obtain rfl := D.inj (D.unique_top (D.top k c) top)
  apply hh.sep j k (!c)
  exact add_left_cancel (show D.value k c + D.mark j = D.value k c + D.value k (!c) from
    he.symm.trans (D.partner k c).symm)

namespace FairLaw
variable (H : FairLaw C μ)
include H

theorem free_cost (g : D.Regular) (acc : AcceptFacts C μ) (t : J) (c : Bool)
    (fresh : D.ht t ≤ D.height (D.mark i)) :
    1/32 ≤ μ (fun z => miss (D.mark i) z.x * ind (C.inSpan z (D.value t c))) := by
  have ht := D.height_top g (C.hh.nz i)
  have bound := D.lower_top ht (D.mark_below i)
  rw [H.fresh_pick ht bound ((Short.mark _ _).mono (by decide)) fresh]
  linarith only [acc.accepted t c]

theorem fresh_count (g : D.Regular) (st : Stop35Facts C μ) (q : D.SinglePair j)
    (below : D.ht t < D.ht q.i) (stop : (C.δ.scan C.hh).EitherStop q t c)
    (fresh : D.ht t ≤ D.height (D.mark v)) (low : D.Below (D.height (D.mark v)) d)
    (hd : Short D 6 d)
    (same : ∀ x, miss (D.mark q.k) x * miss (D.mark q.i) x = miss (D.mark v) x * miss d x)
    (cost : 1/32 ≤ μ (fun z => miss d z.x * ind (C.inSpan z (D.value t c)))) :
    C.collapse μ j ≤ 1/16 - 35/(4*16384*(Signed.T:ℝ)) := by
  have top := D.height_top g (C.hh.nz v)
  have hn := D.lower_top top (D.mark_below v)
  have hv : D.Below (D.height (D.mark v)+1) (D.value t c) :=
    fun l hl => (D.top t c).1 l (by omega)
  have pin := Knows.pin C (Short.value _ t c) (by decide) hv
  have F := (Knows.miss' C hd (by decide)).mul pin
  have draw := H.fresh_draw top hn ((Short.mark _ _).mono (by decide)) F (by decide) (by
    intro z
    have eq : C.inSpan {z with x := z.x + D.test (D.height (D.mark v))} (D.value t c) ↔
        C.inSpan z (D.value t c) :=
      Pulse.before D (.mask (D.height (D.mark v))) true z le_rfl hv hn C
    simp only [eq,miss,LinearMap.add_apply,low _ le_rfl,add_zero])
  have h := st.stop_bound q below stop
  simp only [same,mul_assoc] at h
  rw [draw] at h
  norm_num [Signed.T]
  linarith only [h,cost]

theorem count35_lower (g : D.Regular) (acc : AcceptFacts C μ) (st : Stop35Facts C μ)
    (q : D.SinglePair j) (hi : D.height (D.mark q.i) < D.height (D.mark q.k))
    (hr : D.Represented (D.mark q.i)) :
    C.collapse μ j ≤ 1/16 - 35/(4*16384*(Signed.T:ℝ)) := by
  have S := C.δ.scan_shapes C.hh g.complete
  obtain ⟨t,c,ht,stop⟩ := (C.δ.scan C.hh).blocker C.hh g S hr q.b
  have hn := D.lower_top (D.height_top g (C.hh.nz q.i)) (D.mark_lower q.i)
  have low : D.Below (D.height (D.mark q.k)) (D.mark q.i) :=
    fun l hl => (D.height_top g (C.hh.nz q.i)).1 l (hi.trans_le hl)
  exact H.fresh_count g st q (ht.trans_lt hn) (fun ω => Or.inr (stop ω))
    (ht.trans hi.le) low ((Short.mark _ _).mono (by decide)) (fun _ => rfl)
    (H.free_cost g acc t c ht)

end FairLaw
end Reservations.Paper.Fair.Search.Select
#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.count35_lower
