import CloudSecondGate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option linter.unusedSectionVars false

open scoped Classical
namespace Select
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D}


variable {μ : Mean J A}

variable {i j k l : J} {a d : A} {n m : ℕ} {f : Mask A → ℝ}

variable {b c e : Bool}

namespace FairLaw
variable (H : FairLaw C μ) (g : D.Regular) (hb : ∀ i,D.Below D.n (D.raw i))
include H g hb


theorem rare_average (q : Shade D 8 f) (hlk : D.ht l < D.ht k)
    (he : a+D.value i b+D.value k c = D.value l e) (hz : D.mark l = D.mark i + D.mark k)
    (hm : D.Top m (D.mark i)) :
    μ (fun z => f z.x * miss (D.mark i) z.x * miss (D.mark k) z.x *
      (screen D i k l (low C k z) * D.cnt (low C k z) a i k)) ≤
      μ (fun z => f z.x * miss (D.mark i) z.x * miss (D.mark k) z.x) := by
  let w := fun z : Outcome J A => f z.x * miss (D.mark i) z.x * miss (D.mark k) z.x
  have hw (z) : 0 ≤ w z :=
    mul_nonneg (mul_nonneg (q.nn _) (miss_bounds _ _).1) (miss_bounds _ _).1
  let L := fun z => ind (C.inSpan z (D.mark l))
  let Q := D.value l e + D.mark i
  have h := H.mono fun z => mul_le_mul_of_nonneg_left (screen_count C hlk he hz hm z) (hw z)
  refine h.trans ?_
  by_cases hlt : D.ht l < m
  · have top : D.Top m Q := D.top_add_lt (D.top l e) hm hlt
    have pre : 2 * μ (fun z => w z * L z * ind (C.inSpan z Q)) ≤ μ (fun z => w z * L z) := by
      have pos (z) := mul_nonneg (hw z) (show 0 ≤ L z from ind_nonneg _)
      cases ho : D.owner m with
      | none =>
        rw [H.outside top ho (fun z => w z * L z),mul_zero]
        exact H.nonneg pos
      | some j =>
        obtain rfl := (D.owner_eq _ _).mp ho
        have hm' : D.Below (D.ht j) (D.mark l) := fun t ht => D.mark_lower l _ (hlt.le.trans ht)
        have km (i : J) := Knows.miss' (k:=D.ht j) C (Short.mark D i) (by decide)
        have kw : Knows C (D.ht j) 3 w :=
          ((q.knows (by decide) C (D.ht j)).mul (km i)).mul (km k)
        refine (H.pin_cap g hb j top (((Short.value D l e).add (Short.mark D i)).mono (by decide))
          ((kw.mul (Knows.pin C (Short.mark D l) (by decide) hm')).mono le_rfl (by decide)) pos
          (fun z => congrArg (w z * ·) (congrArg ind (propext (Pulse.before D (.coin j) true z
            (k:=D.ht j) le_rfl hm' (D.bound j).le C))))).trans ?_
        exact H.mono fun z => mul_le_of_le_one_right (pos z) (miss_bounds _ _).2
    have ex (z : Outcome J A) :
        w z * (1 - L z + 2 * L z * ind (C.inSpan z Q)) =
          w z - w z * L z + 2 * (w z * L z * ind (C.inSpan z Q)) := by ring
    simp only [ite_eq_left hlt]
    change μ (fun z => w z * (1 - L z + 2 * L z * ind (C.inSpan z Q))) ≤ μ w
    rw [funext ex,H.add,H.sub,H.mul]
    linarith only [pre]
  simp only [ite_eq_right hlt,add_zero]
  exact H.mono (fun z => mul_le_of_le_one_right (hw z) (sub_le_self _ (ind_nonneg _)))

omit hb in
theorem screened (q : Shade D 8 f) (hki : D.ht k < D.ht i) (hs : Short D 32 a)
    (ht : D.Top (D.ht i) a) (hk : ∀ b, D.Top (D.ht k) (a+D.value i b)) (l : J) :
    4 * μ (fun z => f z.x * ind (C.inSpan z a)) ≤
      μ (fun z => f z.x * miss (D.mark i) z.x * miss (D.mark k) z.x *
        (screen D i k l (low C k z) * D.cnt (low C k z) a i k)) := by
  let u := fun z : Outcome J A => f z.x * screen D i k l (low C k z)
  let v := fun z : Outcome J A => u z * miss (D.mark i) z.x
  have hu (z) : 0 ≤ u z := mul_nonneg (q.nn _) (ind_nonneg _)
  have ku : Knows C (D.ht k) 5 u :=
    (q.knows (by decide) C (D.ht k)).mul (screen_known C i k l)
  have e (z : Outcome J A) : f z.x * ind (C.inSpan z a) = u z * ind (C.inSpan z a) := by
    by_cases hp : C.inSpan z a
    · simp only [u,screen_pass C hki ht hk l z hp,mul_one]
    simp only [ind_zeroP hp,mul_zero]
  rw [funext e]
  have h1 := H.guard_rec g ht (hs.mono (by decide)) (ku.mono hki.le (by decide))
    hu (fun z => by simp only [u,low_flip C hki.le])
  have kv : Knows C (D.ht k) 6 v := ku.mul (Knows.miss' C (Short.mark D i) (by decide))
  have h2 (b : Bool) := H.guard_rec g (hk b) ((hs.add (Short.value D i b)).mono (by decide))
    (kv.mono le_rfl (by decide)) (fun z => mul_nonneg (hu z) (miss_bounds _ _).1)
    (fun z => by simp only [v,u,low_flip C (le_refl (D.ht k))])
  have h3 (b c : Bool) (z : Outcome J A) :
      a + D.value i b + D.value k c ∈ low C k z ↔ C.inSpan z (a+D.value i b+D.value k c) :=
    (D.stableR _ _ _ (D.translate k (hk b) c) (D.bound k).le).symm
  have split (z : Outcome J A) :
      f z.x * miss (D.mark i) z.x * miss (D.mark k) z.x *
        (screen D i k l (low C k z) * D.cnt (low C k z) a i k) =
      v z * miss (D.mark k) z.x * ind (C.inSpan z (a+D.value i true+D.value k true)) +
      v z * miss (D.mark k) z.x * ind (C.inSpan z (a+D.value i true+D.value k false)) +
      v z * miss (D.mark k) z.x * ind (C.inSpan z (a+D.value i false+D.value k true)) +
      v z * miss (D.mark k) z.x * ind (C.inSpan z (a+D.value i false+D.value k false)) := by
    simp only [u,v,cnt,h3]
    ring
  rw [funext split,H.add,H.add,H.add]
  unfold v at *
  linarith only [h1,h2 true,h2 false]

theorem rare (q : Shade D 8 f) (hki : D.ht k < D.ht i) (hs : Short D 32 a)
    (ht : D.Top (D.ht i) a) (hk : ∀ b, D.Top (D.ht k) (a+D.value i b))
    (he : a+D.value i b+D.value k c = D.value l e) (hz : D.mark l = D.mark i + D.mark k)
    (hm : D.Top m (D.mark i)) :
    μ (fun z => f z.x * ind (C.inSpan z a)) ≤ 1/16 := by
  have h1 := H.screened g q hki hs ht hk l
  have h2 := H.rare_average g hb q (D.hlk_of i k l (hk b) he) he hz hm
  have h3 := q.two (by decide) H g hb (fun h => hki.ne (congrArg D.ht h.symm))
  linarith only [h1,h2,h3]

end FairLaw

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.rare
