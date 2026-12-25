import CloudSecondShade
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

namespace FairLaw
variable (H : FairLaw C μ) (g : D.Regular) (hb : ∀ i,D.Below D.n (D.raw i))
include H g hb

omit hb in
theorem guard_rec (ht : D.Top (D.ht i) a) (hs : Short D 64 a)
    {u : Price J A} (hf : Knows C (D.ht i) 128 u) (hp : ∀ x, 0 ≤ u x)
    (he : ∀ z, u {z with s := Selection.flip i z.s} = u z) :
    2 * μ (fun z => u z * ind (C.inSpan z a)) ≤
      μ (fun z => u z * miss (D.mark i) z.x * ind (C.inSpan z (a + D.value i true))) +
      μ (fun z => u z * miss (D.mark i) z.x * ind (C.inSpan z (a + D.value i false))) := by
  rw [H.pair_coin (hf.mul (Knows.pin_early C g i ht hs)) (by decide),← H.add]
  apply H.mono
  intro z
  rw [he]
  have h := mul_le_mul_of_nonneg_left (D.pair_twoR (C.rule z) z.x z.s i ht) (hp z)
  rw [← mul_assoc,mul_add,mul_add] at h
  exact h

omit hb in
theorem pin_rec (ht : D.Top (D.ht i) a) (hs : Short D 64 a)
    (hf : Knows C 0 128 (fun z => f z.x)) (hp : ∀ x, 0 ≤ f x) :
    2 * μ (fun z => f z.x * ind (C.inSpan z a)) ≤
      μ (fun z => f z.x * miss (D.mark i) z.x * ind (C.inSpan z (a + D.value i true))) +
      μ (fun z => f z.x * miss (D.mark i) z.x * ind (C.inSpan z (a + D.value i false))) := by
  rw [H.pair_coin ((hf.mono (Nat.zero_le _) le_rfl).mul (Knows.pin_early C g i ht hs))
    (by decide),← H.add]
  apply H.mono
  intro z
  have h := mul_le_mul_of_nonneg_left (D.pair_twoR (C.rule z) z.x z.s i ht) (hp z.x)
  rw [← mul_assoc,mul_add,mul_add] at h
  exact h

omit g hb in
theorem outside {t : ℕ} (ht : D.Top t a) (ho : D.owner t = none) (u : Price J A) :
    μ (fun z => u z * ind (C.inSpan z a)) = 0 := by
  simp only [Source.inSpan,ind_zeroP (D.outsideR _ _ _ ht ho),mul_zero,H.unit]

theorem child_shade (q : Shade D 16 f) (hs : Short D 64 a) (ha : a ≠ 0)
    (hl : D.Below (D.ht i) a) :
    μ (fun z => f z.x * miss (D.mark i) z.x * ind (C.inSpan z a)) ≤ 1/8 := by
  obtain ⟨t,ht⟩ := g.complete _ ha
  cases ho : D.owner t with
  | none =>
    rw [H.outside ht ho (fun z => f z.x * miss (D.mark i) z.x)];norm_num
  | some j =>
    obtain rfl := (D.owner_eq _ _).mp ho
    have hne : i ≠ j := fun e => (D.lower_top ht hl).ne (congrArg D.ht e.symm)
    have h := H.pin_cap g hb j ht hs
      (((q.knows (by decide) C (D.ht j)).mul (Knows.miss' C (Short.mark D i) (by decide))).mono
        le_rfl (by decide))
      (fun z => mul_nonneg (q.nn _) (miss_bounds _ _).1) (fun _ => rfl)
    linarith only [h,q.two (by decide) H g hb hne]

theorem nonslot_shade (q : Shade D 16 f) (hs : Short D 48 a)
    (ha : a ≠ 0) (hn : D.Nonslot a) :
    μ (fun z => f z.x * ind (C.inSpan z a)) ≤ 1/8 := by
  obtain ⟨t,ht⟩ := g.complete _ ha
  cases ho : D.owner t with
  | none => rw [H.outside ht ho (fun z => f z.x)];norm_num
  | some i =>
    obtain rfl := (D.owner_eq _ _).mp ho
    have h := H.pin_rec (f:=f) g ht (hs.mono (by decide))
      ((q.knows (by decide) C 0).mono le_rfl (by decide)) q.nn
    have p (b : Bool) := H.child_shade g hb q ((hs.add (Short.value D i b)).mono (by decide))
      (D.translate_ne hn i b) (D.translate i ht b)
    linarith only [h,p true,p false]

theorem nonslot (hs : Short D 32 a) (ha : a ≠ 0) (hn : D.Nonslot a) :
    μ (fun z => ind (C.inSpan z a)) ≤ 1/8 := by
  simpa only [one_mul] using H.nonslot_shade (f:=fun _ => 1) g hb (.inl rfl)
    (hs.mono (by decide)) ha hn

theorem nonslot_cond (hs : Short D 32 a) (ha : a ≠ 0) (hn : D.Nonslot a) (hd : Short D 8 d) :
    μ (fun z => (1-miss d z.x) * ind (C.inSpan z a)) ≤ 1/16 := by
  have e := H.nonslot_shade g hb (.inr ⟨d,hd.mono (by decide),rfl⟩) (hs.mono (by decide)) ha hn
  simp only [mul_assoc,H.mul] at e
  linarith only [e]

theorem low_shade (q : Shade D 8 f) (hs : Short D 48 a) (ha : a ≠ 0) (hn : D.Nonslot a)
    (ht : D.Top m (D.mark i)) (hl : D.Below (m+1) a) :
    μ (fun z => f z.x * miss (D.mark i) z.x * ind (C.inSpan z a)) ≤ 1/16 := by
  obtain ⟨u,hu,he,heq⟩ := q.trim ht
  have hm : m < D.n := D.lower_top ht (D.mark_below i)
  have eq := H.fresh_draw ht hm ((Short.mark D i).mono (by decide))
    ((hu.knows (by decide) C (m+1)).mul (Knows.pin C hs (by decide) hl)) (by decide)
    (fun z => congrArg₂ (· * ·) (he z.x)
      (congrArg ind (propext (Pulse.before D (.mask m) true z (k:=m+1) le_rfl hl hm C))))
  have hu' : Shade D 16 u := by
    rcases hu with rfl|⟨v,hv,rfl⟩
    · exact .inl rfl
    exact .inr ⟨v,hv.mono (by decide),rfl⟩
  have bound := H.nonslot_shade g hb hu' hs ha hn
  simp only [heq,mul_comm (u _) (miss _ _),mul_assoc]
  rw [eq]
  linarith only [bound]

end FairLaw

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.nonslot_cond
#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.low_shade

