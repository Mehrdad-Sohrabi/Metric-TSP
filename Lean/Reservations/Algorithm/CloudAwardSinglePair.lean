import CloudAwardWitness
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Pairing at the two designations for the high-witness estimate. -/

noncomputable section
namespace Reservations.Paper.Fair.Search.Select
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2200000
set_option maxRecDepth 10500
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {j i k : J} {b d : Bool}
    {a v : A} {m n : ℕ}

namespace FairLaw
variable (H : FairLaw C μ)
include H

theorem high_collapse (R : Readable C) (q : D.SinglePair j) :
    2*C.collapse μ j = μ (fun z => ind (D.AllowedAt (C.rule z) z.x z.s q.k q.c) *
      ind (C.inSpan z (D.value q.i q.b))) := by
  have hk : D.Below (D.ht q.k) (D.value q.i q.b) :=
    fun t h => (D.top q.i q.b).1 t (q.earlier.trans_le h)
  have kn := Knows.pin C (Short.value D q.i q.b) (by decide) hk
  rw [H.single_collapse q,H.pair_coin ((R.slot q.k q.c).mul kn) (by decide)]
  apply congrArg μ
  funext z
  change _ + ind (D.FallsR (C.rule z) z.x (flip q.k z.s) (D.value q.k q.c)) *
    ind (D.FallsR (C.rule z) z.x (flip q.k z.s) (D.value q.i q.b)) = _
  rw [D.flip_lowerR _ _ _ _ hk,←D.slot_pairedR]
  exact (add_mul _ _ _).symm

theorem high_split (g : D.Regular) (R : Readable C) (q : D.SinglePair j) (b : Bool) :
    μ (fun z => ind (D.AllowedAt (C.rule z) z.x z.s q.k q.c) *
      (1 - ind (C.inSpan z (D.value q.i q.b))))/2 +
    μ (fun z => (1 - miss (D.mark q.k) z.x) * ind (C.inSpan z (D.value q.i q.b))) ≤
      C.gain μ j b := by
  have h := H.high_collapse R q
  have cap : 2*C.collapse μ j ≤
      μ (fun z => miss (D.mark q.k) z.x * ind (C.inSpan z (D.value q.i q.b))) := by
    rw [h]
    refine H.mono fun z => mul_le_mul_of_nonneg_right ?_ (ind_nonneg _)
    exact ind_imp (fun p => p.1)
  simp only [mul_sub,mul_one,sub_mul,one_mul,H.sub,←H.pick_pair R,←h]
  have hgain := H.witness_gain g R q b
  unfold Source.picked at *
  linarith only [cap,hgain]

theorem high_sign (R : Readable C) (q : D.SinglePair j) (W : Price J A)
    (known : Knows C (D.ht q.i) 700 W)
    (h0 : ∀ z, 0 ≤ W z)
    (hflip : ∀ z, z.s q.i = q.b → W z ≤ W {z with s := flip q.i z.s}) :
    2 * μ (fun z => miss (D.mark q.k) z.x * W z * ind (C.inSpan z (D.value q.i q.b))) ≤
      μ (fun z => miss (D.mark q.i) z.x * (miss (D.mark q.k) z.x * W z)) := by
  let f : Price J A := fun z => miss (D.mark q.k) z.x * W z
  let a : Price J A := fun z => ind (C.inSpan z (D.value q.i q.b))
  let s := fun z : Outcome J A => {z with s := flip q.i z.s}
  have kf : Knows C (D.ht q.i) 701 f :=
    (Knows.miss' C (Short.mark D _) (by decide)).mul known
  have ka : Knows C (D.ht q.i) 256 a := R.slot _ _
  have km := Knows.miss' C (k:=D.ht q.i) (Short.mark D q.i) (by decide)
  have one (z : Outcome J A) : 2 * (f z * a z) ≤ (f z + f (s z)) * a z := by
    by_cases h : C.inSpan z (D.value q.i q.b)
    · have p := mul_le_mul_of_nonneg_left (hflip z (D.falls_designP _ h).2)
        (miss_bounds (D.mark q.k) z.x).1
      have le : f z ≤ f (s z) := p
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [le]) (ind_nonneg _)
    simp only [a,ind_zeroP h,mul_zero,le_refl]
  have point (z : Outcome J A) :
      2 * (f z*a z + f (s z)*a (s z)) ≤
      miss (D.mark q.i) z.x * f z + miss (D.mark q.i) (s z).x * f (s z) := by
    have nonneg (u) : 0 ≤ f u := mul_nonneg (miss_bounds _ _).1 (h0 _)
    have t := one (s z)
    have eq : s (s z) = z := by simp [s,Selection.flip_flip]
    rw [eq] at t
    have bound : a z + a (s z) ≤ miss (D.mark q.i) z.x :=
      D.pair_capR _ _ _ _ (D.top _ _)
    change _ ≤ _ + miss (D.mark q.i) z.x * f (s z)
    linarith only [t,one z,mul_le_mul_of_nonneg_left bound (add_nonneg (nonneg z) (nonneg (s z)))]
  have t := H.mono point
  rw [H.mul,←H.pair_coin (kf.mul ka) (by decide),←H.pair_coin (km.mul kf) (by decide)] at t
  exact le_of_mul_le_mul_left t (by norm_num : (0:ℝ) < 2)


end FairLaw
end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.high_sign
