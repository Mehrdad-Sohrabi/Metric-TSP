import CloudAwardLateOwn
import CloudAwardSingleXYZ
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Charge an event that is monotone in the lower designation once.
An uncovered failure may cost twice. -/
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
def toll (μ : Mean J A) (q : D.SinglePair j) (V : Event J A) :=
  μ (fun z => (2 - miss (D.mark q.i) z.x) * (miss (D.mark q.k) z.x * ind (V z)))

def safe (q : D.SinglePair j) (V : Event J A) :=
  ∀ z, z.s q.i = q.b → V {z with s := Selection.flip q.i z.s} → V z

def covers (C : Source D) (q : D.SinglePair j) (V : Event J A) :=
  ∀ z, fails C q.k q.c z → V z ∨ ∃ c ∈ C.δ.red q.k q.c, opp C q.k c z

def residual (C : Source D) (q : D.SinglePair j) (V : Event J A) :=
  fun z => lost C q.k q.c z ∧ ¬ V z

def target (C : Source D) (μ : Mean J A) (q : D.SinglePair j) (r : ℝ) :=
  ∀ b, r + μ (fun z => (1-miss (D.mark q.k) z.x) * ind (C.inSpan z (D.value q.i q.b)))
    ≤ C.gain μ j b

theorem safe_design (q : D.SinglePair j) (hm : D.ht m < D.ht q.i)
    (ha : D.ht a < D.ht q.i) (u v : Bool) : safe q (fun z => D.designPair m a u v z.x z.s) := by
  intro z _
  simp only [designPair,Selection.flip,(D.ht_ne hm).symm,(D.ht_ne ha).symm,↓reduceIte]
  exact id

variable (H : FairLaw C μ) {q : D.SinglePair j} {V : Event J A}
include H

theorem toll_eq (q : D.SinglePair j) (V : Event J A) :
    toll μ q V = μ (fun z => miss (D.mark q.k) z.x * ind (V z)) +
      μ (fun z => (1-miss (D.mark q.i) z.x) * (miss (D.mark q.k) z.x * ind (V z))) := by
  rw [toll,←H.add]
  exact congrArg μ (funext fun _ => by ring)

theorem target_of_toll (g : D.Regular) (hb : ∀ i, D.Below D.n (D.raw i)) (R : Readable C)
    (known : Knows C (D.ht q.i) 700 V) (flip : safe q V) {r : ℝ}
    (h : toll μ q V + 2 * cost μ none (residual C q V) ≤ 3/4 - 4*r) :
    target C μ q r := by
  intro b
  let W : Price J A := fun z => 1 - ind (V z)
  let F : Price J A := fun z => ind (D.ExclAt (C.rule z) z.x z.s q.k q.c)
  have h0 (z) : 0 ≤ W z := sub_nonneg.mpr (ind_le_one _)
  have hflip (z) (e : z.s q.i = q.b) : W z ≤ W {z with s := Selection.flip q.i z.s} :=
    sub_le_sub_left (ind_imp (flip z e)) _
  have hacc (z) : miss (D.mark q.k) z.x * W z * (1 - F z) ≤
      ind (D.AllowedAt (C.rule z) z.x z.s q.k q.c) := by
    rw [D.ind_allowedAt]
    have a := mul_nonneg (mul_nonneg (miss_bounds (D.mark q.k) z.x).1 (ind_nonneg (V z)))
      (sub_nonneg.mpr (ind_le_one (D.ExclAt (C.rule z) z.x z.s q.k q.c)))
    unfold W F
    linarith only [a]
  have bound := H.anti_xyz g R q b W F (known.map (fun P => 1 - ind P)) h0 hflip hacc
  have rem : μ (fun z => miss (D.mark q.k) z.x * W z * F z *
        (1 - ind (C.inSpan z (D.value q.i q.b)))) ≤ cost μ none (residual C q V) := by
    rw [cost_none]
    apply H.mono
    intro z
    have eq : miss (D.mark q.k) z.x * W z * F z = ind (residual C q V z) := by
      by_cases hit : V z
      · simp [W,ind,hit,residual]
      simp only [residual,lost,fails,dry,W,F,hit,not_false_eq_true,and_true,Award.ind_and,
        ind_zeroP (id : ¬ False),sub_zero,mul_one,miss]
    rw [eq]
    exact mul_le_of_le_one_right (ind_nonneg _) (sub_le_self _ (ind_nonneg _))
  have pair : μ (fun z => miss (D.mark q.k) z.x * miss (D.mark q.i) z.x) = 1/4 := by
    have x := Award.pair_cost H g hb (D.ht_ne q.earlier)
    simp only [cost_none,Award.ind_and] at x
    exact x
  have part : μ (fun z => miss (D.mark q.k) z.x * W z) +
      μ (fun z => (1-miss (D.mark q.i) z.x) * (miss (D.mark q.k) z.x * W z)) =
      3/4 - toll μ q V := by
    rw [←H.add,toll]
    have eval (z : Outcome J A) : miss (D.mark q.k) z.x * W z +
        (1-miss (D.mark q.i) z.x) * (miss (D.mark q.k) z.x * W z) =
        2 * miss (D.mark q.k) z.x - miss (D.mark q.k) z.x * miss (D.mark q.i) z.x -
        (2 - miss (D.mark q.i) z.x) * (miss (D.mark q.k) z.x * ind (V z)) := by
      unfold W;ring
    simp only [eval,H.sub,H.mul,H.fresh_mark g,pair]
    ring
  linarith only [bound,part,rem,h]

end Late
end Reservations.Paper.Fair.Search.Select
#print axioms Reservations.Paper.Fair.Search.Select.Late.target_of_toll
