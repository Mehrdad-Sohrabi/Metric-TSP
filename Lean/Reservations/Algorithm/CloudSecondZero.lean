import CloudSecondFacts
import CloudAwardBase
import CloudSecondEarly
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Agreement tests at unrepresented marks give nonnegative gain on the compressed law. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

namespace Select

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A}

theorem FairLaw.zero_gain (H : FairLaw C μ) (g : D.Regular) {j : J}
    (hu : ¬ D.Represented (D.mark j)) (b : Bool) :
    0 ≤ C.gain μ j b := by
  obtain ⟨k,hk⟩ := g.complete _ (C.hh.nz j)
  have R : Readable C := ⟨Knows.pin_early C g⟩
  have hc : C.collapse μ j ≤
      μ (fun z => miss (D.mark j) z.x * ind (D.ExclAt (C.rule z) z.x z.s j b)) := by
    unfold Source.collapse
    cases ho : D.owner k with
    | none =>
      have e (z : Outcome J A) : ind (C.inSpan z (D.mark j)) = 0 := by
        simp [Source.inSpan,ind,D.outsideR _ _ _ hk ho]
      simp only [e,mul_zero,H.unit]
      exact H.nonneg fun _ => mul_nonneg (miss_bounds _ _).1 (ind_nonneg _)
    | some i =>
      obtain rfl := (D.owner_eq _ _).mp ho
      have s := (Short.mark D j).mono (show 2 ≤ 64 by decide)
      rw [H.pair_coin ((Knows.miss' C s (by decide)).mul (R.pin i hk s)) (by decide)]
      apply H.mono
      intro z
      have hx := D.type0_excluded _ ((C.δ.scan C.hh).agreements z.ω) z.x z.s hu hk b
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hx (miss_bounds _ _).1
  unfold Source.gain
  linarith only [hc,H.exclusion g R j b]

theorem empty_profile {j : J} (h : ¬ D.Represented (D.mark j)) (p : D.Profile j) :
    p = Profile.empty h := by
  cases p with
  | empty _ => rfl
  | single q => exact (h ⟨_,_,_,_,q.earlier,q.pair.trans (add_comm _ _)⟩).elim
  | double q => exact (h ⟨_,_,_,_,q.lt,q.left⟩).elim

theorem empty_rates (a : (C.δ.scan C.hh).Allocation) {j : J} (h : ¬D.Represented (D.mark j)) :
    lossCap a j = 1/16 ∧ gainMin a j = 0 := by
  unfold lossCap gainMin extraE extraK
  simp only [empty_profile h (a.Z j)]
  norm_num [Profile.rates,Rates.ofLayout,Rates.data,Profile.code,Selection.number]

def RepresentedBound : Prop :=
  ∀ {I J A : Type} [AddCommGroup A] [Module F A] [Fintype I] [Fintype J] [Fintype A]
    {D : System I J A}, D.Regular → (∀ i,D.Below D.n (D.raw i)) →
    ∀ (hh : D.Distinct) (P : D.Projection) (a : (P.descend.scan hh).Allocation)
    (μ : Mean J A), FairLaw (D:=D) ⟨hh,P.descend⟩ μ →
      (P.descend.scan hh).SlotCounts a.Z a.gains.numbers →
      RepresentedFacts (D:=D) ⟨hh,P.descend⟩ μ a

def UnrepresentedBound : Prop :=
  ∀ {I J A : Type} [AddCommGroup A] [Module F A] [Fintype I] [Fintype J] [Fintype A]
    {D : System I J A}, D.Regular → (∀ i,D.Below D.n (D.raw i)) →
    ∀ (hh : D.Distinct) (P : D.Projection) (a : (P.descend.scan hh).Allocation)
    (μ : Mean J A), FairLaw (D:=D) ⟨hh,P.descend⟩ μ →
      (P.descend.scan hh).SlotCounts a.Z a.gains.numbers →
      ∀ j, ¬D.Represented (D.mark j) → (⟨hh,P.descend⟩ : Source D).collapse μ j ≤ 1/16

theorem comparison_of_facts (hr : RepresentedBound) (hu : UnrepresentedBound) :
    ComparisonBound := by
  intro I J A _ _ _ _ _ D g hb hh P a μ H cnts
  have h := hr g hb hh P a μ H cnts
  constructor
  · intro j
    by_cases e : D.Represented (D.mark j)
    · exact h.loss j e
    rw [(empty_rates (C:=⟨hh,P.descend⟩) a e).1]
    exact hu g hb hh P a μ H cnts j e
  intro j b
  by_cases e : D.Represented (D.mark j)
  · exact h.gain j b e
  rw [(empty_rates (C:=⟨hh,P.descend⟩) a e).2]
  exact H.zero_gain g e b

end Select
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Select.comparison_of_facts
