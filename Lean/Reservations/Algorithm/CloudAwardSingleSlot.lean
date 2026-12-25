import CloudAwardSingleRates
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A supplementary opposite test gives the sharpened conditional estimate. -/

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


open SelectiveScan
variable {Z : D.Family} {N : J → Totals}


structure SlotBounds (C : Source D) (μ : Mean J A) : Prop where
  separated : ∀ {i k : J} (b : Bool), i ≠ k → D.Represented (D.mark i) →
    D.NoComplement i k → D.NoLowerPair i k →
    7/128 ≤ μ (fun z => (1 - miss (D.mark k) z.x) * ind (C.inSpan z (D.value i b)))
  special : ∀ {i k : J} (p : D.SinglePair i) (b : Bool), i ≠ k →
    D.mark p.k + D.mark p.i ∈ C.δ.red i b →
    7/128 ≤ μ (fun z => (1 - miss (D.mark k) z.x) * ind (C.inSpan z (D.value i b)))

theorem slot_special (C : Source D) (g : D.Regular) (rep : D.Represented (D.mark i))
    (rep' : D.Represented (D.mark k)) (slot : ∃ t e, D.mark i + D.mark k = D.value t e)
    (supp : (C.δ.scan C.hh).Supplement i k b) (nc : ¬D.NoComplement i k) :
    ∃ p : D.SinglePair i, D.mark p.k + D.mark p.i ∈ C.δ.red i b := by
  obtain ⟨p⟩ := Descending.single_of_repr (D.noncomp_or_single C.hh g slot rep' nc) rep
  exact ⟨p,by rw [D.slot_special_eq C.hh slot nc p]; exact supp nc (fun _ => 0)⟩

theorem SlotBounds.conditional (B : SlotBounds C μ) (g : D.Regular) (ik : i ≠ k)
    (rep : D.Represented (D.mark i)) (rep' : D.Represented (D.mark k))
    (slot : ∃ t e, D.mark i + D.mark k = D.value t e)
    (supp : (C.δ.scan C.hh).Supplement i k b) :
    7/128 ≤ μ (fun z => (1 - miss (D.mark k) z.x) * ind (C.inSpan z (D.value i b))) := by
  by_cases nc : D.NoComplement i k
  · exact B.separated b ik rep nc (D.slot_nolower C.hh g slot rep')
  obtain ⟨p,mem⟩ := slot_special C g rep rep' slot supp nc
  exact B.special p b ik mem

namespace FairLaw
variable (H : FairLaw C μ)
include H

theorem uniform22 (g : D.Regular) (R : Readable C) (acc : AcceptFacts C μ)
    (B : SlotBounds C μ) (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (early : (C.δ.scan C.hh).EarlyTests q) (late : PostedPrices C μ q)
    (hr : D.Represented (D.mark q.k)) (lower : D.Represented (D.mark q.i))
    (slot : ∃ t f, D.mark q.k + D.mark q.i = D.value t f)
    (upper : (C.δ.scan C.hh).Supplement q.k q.i q.c)
    (orient : ¬D.Complementary q → ∀ ω, D.Oriented q ((C.δ.scan C.hh).tests ω)) :
    Late.target C μ q (22/256) := by
  by_cases post : ∃ ω, D.hgG (C.δ.tests C.hh ω) q.k q.i q.c ≠ 0
  · apply late post
    by_cases comp : D.Complementary q
    · have nc := fun h => (D.no_comp_iff q).mp h comp
      exact Or.inr (Or.inr (Or.inr ⟨le_rfl,slot_special C g hr lower slot upper nc⟩))
    exact Or.inr (Or.inr (Or.inl ⟨orient comp,Or.inr ⟨le_rfl,comp⟩⟩))
  push Not at post
  exact fun b => H.free_plus g R acc q hl early post b
    (B.conditional g (D.ht_ne q.earlier) hr lower slot upper)

end FairLaw
end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.uniform22
