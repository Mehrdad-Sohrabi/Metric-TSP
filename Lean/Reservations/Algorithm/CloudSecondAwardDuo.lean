import CloudSecondAwardPoint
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


namespace Award
theorem duo_clause (C : Source D) {j m q t : J} {u v w b : Bool}
    (hd : D.Double j) (hq : D.ht q < D.ht m) (ht : D.ht t < D.ht m)
    (hA : D.mark j = D.value m u + D.value q v)
    (hB : D.mark j = D.value m (!u) + D.value t w)
    (hw : ∀ ω, (C.δ.tests C.hh ω).wit j b ⊆ {D.value m u,D.value q v}) (z : Outcome J A) :
    ind (lost C j b z) ≤ ind (dry D j z ∧ basic D m q u v z) +
      ∑ c ∈ C.δ.red j b, ind (fee C j c (basic D m q u v) z) := by
  let T := C.δ.tests C.hh z.ω
  let Δ := C.δ.pass C.hh z.ω
  have htop := D.repr_top u v hq hA
  have hx (S) (hS : S ∈ T.excl j) : D.mark m ∈ S := by
    rw [D.common_double hd htop hS]
    exact mem_insert_self ..
  by_cases yes : dry D j z
  · simp only [lost,fee,yes,true_and]
    have e := D.excl_double_repP C.hh T Δ.toDescentM Δ.hopp j b hq ht hA hB hx (hw z.ω) z.x z.s
    refine e.trans (add_le_add le_rfl (sum_le_sum ?_))
    intro c hc
    apply ind_imp
    rintro ⟨⟨h₁,h₂⟩,h₃⟩
    exact ⟨⟨D.LR_mono _ _ _ (D.bound j).le h₁,
      fun h => h₂ ((D.stableR _ _ _ (D.mark_lower j) (D.bound j).le).mp h)⟩,h₃⟩
  simp [lost,fee,yes,ind]

theorem duo (C : Source D) {j : J} (hd : D.Double j) (b : Bool)
    (hc : (D.forcedW (C.δ.red j b) j).card ≠ 2) :
    ∃ m q t : J, ∃ u v w : Bool, D.ht q < D.ht m ∧ D.ht t < D.ht m ∧ q ≠ t ∧
      D.mark j = D.value m u + D.value q v ∧ D.mark j = D.value m (!u) + D.value t w ∧
      D.forcedW (C.δ.red j b) j ⊆ {D.value m u, D.value q v} ∧
      ∀ z, ind (lost C j b z) ≤ ind (dry D j z ∧ basic D m q u v z) +
        ∑ c ∈ C.δ.red j b, ind (fee C j c (basic D m q u v) z) := by
  let h := (D.doubled C.hh hd).some
  let S := D.forcedW (C.δ.red j b) j
  by_cases left : S ⊆ h.firstPair
  · refine ⟨h.i,h.k,h.l,h.d,h.b,h.c,h.lt,h.lt',h.ne,h.left,h.right,left,
      duo_clause C hd h.lt h.lt' h.left h.right ?_⟩
    intro ω
    change (C.δ.tests C.hh ω).wit j b ⊆ h.firstPair
    simp only [Descending.tests,dite_eq_left hd]
    change h.witnesses S ω b ⊆ h.firstPair
    rw [Doubled.witnesses,ite_eq_left left]
  have right : S ⊆ h.otherPair :=
    ((h.pair_or_two C.hh (C.δ.red_two j b) (C.δ.slots j b)).resolve_left left).resolve_right hc
  have eq : D.mark j = D.value h.i (!(!h.d)) + D.value h.k h.b := by
    rw [Bool.not_not];exact h.left
  refine ⟨h.i,h.l,h.k,!h.d,h.c,h.b,h.lt',h.lt,h.ne.symm,h.right,eq,right,
    duo_clause C hd h.lt' h.lt h.right eq ?_⟩
  intro ω
  change (C.δ.tests C.hh ω).wit j b ⊆ h.otherPair
  simp only [Descending.tests,dite_eq_left hd]
  change h.witnesses S ω b ⊆ h.otherPair
  rw [Doubled.witnesses,ite_eq_right left,ite_eq_left right]

end Award

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.Award.duo

