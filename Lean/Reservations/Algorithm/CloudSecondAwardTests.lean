import CloudSecondAwardPartner
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Classification of all opposite tests of a single representation or
of a double whose witnesses come from the same representation. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9800
set_option linter.unusedSectionVars false


open scoped Classical
namespace Select
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A}

namespace Award
variable {d : Option A} {E G : Event J A} (H : FairLaw C μ) (g : D.Regular)
    (hb : ∀ i, D.Below D.n (D.raw i))


variable {j m q t : J} {u v w b : Bool} {a : A}

theorem double_ordinary (C : Source D) (hA : D.mark j = D.value m u + D.value q v)
    (hB : D.mark j = D.value m (!u) + D.value t w) (ha : a ∈ C.δ.red j b) :
    a ≠ D.mark m + D.mark q := by
  obtain ⟨r,e,_,rfl⟩ := C.δ.slots _ _ _ ha
  intro h
  have h' : D.mark m = D.value q v + D.value t w := by
    rw [← D.partner m u,← sum_cancelP (hA.trans (add_comm _ _)),
      ← sum_cancelP (hB.trans (add_comm _ _)),add_add_add_comm,double_zero,zero_add]
  apply D.two_slots_neP C.hh t q r w (!v) e
  rw [h,h',←D.partner q v,add_add_add_comm,double_zero,zero_add]

include H g hb

theorem single_tariff (p : D.SinglePair j) (ha : a ∈ C.δ.red j b) :
    Tariff C μ j p.k p.i p.c p.b a := by
  have he := p.pair.trans (add_comm _ _)
  have ht := D.repr_top p.c p.b p.earlier he
  obtain ⟨r,e,hr,rfl⟩ := C.δ.slots _ _ _ ha
  rcases lt_trichotomy (D.ht p.k) (D.ht r) with h|h|h
  · exact high_tariff H g hb ht p.earlier h hr _ _ _
  · obtain rfl := D.inj h.symm
    by_cases hc : e = p.c
    · subst e
      exact waived H (.inr (sum_cancelP he))
    rw [bool_neP hc] at ha ⊢
    exact partner_tariff H g hb p.earlier he p.single
      (C.δ.lone _ _ _ _ _ p.earlier he p.single _ ha)
  have eq : D.mark j + D.value p.k (!p.c) + D.value r e =
      D.mark p.k + D.value p.i p.b + D.value r e := by
    rw [he,add_right_comm (D.value p.k p.c),D.partner]
  exact lower_tariff H g hb ht (fun i hi => (D.top r e).1 i (by omega)) eq
    (((Short.mark D _).add (Short.value D _ _)).add (Short.value D _ _) |>.mono (by decide))
    (D.single_Z_ne_zero p.earlier he p.single h) p.earlier he

theorem double_tariff (hqm : D.ht q < D.ht m) (htm : D.ht t < D.ht m) (hqt : q ≠ t)
    (hA : D.mark j = D.value m u + D.value q v)
    (hB : D.mark j = D.value m (!u) + D.value t w)
    (ha : a ∈ C.δ.red j b)
    (hF : D.forcedW (C.δ.red j b) j ⊆ {D.value m u,D.value q v}) :
    Tariff C μ j m q u v a := by
  have ht := D.repr_top u v hqm hA
  rcases D.rep_casesP C.hh hqm htm hqt hA hB (C.δ.slots j b) hF a ha with
    ⟨r,e,hmr,hrj,rfl⟩|h|⟨r,e,hrm,rfl,hn⟩
  · exact high_tariff H g hb ht hqm hmr hrj _ _ _
  · exact waived H h
  have eq := congrArg (· + D.value r e) (sum_cancelP hB)
  exact lower_tariff H g hb ht (fun i hi => (D.top r e).1 i (by omega)) eq
    (((Short.value D _ _).add (Short.value D _ _)).mono (by decide)) hn hqm hA

theorem single_test (p : D.SinglePair j) (ha : a ∈ C.δ.red j b)
    (hn : a ≠ D.mark p.k + D.mark p.i) :
    cost μ none (fee C j a (basic D p.k p.i p.c p.b)) ≤ 3/128 :=
  (single_tariff H g hb p ha).main hn

theorem single_cond (p : D.SinglePair j) (ha : a ∈ C.δ.red j b) (k : J) :
    cost μ (some (D.mark k)) (fee C j a (basic D p.k p.i p.c p.b)) ≤ 1/32 :=
  (single_tariff H g hb p ha).base _ (narrow_mark _ k)

theorem special_test (p : D.SinglePair j) (ha : a ∈ C.δ.red j b)
    (_hn : a ≠ D.mark p.k + D.mark p.i) (hs : D.mark p.k + D.mark p.i ∈ C.δ.red j b) :
    cost μ none (fee C j a (special D p.k p.i p.c p.b)) ≤ 1/64 := by
  obtain ⟨r,e,_,he⟩ := C.δ.slots _ _ _ hs
  exact (single_tariff H g hb p ha).spec ⟨r,e,he.symm⟩

theorem double_test (hqm : D.ht q < D.ht m) (htm : D.ht t < D.ht m) (hqt : q ≠ t)
    (hA : D.mark j = D.value m u + D.value q v)
    (hB : D.mark j = D.value m (!u) + D.value t w)
    (ha : a ∈ C.δ.red j b)
    (hF : D.forcedW (C.δ.red j b) j ⊆ {D.value m u,D.value q v}) :
    cost μ none (fee C j a (basic D m q u v)) ≤ 3/128 :=
  (double_tariff H g hb hqm htm hqt hA hB ha hF).main (double_ordinary C hA hB ha)

theorem double_cond (hqm : D.ht q < D.ht m) (htm : D.ht t < D.ht m) (hqt : q ≠ t)
    (hA : D.mark j = D.value m u + D.value q v)
    (hB : D.mark j = D.value m (!u) + D.value t w)
    (ha : a ∈ C.δ.red j b)
    (hF : D.forcedW (C.δ.red j b) j ⊆ {D.value m u,D.value q v}) (k : J) :
    cost μ (some (D.mark k)) (fee C j a (basic D m q u v)) ≤ 1/32 :=
  (double_tariff H g hb hqm htm hqt hA hB ha hF).base _ (narrow_mark _ k)

end Award

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.Award.single_test
#print axioms Reservations.Paper.Fair.Search.Select.Award.double_test
