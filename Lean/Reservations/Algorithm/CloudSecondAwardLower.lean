import CloudSecondAwardSave
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The translated row either has its own top or passes through the other
witness. In the latter case a nonspecial test requires a further collapse. -/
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


variable {j m l r t : J} {a : A}

theorem entered_dry (ht : D.Top (D.ht l) a) (z : Outcome J A) (h : C.inSpan z a) :
    dry D l z := ((D.entryR (C.rule z) z.x z.s l ht).mp h).1.1

include H g hb
theorem nonzero_half {b : A} (h0 : b ≠ 0) (h₁ : Short D 64 b) (j m l : J) :
    cost μ none (fun z => three D j m l z ∧ C.inSpan z b) ≤
      cost μ none (three D j m l) / 2 := by
  have hd := (narrow_none D).good
  obtain ⟨k,ht⟩ := g.complete _ h0
  cases ho : D.owner k with
  | none =>
    rw [cost_zero H _ (E:=fun z => three D j m l z ∧ C.inSpan z b)
      (fun z h => D.outsideR _ _ _ ht ho h.2)]
    exact div_nonneg (nonneg H _ _) (by norm_num)
  | some i =>
    obtain rfl := (D.owner_eq _ _).mp ho
    exact (cap_with H g hb hd ht h₁ (three_knows C (D.ht i) j m l) (by decide)
      (fun z => Iff.rfl)).trans
        (div_le_div_of_nonneg_right (mono H _ (fun _ h => h.1)) (by norm_num))

theorem gate_twice (ha : Gate D j m a) (u : Bool) (ht : D.Top (D.ht l) a)
    (v : Bool) (h₀ : a ≠ D.value l (!v)) :
    cost μ none (fun z => enters C j m u a z ∧ ¬wants D l v z) ≤ 1/64 := by
  let b := a + D.value l (!v)
  have hn : b ≠ 0 := fun eq => h₀ (eq_of_sum_zeroP eq).symm
  have bs : Short D 64 b := (ha.short.add (Short.value D _ _)).mono (by decide)
  have low := D.translate l ht (!v)
  let F (z : Outcome J A) := (three D j m l z ∧ C.inSpan z b) ∧ z.s l = !v
  have know : Knows C (D.ht m) 5 F :=
    ((three_knows C (D.ht m) j m l).pair
      (knows_span C bs (by decide) (fun i hi => low i ((D.lower_top ht ha.low).le.trans hi))) And).pair
        (Knows.coin C l) (fun P s => P ∧ s = !v)
  have hml : m ≠ l := D.ht_ne (D.lower_top ht ha.low)
  have eq : ∀ z, F {z with s := Selection.flip m z.s} ↔ F z := by
    intro z
    have e : C.inSpan {z with s := Selection.flip m z.s} b ↔ C.inSpan z b :=
      Pulse.before D (.coin m) true z (k:=D.ht l)
        (D.lower_top ht ha.low).le low (D.bound l).le C
    simp only [F,three,dry,e]
    simp [Selection.flip,hml.symm]
  have c₁ := coin H (narrow_none D).good know (by decide) eq u
  have c₂ := coin H (narrow_none D).good
    ((three_knows C (D.ht l) j m l).pair (knows_span C bs (by decide) low) And) (by decide)
    (fun z => by
      have e : C.inSpan {z with s := Selection.flip l z.s} b ↔ C.inSpan z b :=
        Pulse.before D (.coin l) true z (k:=D.ht l) le_rfl low (D.bound l).le C
      simp only [three,dry,e]) (!v)
  change cost μ none F = _ at c₂
  refine (mono H none (G:=fun z => F z ∧ z.s m = u) ?_).trans ?_
  · rintro z ⟨⟨hj,⟨hm,hu⟩,h⟩,he⟩
    obtain ⟨hal,hmem⟩ := (D.entryR _ _ _ l ht).mp h
    have hs := bool_neP (show z.s l ≠ v from fun h' => he ⟨hal.1,h'⟩)
    rw [hs] at hmem
    exact ⟨⟨⟨⟨⟨hj,hm⟩,hal.1⟩,D.LR_mono _ _ _ (D.bound l).le hmem⟩,hs⟩,hu⟩
  rw [c₁,c₂]
  obtain ⟨hjm,hjl,hml',hx⟩ := ha.indices ht
  have h₃ : cost μ none (three D j m l) ≤ 1/8 :=
    triple_cost H g hb (narrow_none D).good hjm hjl hml' hx
  linarith only [nonzero_half H g hb hn bs j m l,h₃]

theorem gate_against (ha : Gate D j m a) (u : Bool) (v : Bool)
    (hr : r ≠ m) (h₀ : a ≠ D.value r (!v)) :
    cost μ none (fun z => enters C j m u a z ∧ ¬wants D r v z) ≤ 3/128 := by
  obtain ⟨k,ht⟩ := g.complete _ ha.ne
  cases ho : D.owner k with
  | none =>
    rw [cost_zero H _ (fun z h => ha.no ht ho C z h.1.2.2)]
    norm_num
  | some i =>
    obtain rfl := (D.owner_eq _ _).mp ho
    by_cases h : r = i
    · subst i
      exact (gate_twice H g hb ha u ht v h₀).trans (by norm_num)
    exact gate_avoid H g hb ha u ht v hr h

theorem gate_special (ha : Gate D j m a) (u v w : Bool) (hrt : r ≠ t)
    (hrm : r ≠ m) (htm : t ≠ m) :
    cost μ none (fun z => enters C j m u a z ∧ ¬D.SpecW z.x z.s r t v w) ≤ 1/64 := by
  obtain ⟨k,ht⟩ := g.complete _ ha.ne
  cases ho : D.owner k with
  | none =>
    rw [cost_zero H _ (fun z h => ha.no ht ho C z h.1.2.2)]
    norm_num
  | some i =>
    obtain rfl := (D.owner_eq _ _).mp ho
    by_cases hr : r = i
    · subst i
      exact (mono H _ (fun z h => ⟨h.1,D.specW_m (entered_dry ht z h.1.2.2) h.2⟩)).trans
        (gate_half H g hb ha u ht t)
    by_cases hs : t = i
    · subst i
      exact (mono H _ (fun z h => ⟨h.1,D.specW_q (entered_dry ht z h.1.2.2) h.2⟩)).trans
        (gate_half H g hb ha u ht r)
    have h := gate_saving H g hb ha u ht ((knows_spec C 0 r t v w).map Not) (by decide)
      (fun _ => not_congr (D.specW_flip hrm htm)) (fun _ => not_congr (D.specW_flip hr hs))
      (by norm_num : (0:ℝ) ≤ 1/2) (by rw [one_div,inv_mul_eq_div]; exact three_spec H g hb _ _ _ _ _ hrt)
    exact h.trans (by norm_num)

end Award

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.Award.gate_special
