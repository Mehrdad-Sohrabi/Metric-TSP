import CloudSecondAwardMask
import CloudSecondEarly
import CloudAwardFresh
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A slot with a forbidden designation event. Pairing the last coin gives
the acceptance identity even with an inhomogeneous mask observation. -/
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


def pass (C : Source D) (j : J) (b : Bool) : Event J A := fun z =>
  C.inSpan z (D.value j b)

def denied (C : Source D) (j : J) (b : Bool) (F : Event J A) :=
  fun z => dry D j z ∧ (fails C j b z ∨ F z)

def Narrow (D : System I J A) (d : Option A) : Prop :=
  ∀ a, d = some a → Short D 6 a

theorem Narrow.good (h : Narrow D d) : Good D d :=
  fun _ e => (h _ e).mono (by decide)

theorem narrow_none (D : System I J A) : Narrow D none := by simp [Narrow]

theorem narrow_mark (D : System I J A) (j : J) : Narrow D (some (D.mark j)) := by
  intro a e
  obtain rfl := Option.some.inj e
  exact (Short.mark _ _).mono (by decide)

theorem valid_mark (hh : D.Distinct) {j k : J} (ne : k ≠ j) :
    ValidAt D j (some (D.mark k)) := by
  intro a e
  obtain rfl := Option.some.inj e
  exact ⟨hh.nz _,fun f => ne (hh.inj f)⟩

include H g hb

theorem slot_cut (hd : Good D d) {j : J} (hj : ValidAt D j d) (b : Bool)
    {n : ℕ} {F : Event J A} (hF : Knows C (D.ht j) n F) (hn : n ≤ 1000)
    (hfix : ∀ z, F {z with s := Selection.flip j z.s} ↔ F z) :
    2 * cost μ d (fun z => pass C j b z ∧ ¬ F z) = 1/2 - cost μ d (denied C j b F) := by
  let f (z : Outcome J A) := wt d z.x * (ind (C.inSpan z (D.value j b)) * ind (¬F z))
  have h : Knows C (D.ht j) (1+(256+n)) f :=
    (hd.knows C _).mul ((Knows.pin_early C g _ (D.top j b)
      ((Short.value D _ _).mono (by decide))).mul (hF.map (fun P => ind (¬P))))
  have ee (z : Outcome J A) : f z + f {z with s := Selection.flip j z.s} =
      wt d z.x * ind (dry D j z) - wt d z.x * ind (denied C j b F z) := by
    have eq : ind (C.inSpan z (D.value j b)) +
        ind (C.inSpan {z with s := Selection.flip j z.s} (D.value j b)) =
        ind (dry D j z) - ind (dry D j z) * ind (fails C j b z) :=
      (D.slot_pairedR (C.rule z) z.x z.s j b).trans (D.ind_allowedAt (C.rule z) z.x z.s j b)
    simp only [f,hfix,← mul_add,← add_mul,eq,denied]
    by_cases h₁ : F z <;> by_cases h₂ : fails C j b z <;> simp [ind,h₁,h₂]
  have e := H.pair_coin h (by unfold lengthLimit; omega)
  rw [funext ee,H.sub] at e
  change 2 * μ f = cost μ d (dry D j) - cost μ d (denied C j b F) at e
  rw [dry_cost H g hb hd hj] at e
  simpa only [cost,pass,ind_and,f] using e

theorem slot_id (hd : Good D d) {j : J} (hj : ValidAt D j d) (b : Bool) :
    2 * cost μ d (pass C j b) = 1/2 - cost μ d (lost C j b) := by
  have h := slot_cut H g hb hd hj b (Knows.const C (D.ht j) False) (by decide) (fun _ => Iff.rfl)
  have eq : denied C j b (fun _ => False) = lost C j b := by funext z; simp [denied,lost]
  simpa only [eq,not_false_eq_true,and_true] using h

omit g hb in
theorem cost_some (a : A) (E : Event J A) :
    cost μ (some a) E = 2 * μ (fun z => (1 - miss a z.x) * ind (E z)) := by
  simp only [cost,wt,mul_assoc,H.mul]

omit g hb in
theorem cost_zero (d : Option A) (h : ∀ z, ¬E z) : cost μ d E = 0 := by
  simp only [cost,ind,h,ite_false,mul_zero,H.unit]

omit g hb in
theorem fresh_row (hd : Narrow D d) {j : J} {m : ℕ} (ht : D.Top m (D.mark j))
    {a : A} (hs : Short D 32 a) (ha : D.Below (m+1) a)
    {c : ℝ} (h : ∀ d', Good D d' → cost μ d' (fun z => C.inSpan z a) ≤ c) :
    cost μ d (fun z => dry D j z ∧ C.inSpan z a) ≤ c / 2 := by
  obtain ⟨e,he,hswap,hinv⟩ : ∃ e : Option A, Good D e ∧
      (∀ x : Mask A, x (D.mark j) = 0 → wt d x = wt e x) ∧
        ∀ x : Mask A, wt e (x + D.test m) = wt e x := by
    cases d with
    | none => exact ⟨none,(narrow_none D).good,fun _ _ => rfl,fun _ => rfl⟩
    | some u =>
      rcases binary (D.test m u) with hm|hm
      · exact ⟨some u,hd.good,fun _ _ => rfl,fun _ => by simp [wt,miss,hm]⟩
      refine ⟨some (u + D.mark j),?_,?_,?_⟩
      · intro v hv
        obtain rfl := Option.some.inj hv
        exact (hd _ rfl).add (Short.mark _ _)
      · intro x hx
        simp [wt,miss,hx]
      intro x
      have eq : D.test m (u + D.mark j) = 0 := by rw [map_add,hm,ht.2,double_zero]
      simp [wt,miss,LinearMap.add_apply _ _ (u+D.mark j),eq]
  let f (z : Outcome J A) := wt e z.x * ind (C.inSpan z a)
  have hn := D.lower_top ht (D.mark_below j)
  have hf : Knows C (m+1) 2 f := (he.knows C _).mul (Knows.pin C hs (by decide) ha)
  have eq := H.fresh_draw ht hn ((Short.mark D j).mono (by decide)) hf (by decide) (fun z => by
    have hspan : C.inSpan {z with x := z.x + D.test m} a ↔ C.inSpan z a :=
      Pulse.before D (.mask m) true z (k:=m+1) le_rfl ha hn C
    simp only [f,hinv,hspan])
  have left : cost μ d (fun z => dry D j z ∧ C.inSpan z a) =
      μ (fun z => miss (D.mark j) z.x * f z) := by
    unfold cost
    congr 1; funext z
    by_cases hx : z.x (D.mark j) = 0
    · simp [f,miss,ind,dry,hx,hswap z.x hx]
    simp [f,miss,ind,dry,hx]
  rw [left,eq]
  exact div_le_div_of_nonneg_right (h e he) (by norm_num)

end Award

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.Award.slot_cut
#print axioms Reservations.Paper.Fair.Search.Select.Award.fresh_row
