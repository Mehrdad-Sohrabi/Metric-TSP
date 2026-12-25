import CloudSecondNonslot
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

theorem point_first (q : Shade D 8 f) (hki : D.ht k < D.ht i)
    (hs : Short D 64 a) (ha : a ≠ 0) (hl : D.Below (D.ht k) a)
    (hreg : ∀ l, D.Top (D.ht l) a → D.mark l ≠ D.mark i + D.mark k) :
    μ (fun z => f z.x * miss (D.mark i) z.x * miss (D.mark k) z.x * ind (C.inSpan z a)) ≤ 1/16 := by
  obtain ⟨t,ht⟩ := g.complete _ ha
  cases ho : D.owner t with
  | none =>
    rw [H.outside ht ho (fun z => f z.x * miss (D.mark i) z.x * miss (D.mark k) z.x)];norm_num
  | some l =>
    obtain rfl := (D.owner_eq _ _).mp ho
    have hlk := D.lower_top ht hl
    have km (i : J) := Knows.miss' (k:=D.ht l) C (Short.mark D i) (by decide)
    have h := H.pin_cap g hb l ht hs
      ((((q.knows (by decide) C (D.ht l)).mul (km i)).mul (km k)).mono le_rfl (by decide))
      (fun z => mul_nonneg (mul_nonneg (q.nn _) (miss_bounds _ _).1) (miss_bounds _ _).1)
      (fun _ => rfl)
    have e := q.three (by decide) H g hb
      (fun h => hki.ne (congrArg D.ht h.symm)) (fun h => (hlk.trans hki).ne (congrArg D.ht h.symm))
      (fun h => hlk.ne (congrArg D.ht h.symm)) (hreg l ht)
    linarith only [h,e]

theorem point_second (q : Shade D 8 f) (hki : D.ht k < D.ht i)
    (hs : Short D 48 a) (ha : a ≠ 0) (hl : D.Below (D.ht k) a)
    (hreg : ∀ l d, a = D.value l d → D.mark l ≠ D.mark i + D.mark k) :
    μ (fun z => f z.x * miss (D.mark i) z.x * miss (D.mark k) z.x * ind (C.inSpan z a)) ≤ 1/16 := by
  by_cases h : ∀ l, D.Top (D.ht l) a → D.mark l ≠ D.mark i + D.mark k
  · exact H.point_first g hb q hki (hs.mono (by decide)) ha hl h
  push Not at h
  obtain ⟨l,ht,hz⟩ := h
  have hn : D.Nonslot a := fun l d he => hreg _ _ he (by
    obtain rfl := D.inj (D.unique_top ht (he.symm ▸ D.top l d));exact hz)
  have hlk := D.lower_top ht hl
  let u := fun z : Outcome J A => f z.x * miss (D.mark i) z.x * miss (D.mark k) z.x
  have hp (z) : 0 ≤ u z :=
    mul_nonneg (mul_nonneg (q.nn _) (miss_bounds _ _).1) (miss_bounds _ _).1
  have km (i : J) := Knows.miss' (k:=D.ht l) C (Short.mark D i) (by decide)
  have aux (d : Bool) :
      μ (fun z => u z * miss (D.mark l) z.x * ind (C.inSpan z (a + D.value l d))) ≤ 1/16 := by
    have hlow := D.translate l ht d
    refine le_trans ?_ (H.point_first g hb q hki ((hs.add (Short.value D l d)).mono (by decide))
      (D.translate_ne hn _ _) (fun t ht' => hlow _ (hlk.le.trans ht')) ?_)
    · apply H.mono
      intro z
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hp z) (miss_bounds _ _).2)
        (ind_nonneg _)
    intro o ho e
    exact (D.lower_top ho hlow).ne (congrArg D.ht (C.hh.inj (e.trans hz.symm)))
  have recu := H.guard_rec (u:=u) g ht (hs.mono (by decide))
    ((((q.knows (by decide) C (D.ht l)).mul (km i)).mul (km k)).mono le_rfl (by decide))
    hp (fun _ => rfl)
  change μ (fun z => u z * ind (C.inSpan z a)) ≤ _
  linarith only [recu,aux true,aux false]

theorem cross_bound (q : Shade D 8 f) (hki : D.ht k < D.ht i)
    (hs : Short D 32 a) (ht : D.Top (D.ht i) a) (hu : ¬D.Represented a)
    (hk : ∀ b, D.Top (D.ht k) (a+D.value i b))
    (hreg : ∀ l b c d, a + D.value i b + D.value k c = D.value l d →
      D.mark l ≠ D.mark i + D.mark k) :
    μ (fun z => f z.x * ind (C.inSpan z a)) ≤ 1/16 := by
  have recu := H.pin_rec (f:=f) g ht (hs.mono (by decide))
    ((q.knows (by decide) C 0).mono le_rfl (by decide)) q.nn
  have aux (b : Bool) :
      μ (fun z => f z.x * miss (D.mark i) z.x * ind (C.inSpan z (a+D.value i b))) ≤ 1/16 := by
    have points (c : Bool) := H.point_second g hb q hki
      (((hs.add (Short.value D i b)).add (Short.value D k c)).mono (by decide))
      (by
        intro hn
        apply hu
        refine ⟨i,k,b,c,hki,?_⟩
        rw [add_assoc] at hn
        exact add_right_cancel (hn.trans (double_zero _).symm))
      (D.translate k (hk b) c) (fun l d => hreg l b c d)
    have recu' := H.pin_rec (f:=fun x => f x * miss (D.mark i) x) g (hk b)
      ((hs.add (Short.value D i b)).mono (by decide))
      (((q.knows (by decide) C 0).mul (Knows.miss' C (Short.mark D i) (by decide))).mono
        le_rfl (by decide)) (fun x => mul_nonneg (q.nn _) (miss_bounds _ _).1)
    linarith only [recu',points true,points false]
  linarith only [recu,aux true,aux false]

end FairLaw

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.cross_bound
