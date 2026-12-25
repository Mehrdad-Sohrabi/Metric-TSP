import CloudSecondRare
import CloudSecondZero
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

theorem unrepresented_shade (q : Shade D 8 f) (hs : Short D 32 a)
    (ha : a ≠ 0) (hn : D.Nonslot a) (hu : ¬D.Represented a) :
    μ (fun z => f z.x * ind (C.inSpan z a)) ≤ 1/16 := by
  obtain ⟨t,ht⟩ := g.complete _ ha
  cases ho : D.owner t with
  | none => rw [H.outside ht ho (fun z => f z.x)];norm_num
  | some i =>
    obtain rfl := (D.owner_eq _ _).mp ho
    have nz (b : Bool) := D.translate_ne hn i b
    have ns (b : Bool) : D.Nonslot (a+D.value i b) := by
      intro k c e
      apply hu
      have hki := D.lower_top (D.top k c) (e ▸ D.translate i ht b)
      refine ⟨i,k,b,c,hki,?_⟩
      rw [← e,add_comm (D.value i b),add_assoc,double_zero,add_zero]
    obtain ⟨m,hm⟩ := g.complete _ (C.hh.nz i)
    obtain ⟨t₁,ht₁⟩ := g.complete _ (nz true)
    obtain ⟨t₂,ht₂⟩ := g.complete _ (nz false)
    have hsum : (a + D.value i true) + (a + D.value i false) = D.mark i := by
      rw [add_add_add_comm,double_zero,zero_add]
      exact D.partner i true
    have recu := H.pin_rec (f:=f) g ht (hs.mono (by decide))
      ((q.knows (by decide) C 0).mono le_rfl (by decide)) q.nn
    by_cases hlow : t₁ ≤ m ∧ t₂ ≤ m
    · have h1 := H.low_shade g hb q ((hs.add (Short.value D i true)).mono (by decide))
        (nz true) (ns true) hm (fun j hj => ht₁.1 _ (by omega))
      have h2 := H.low_shade g hb q ((hs.add (Short.value D i false)).mono (by decide))
        (nz false) (ns false) hm (fun j hj => ht₂.1 _ (by omega))
      linarith only [recu,h1,h2]
    have eq : t₁ = t₂ := by
      by_contra hne
      apply hlow
      rcases Nat.lt_or_gt_of_ne hne with h|h
      · have eq' := D.unique_top (hsum ▸ D.top_add_lt ht₁ ht₂ h) hm
        exact ⟨by omega,by omega⟩
      rw [add_comm] at hsum
      have eq' := D.unique_top (hsum ▸ D.top_add_lt ht₂ ht₁ h) hm
      exact ⟨by omega,by omega⟩
    subst t₂
    cases ho' : D.owner t₁ with
    | none =>
      rw [H.outside ht₁ ho' (fun z => f z.x * miss (D.mark i) z.x),
        H.outside ht₂ ho' (fun z => f z.x * miss (D.mark i) z.x)] at recu
      linarith only [recu]
    | some k =>
      obtain rfl := (D.owner_eq _ _).mp ho'
      have hk (b : Bool) : D.Top (D.ht k) (a + D.value i b) := by
        cases b
        · exact ht₂
        exact ht₁
      have hki := D.lower_top ht₁ (D.translate i ht true)
      by_cases hreg : ∀ l b c d, a + D.value i b + D.value k c = D.value l d →
          D.mark l ≠ D.mark i + D.mark k
      · exact H.cross_bound g hb q hki hs ht hu hk hreg
      push Not at hreg
      obtain ⟨l,b,c,d,hP,hz⟩ := hreg
      exact H.rare g hb q hki hs ht hk hP hz hm

theorem represented_shade (q : Shade D 8 f) {b c : Bool} (hki : D.ht k < D.ht i)
    (hr : D.value i b + D.value k c ∈ C.δ.H) :
    μ (fun z => f z.x * ind (C.inSpan z (D.value i b + D.value k c))) ≤ 1/16 := by
  have low (t : ℕ) (ht : D.ht i ≤ t) := (D.top k c).1 t (hki.trans_le ht)
  have hp := H.pin_cap g hb i (D.top i b) ((Short.value D i b).mono (by decide))
    (((q.knows (by decide) C (D.ht i)).mul (Knows.pin C (Short.value D k c) (by decide) low)).mono
      le_rfl (by decide))
    (fun z => mul_nonneg (q.nn _) (ind_nonneg _))
    (fun z => congrArg (f z.x * ·) (congrArg ind (propext (Pulse.before D (.coin i) true z
      (k:=D.ht i) le_rfl low (D.bound i).le C))))
  have hq := H.child_shade g hb (f:=f)
    (by rcases q with rfl|⟨d,hd,rfl⟩;exact .inl rfl;exact .inr ⟨d,hd.mono (by decide),rfl⟩)
    ((Short.value D k c).mono (by decide)) (by intro e; have p := (D.top k c).2; simp [e] at p) low
  have eq (z : Outcome J A) :
      f z.x * ind (C.inSpan z (D.value i b + D.value k c)) =
        f z.x * ind (C.inSpan z (D.value k c)) * ind (C.inSpan z (D.value i b)) := by
    rw [mul_right_comm,mul_assoc,← ind_and]
    let P := (C.δ.scan C.hh).descent z.ω
    exact congrArg (f z.x * ·) (congrArg ind (propext
      (D.productM z.x z.s P.toDescentM _ P.hopp b c hki hr)))
  rw [funext eq]
  have e (z : Outcome J A) : f z.x * ind (C.inSpan z (D.value k c)) * miss (D.mark i) z.x =
      f z.x * miss (D.mark i) z.x * ind (C.inSpan z (D.value k c)) := mul_right_comm _ _ _
  simp only [e] at hp
  linarith only [hp,hq]

theorem unrep_shade (q : Shade D 8 f) (hs : Short D 32 a)
    (ha : a ≠ 0) (hn : D.Nonslot a) (hu : ¬D.Represented a ∨ a ∈ C.δ.H) :
    μ (fun z => f z.x * ind (C.inSpan z a)) ≤ 1/16 := by
  by_cases hr : D.Represented a
  · obtain hd := hu.resolve_left (not_not.mpr hr)
    obtain ⟨i,k,b,c,hki,rfl⟩ := hr
    exact H.represented_shade g hb q hki hd
  exact H.unrepresented_shade g hb q hs ha hn hr

theorem unrep (hs : Short D 32 a) (ha : a ≠ 0) (hn : D.Nonslot a)
    (hu : ¬D.Represented a ∨ a ∈ C.δ.H) :
    μ (fun z => ind (C.inSpan z a)) ≤ 1/16 := by
  simpa only [one_mul] using H.unrep_shade (f:=fun _ => 1) g hb (.inl rfl) hs ha hn hu

theorem unrep_cond (hs : Short D 32 a) (ha : a ≠ 0) (hn : D.Nonslot a)
    (hu : ¬D.Represented a ∨ a ∈ C.δ.H) (hd : Short D 8 d) :
    μ (fun z => (1-miss d z.x) * ind (C.inSpan z a)) ≤ 1/32 := by
  have e := H.unrep_shade g hb (.inr ⟨d,hd,rfl⟩) hs ha hn hu
  simp only [mul_assoc,H.mul] at e
  linarith only [e]

end FairLaw

theorem unrepresented_bound : UnrepresentedBound := by
  intro I J A _ _ _ _ _ D g hb hh P a μ H cnt j hu
  obtain ⟨m,ht⟩ := g.complete _ (hh.nz j)
  rw [H.collapse_eq ht]
  exact H.unrep g hb ((Short.mark D j).mono (by decide)) (hh.nz j) (hh.sep j) (.inl hu)

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.unrep_cond
#print axioms Reservations.Paper.Fair.Search.Select.unrepresented_bound

