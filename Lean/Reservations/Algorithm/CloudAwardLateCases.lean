import CloudAwardLateSpecial
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Combine both witness representations. With a postponed opposite
test the two-forced case cannot occur, because both of its indices
are below the lower owner. -/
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

def estimates (C : Source D) (μ : Mean J A) (j : J) (b : Bool) (m a : J) (u v : Bool) :=
  (∀ c ∈ C.δ.red j b,
    cost μ none (unpaid C j c (fun z => D.designPair m a u v z.x z.s)) ≤ 3/128) ∧
  (∀ c ∈ C.δ.red j b, ∀ k, cost μ (some (D.mark k))
    (unpaid C j c (fun z => D.designPair m a u v z.x z.s)) ≤ 1/32)

structure Bounds (C : Source D) (μ : Mean J A) : Prop where
  single : ∀ {j : J} (p : D.SinglePair j) {b : Bool}, D.mark p.k + D.mark p.i ∉ C.δ.red j b →
    estimates C μ j b p.k p.i p.c p.b
  own : ∀ {j : J} (p : D.SinglePair j) {b : Bool}, D.mark p.k + D.mark p.i ∈ C.δ.red j b →
    ∀ c ∈ C.δ.red j b, c ≠ D.mark p.k + D.mark p.i →
      cost μ none (unpaid C j c (fun z => D.SpecW z.x z.s p.k p.i p.c p.b)) ≤ 1/64
  double : ∀ {j m a l : J} {u v w b : Bool}, D.ht a < D.ht m → D.ht l < D.ht m → a ≠ l →
    D.mark j = D.value m u + D.value a v → D.mark j = D.value m (!u) + D.value l w →
    D.forcedW (C.δ.red j b) j ⊆ {D.value m u,D.value a v} → estimates C μ j b m a u v

variable (H : FairLaw C μ) (g : D.Regular) (hb : ∀ i, D.Below D.n (D.raw i))
    (R : Readable C) (bounds : Bounds C μ)
include H g hb R bounds

theorem posted_of (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (hr : D.Represented (D.mark q.k))
    (post : ∃ ω, D.hgG (C.δ.tests C.hh ω) q.k q.i q.c ≠ 0)
    {r : ℝ} (rate : r ≤ 20/256 ∨ (r ≤ 21/256 ∧ ¬D.Complementary q) ∨
      ((∀ ω, D.Oriented q (C.δ.tests C.hh ω)) ∧ D.MixedRate q r) ∨
      ((r ≤ 22/256) ∧ ∃ p : D.SinglePair q.k, D.mark p.k + D.mark p.i ∈ C.δ.red q.k q.c)) :
    target C μ q r := by
  have lev : r ≤ 22/256 := by
    rcases rate with h|⟨h,_⟩|⟨_,h|⟨h,_⟩⟩|⟨h,_⟩ <;> linarith only [h]
  by_cases sp : ∃ p : D.SinglePair q.k, D.mark p.k + D.mark p.i ∈ C.δ.red q.k q.c
  · obtain ⟨p,hp⟩ := sp
    exact special H g hb R p hl hp (bounds.own p hp) lev
  have reg : Rate C q r := by
    rcases rate with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    exact (sp h.2).elim
  by_cases hd : D.Double q.k
  · let p := (D.doubled C.hh hd).some
    let O := C.δ.red q.k q.c
    let S := D.forcedW O q.k
    have small : O.card ≤ 2 := C.δ.red_two _ _
    have mk := upper_lt (q:=q) g C.hh hl p.lt p.left
    have hw (ω : TrialWords J) :
        (C.δ.tests C.hh ω).wit q.k q.c = p.witnesses S ω q.c := by
      simp only [Descending.tests,dite_eq_left hd]
      rfl
    by_cases first : S ⊆ p.firstPair
    · have wit (ω) : (C.δ.tests C.hh ω).wit q.k q.c ⊆ p.firstPair := by
        rw [hw,Doubled.witnesses,ite_eq_left first]
      have cov := double_cover (q:=q) hd p.lt p.lt' p.left p.right wit
      have t := bounds.double (b:=q.c) p.lt p.lt' p.ne p.left p.right first
      exact ordinary H g hb R p.lt mk p.left cov t.1 (fun c hc => t.2 c hc _) reg
    by_cases other : S ⊆ p.otherPair
    · have wit (ω) : (C.δ.tests C.hh ω).wit q.k q.c ⊆ p.otherPair := by
        rw [hw,Doubled.witnesses,ite_eq_right first,ite_eq_left other]
      have alt : D.mark q.k = D.value p.i (!!p.d) + D.value p.k p.b := by
        rw [Bool.not_not];exact p.left
      have cov := double_cover (q:=q) hd p.lt' p.lt p.right alt wit
      have t := bounds.double (b:=q.c) p.lt' p.lt p.ne.symm p.right alt other
      exact ordinary H g hb R p.lt' mk p.right cov t.1 (fun c hc => t.2 c hc _) reg
    have two := ((p.pair_or_two C.hh small (C.δ.slots q.k q.c)).resolve_left first).resolve_left other
    have low := D.forced_below C.hh p (C.δ.slots q.k q.c) two small
    obtain ⟨ω,hω⟩ := post
    apply False.elim
    apply hω
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨x,y⟩ := mem_filter.mp ha
    exact y (fun l h => low a x l (by omega))
  obtain ⟨p⟩ := Descending.single_of_repr hd hr
  have t := bounds.single (b:=q.c) p (fun h => sp ⟨p,h⟩)
  have cov := single_cover (q:=q) C p (D.designPair p.k p.i p.c p.b) (fun _ _ h => h)
  have rep := p.pair.trans (add_comm _ _)
  exact ordinary H g hb R p.earlier (upper_lt (q:=q) g C.hh hl p.earlier rep)
    rep cov t.1 (fun c hc => t.2 c hc _) reg

end Late
end Reservations.Paper.Fair.Search.Select
#print axioms Reservations.Paper.Fair.Search.Select.Late.posted_of
