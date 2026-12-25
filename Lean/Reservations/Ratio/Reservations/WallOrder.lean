import Reservations.HeadChains

/-! # Ordering wall tests from larger to smaller and tails from larger to smaller -/
noncomputable section
namespace Reservations.Purchase.Offer
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 1700000
variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
   {F : Offer n I P C} {H : Cells (Cities n) V} {x c : Edge n → ℝ} {s : I → ℝ}
   (D : Diagram F H)

def Diagram.tail (d : Dir I) : Finset (Cities n) := (D.region d.1 (!d.2)).toFinset

theorem Diagram.tail_ne (d : Dir I) : (D.tail d).Nonempty := by
  obtain ⟨h,hh⟩ := H.point (D.design d.1 (!d.2))
  exact ⟨h,Set.mem_toFinset.mpr (D.contained _ _ h hh)⟩

namespace PrimaryFlow.Program
variable [Fintype I] [DecidableEq I] [Fintype C] [∀ q, DecidableEq (V q)]
    {S : ∀ q, Finset (Test (V q))} {A : PrimaryFlow F x c s} {z : ℝ}
    {y : Rows S ⊕ Dir I → ℝ} (Q : A.Program H S z y) [Fintype P]

def side : Token n I C → Finset (Cities n) :=
  Sum.elim (fun l => D.tail l.1) (fun _ => ∅)

def priority (t : Q.events) : ℤ ×ₗ ℤ ×ₗ Fin (Fintype.card Q.events) :=
  toLex (-((outer H t.val.1).card:ℤ), toLex (-((side D t.val.2).card:ℤ),
    Fintype.equivFin Q.events t))

abbrev order : LinearOrder Q.events :=
  LinearOrder.lift' (Q.priority D) (by
    intro u t e
    exact (Fintype.equivFin Q.events).injective
      (congrArg (fun k : ℤ ×ₗ ℤ ×ₗ Fin (Fintype.card Q.events) => (ofLex (ofLex k).2).2) e))

structure Ordered [LinearOrder Q.events] : Prop where
  rows : ∀ u t : Q.events, u ≤ t → (outer H t.val.1).card ≤ (outer H u.val.1).card
  labels : ∀ u t : Q.events, u.val.1 = t.val.1 →
    side D t.val.2 ⊂ side D u.val.2 → u < t

theorem by_order : letI := Q.order D
    Q.Ordered D := by
  letI := Q.order D
  constructor
  · intro u t h
    obtain he|he := h.eq_or_lt
    · rw [he]
    change Q.priority D u < Q.priority D t at he
    have h' := (Prod.Lex.lt_iff.mp he).elim (fun h => h.le) (fun h => h.1.le)
    change -((outer H u.val.1).card:ℤ) ≤ -((outer H t.val.1).card:ℤ) at h'
    omega
  · intro u t e h
    change Q.priority D u < Q.priority D t
    have hlt := card_lt_card h
    rw [priority,priority,e]
    exact Prod.Lex.lt_iff.mpr (.inr ⟨rfl,Prod.Lex.lt_iff.mpr (.inl (by
      dsimp only [ofLex_toLex]; omega))⟩)

end PrimaryFlow.Program
end Reservations.Purchase.Offer
