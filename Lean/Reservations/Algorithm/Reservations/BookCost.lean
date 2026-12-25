import Reservations.LiftFlow

/-! # Prices for directed twins and for primary copies -/
noncomputable section
namespace Reservations.Purchase.Offer
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ} {I P C : Type} {F : Offer n I P C}
  {c : Edge n → ℝ} {least : I → Edge n} {f : Flow n}

theorem twin_label (c : Edge n → ℝ) (r : Fin n) (a : Purchase.Pair n) :
    price c (collapse r a) = twinCost c r s(a.1,a.2) := by
  by_cases h : mergeMap r a.1 = mergeMap r a.2 <;>
    simp [price,collapse,h,twinCost,splitCost,normalized,Sym2.mk_isDiag_iff]

theorem priced_extra (F : Offer n I P C) (c : Edge n → ℝ)
    (j : C) (h : F.scope j = .extra) :
    Diagram.costs F c j = p*twinCost c F.root s((F.edge j).1,(F.edge j).2) := by
  unfold Diagram.costs
  unfold scope at h
  cases he : F.buy j with
  | extra e =>
    rw [Buy.value,← F.extra j e he,twin_label]
  | primary d e => simp [he] at h
  | auxiliary A => simp [he] at h

theorem priced_primary (good : ∀ j, (F.buy j).Good c least)
    (d : Dir I) (j : C) (h : F.scope j = .primary d) :
    Diagram.costs F c j = p*twinCost c F.root s((F.edge j).1,(F.edge j).2) := by
  unfold Diagram.costs
  unfold scope at h
  cases he : F.buy j with
  | extra e => simp [he] at h
  | auxiliary A => simp [he] at h
  | primary d' e =>
    have hh := good j
    rw [he,Buy.Good] at hh
    obtain ⟨ha,hb⟩ := F.primary j d' e he
    rw [Buy.value,← twin_label,ha,collapse_old F.root (F.old j) hb hh.1,price]

variable [Fintype C]

theorem paid_extra (c : Edge n → ℝ) (h : F.accepts .extra f) :
    Diagram.costs F c ⬝ᵥ F.book .extra f = p * bill c F.root f := by
  rw [book_price h _ (fun u v => p*twinCost c F.root s(u,v)) (F.priced_extra c)]
  simp only [bill,mul_sum,mul_assoc]

theorem paid_primary {d : Dir I} (good : ∀ j, (F.buy j).Good c least)
    (h : F.accepts (.primary d) f) :
    Diagram.costs F c ⬝ᵥ F.book (.primary d) f = p * bill c F.root f := by
  rw [book_price h _ (fun u v => p*twinCost c F.root s(u,v)) (priced_primary good d)]
  simp only [bill,mul_sum,mul_assoc]

end Reservations.Purchase.Offer
