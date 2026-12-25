import Reservations.CloudJointShop

/-! # Fixed choices in the quotient shop

All data fields of the prescribed slot agree with the receipt, so the
existential witness supplies only proofs of admissibility. The receipt
is unchanged by replacing scores and prices by exact order-preserving
ranks, including equality in ties. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Quotient.Listing
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Paths.Graphic
set_option maxHeartbeats 250000
set_option maxRecDepth 8100
variable {α β γ δ : Type} [LinearOrder β] [LinearOrder γ] [LinearOrder δ]
  (score : α → β) (score' : α → γ) (key : α → δ)
  (inj : Function.Injective key) (S : Finset α) (d : α)

theorem highest (ne : S.Nonempty) :
    winner score key inj S d ∈ S ∧
      ∀ x ∈ S, toLex (score x,key x) ≤
        toLex (score (winner score key inj S d),key (winner score key inj S d)) := by
  let _ := order score key inj
  rw [winner,dite_eq_left ne]
  exact ⟨S.max'_mem ne,fun x hx => S.le_max' x hx⟩

theorem winner_ranked (ranking : ∀ x y, score x ≤ score y ↔ score' x ≤ score' y) :
    winner score key inj S d = winner score' key inj S d := by
  by_cases ne : S.Nonempty
  · have cmp (x y : α) : toLex (score x,key x) ≤ toLex (score y,key y) ↔
        toLex (score' x,key x) ≤ toLex (score' y,key y) := by
      have eq : score x = score y ↔ score' x = score' y :=
        ⟨fun h => le_antisymm ((ranking x y).mp h.le) ((ranking y x).mp h.ge),
         fun h => le_antisymm ((ranking x y).mpr h.le) ((ranking y x).mpr h.ge)⟩
      have lt : score x < score y ↔ score' x < score' y := by
        rw [←not_le,←not_le,ranking]
      simp only [Prod.Lex.le_iff,ofLex_toLex]
      exact or_congr lt (and_congr eq Iff.rfl)
    obtain ⟨one,oneTop⟩ := highest score key inj S d ne
    obtain ⟨two,twoTop⟩ := highest score' key inj S d ne
    have eq := ((cmp _ _).mp (oneTop _ two)).antisymm (twoTop _ one)
    exact inj (congrArg (fun p : γ ×ₗ δ => (ofLex p).2) eq.symm)
  simp only [winner,dite_eq_right ne]

attribute [local irreducible] winner cheapest

variable {n : ℕ} {c x : Vec n} {b : Bands c x} {hx : x ∈ subtourLP n}
  {L : b.Schedules hx} {T : Labels n} {i : Fin L.m}
  (W : Realized L T) (G : Grouping L i)

def prescribed := table W G c (value x)

theorem issued :
    let r := (prescribed W G).receipt
    ∃ D : Slot L i, D.U = r.U ∧ D.V = r.V ∧ D.C = r.C ∧ D.mate = W.plan.a i ∧
      D.link = r.link ∧ D.swap = r.swap ∧ Purchase W G D r.extras :=
  checked W G c (value x) (fun _ _ h => h) (fun _ _ _ _ h => h)

def chosenSlot : Slot L i := (issued W G).choose

def chosenExtras := (prescribed W G).receipt.extras

theorem chosen_fields :
    let r := (prescribed W G).receipt
    let D := chosenSlot W G
    D.U = r.U ∧ D.V = r.V ∧ D.C = r.C ∧ D.mate = W.plan.a i ∧
      D.link = r.link ∧ D.swap = r.swap ∧ Purchase W G D (chosenExtras W G) :=
  (issued W G).choose_spec

theorem purchased : Purchase W G (chosenSlot W G) (chosenExtras W G) :=
  (chosen_fields W G).2.2.2.2.2.2

theorem receipt_ranked (cost : Label n → β) (price : Piece n → Piece n → γ)
    (valid : ∀ e f, cost e ≤ cost f ↔ c e ≤ c f)
    (ranking : ∀ U C V D, price U C ≤ price V D ↔ value x U C ≤ value x V D) :
    (table W G cost price).receipt = (prescribed W G).receipt := by
  have best : (table W G cost price).best = (prescribed W G).best :=
    winner_ranked (fun q : Piece n × Piece n => price q.1 q.2)
      (fun q => value x q.1 q.2) index index_injective (table W G cost price).offers (L.U i,∅)
      (fun _ _ => ranking ..)
  have cheap (S : Labels n) :
      cheapest cost S (W.plan.a i) = cheapest c S (W.plan.a i) := by
    rw [cheapest,cheapest]
    exact winner_ranked (fun e => OrderDual.toDual (cost e)) (fun e => OrderDual.toDual (c e))
      Scan.number Scan.number_inj S (W.plan.a i) (fun x y => valid y x)
  have extra : (table W G cost price).extra = (prescribed W G).extra := by
    funext K
    exact cheap _
  rw [Table.receipt,Table.receipt,best,extra]
  simp only [prescribed,table,cheap]
  rfl

end Reservations.Assembly.Discount.Cutoff.Quotient.Listing
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.Listing.purchased
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.Listing.receipt_ranked
