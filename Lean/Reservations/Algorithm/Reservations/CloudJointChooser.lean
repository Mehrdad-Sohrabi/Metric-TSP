import Reservations.CloudJointFlood

/-! # Deterministic finite maximization with fixed tie rules

The comparison uses an ordered score and an injective key. In the
applications the key is a pair of vertex masks or a label number. -/
namespace Reservations.Assembly.Discount.Cutoff.Quotient.Listing
open Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000
variable {α β γ : Type*} [LinearOrder β] [LinearOrder γ]
  (score : α → β) (key : α → γ) (inj : Function.Injective key)

def order : LinearOrder α :=
  LinearOrder.lift' (fun x => toLex (score x,key x))
    (fun _ _ eq => inj (congrArg (fun p : β ×ₗ γ => (ofLex p).2) eq))

def winner (S : Finset α) (fallback : α) : α :=
  letI := order score key inj
  if h : S.Nonempty then S.max' h else fallback

theorem winning {S : Finset α} (live : S.Nonempty) (fallback : α) :
    winner score key inj S fallback ∈ S ∧
      ∀ x ∈ S, score x ≤ score (winner score key inj S fallback) := by
  letI := order score key inj
  unfold winner
  rw [dite_eq_left live]
  refine ⟨S.max'_mem live,?_⟩
  intro x hx
  have le : toLex (score x,key x) ≤ toLex (score (S.max' live), key (S.max' live)) :=
    S.le_max' x hx
  rcases Prod.Lex.le_iff.mp le with lt|⟨eq,_⟩
  · exact le_of_lt lt
  exact le_of_eq eq

variable {n : ℕ}

def bits (S : Piece n) := List.ofFn fun i => decide (i ∈ S)

theorem bits_injective : Function.Injective (bits (n:=n)) := by
  intro S T h
  have eq := List.ofFn_injective h
  ext i
  have same := congrFun eq i
  simp only [decide_eq_decide] at same
  exact same

def index (q : Piece n × Piece n) := toLex (bits q.1,bits q.2)

theorem index_injective : Function.Injective (index (n:=n)) := by
  intro p q eq
  exact Prod.ext (bits_injective (congrArg (fun t : List Bool ×ₗ List Bool => (ofLex t).1) eq))
    (bits_injective (congrArg (fun t : List Bool ×ₗ List Bool => (ofLex t).2) eq))

def cheapest (cost : Label n → β) (S : Finset (Label n)) (fallback : Label n) :=
  winner (fun e => OrderDual.toDual (cost e)) Paths.Graphic.Scan.number
    Paths.Graphic.Scan.number_inj S fallback

theorem cheapest_spec (cost : Label n → β) {S : Finset (Label n)}
    (live : S.Nonempty) (fallback : Label n) :
    cheapest cost S fallback ∈ S ∧
      ∀ x ∈ S, cost (cheapest cost S fallback) ≤ cost x :=
  winning (fun e => OrderDual.toDual (cost e)) Paths.Graphic.Scan.number
    Paths.Graphic.Scan.number_inj live fallback

end Reservations.Assembly.Discount.Cutoff.Quotient.Listing
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.Listing.cheapest_spec
