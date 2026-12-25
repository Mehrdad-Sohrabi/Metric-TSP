import Reservations.LedgerPlan
import Reservations.Rebate

/-!
# The difference between the reference and the physical ledger

Only the positive entry of a type-one joint C panel is discounted.
All histories and all other prices coincide pointwise.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1200000

theorem real_debit (L i : ℕ) (n r : Bool) (c : Cell) (a b : Fin 3) :
    (debit c n r a b : ℝ)/(unit:ℝ) = amount L i n r c a b/(unit:ℝ) +
    savings L i n r c.key/(16*(unit:ℝ)) := by
  cases r <;> cases n <;>
    simp [amount,extra,bump,debit,Cell.neg,Cell.pos] <;> ring

namespace System
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} {j : J}
  (Z : D.Family) (w : J → Bool → ℝ) (x : Mask A) (s : J → Bool)

theorem Profile.active_book (p : D.Profile j) (F : D.Family) (b : Bool)
    (hm : x (D.mark j) = 0) :
    let i := state (p.addr x s)
    let n := rightBit (p.addr x s)
    let r := p.zero ^^ b
    padding (fun a => (p.ledger F x s a b:ℝ)/(unit:ℝ))/4 = p.amountAt F x s r +
      savings (number p.code) i n r (p.item x s).key /(16*(unit:ℝ)) := by
  intro i n r
  simp only [ledger,active_full (p.state_ne s hm)]
  change padding (fun a => (Selection.debit (p.item x s) n r (p.first F x s a)
    (p.next F x s a):ℝ)/(unit:ℝ))/4 = _
  simp only [padding,real_debit (number p.code) i]
  simp only [amountAt,padding,entryFee,addr,item,retrieve,i,n]
  ring

theorem Profile.inactive_book (p : D.Profile j) (F : D.Family) (b : Bool)
    (hm : x (D.mark j) ≠ 0) :
    let u := p.addr x s
    let r := p.zero ^^ b
    padding (fun a => (p.ledger F x s a b:ℝ)/(unit:ℝ))/4 =
    if decide (u.1 = 1) = r then p.amountAt F x s false else 3/2 := by
  intro u r
  have he : u.2.1 = 1 := by
    change (p.addr x s).2.1 = 1
    rw [p.addr_val]
    exact (binary _).resolve_left hm
  have hi : state u = 0 := by simp [state,he]
  have hn : rightBit u = decide (u.1 = 1) := by simp [rightBit,he]
  have h := p.valid x s
  change validCell _ (state u) (rightBit u) _ = true at h
  rw [hi] at h
  simp [validCell] at h
  have hist : (p.item x s).history = [] := h.2.2
  have hb : ∀ a b : Fin 3, entryFee p.code false (p.read x s) a b = ((p.item x s).left:ℝ) := by
    intro a b
    change amount _ (state u) _ false (p.item x s) _ _ = _
    simp [amount,savings,hi,extra,hist]
  simp only [amountAt,padding,hb,ledger]
  change (2*((fullValue (state u) (rightBit u) r _ _ _:ℝ)/(unit:ℝ)) +
    ((fullValue (state u) (rightBit u) r _ _ _:ℝ)/(unit:ℝ)) +
    ((fullValue (state u) (rightBit u) r _ _ _:ℝ)/(unit:ℝ))) / 4 = _
  simp only [hi,hn,fullValue,parentValue,bump,hist,ownLabel]
  by_cases eq : decide (u.1 = 1) = r <;>
    norm_num [eq,Signed.Table.cap,unit]

def discount (j : J) (b : Bool) (x : Mask A) (s : J → Bool) : ℝ :=
  if number (Z j).code = 100 ∧ x (D.mark j) = 0 ∧ ((Z j).item x s).key = 55 ∧ s j = b
  then (5/6)/8 else 0

theorem physical_fee (j : J) (b : Bool) :
    rawPayment Z w j b x s = reference Z w j b x s + discount Z j b x s := by
  let p := Z j
  have he : (p.addr x s).2.1 = x (D.mark j) := by rw [p.addr_val]
  by_cases hm : x (D.mark j) = 0
  · change ((Z j).addr x s).2.1 = _ at he
    unfold rawPayment reference actualBill discount booked
    simp only [p,hm,he,ne_eq,not_true_eq_false,false_and,ite_false]
    rw [Profile.active_book x s (Z j) Z b hm]
    have hi := (Z j).state_ne s hm
    have hn : rightBit ((Z j).addr x s) = decide (s j = (Z j).zero) := by
      rw [Profile.addr_val]
      simp [rightBit,hm]
    simp only [actualBill,he,hm,zero_ne_one,ite_false]
    cases h0 : (Z j).zero <;> cases h1 : s j <;> cases b <;>
      simp [savings,hi,hn,h0,h1,full,unit] <;> split_ifs <;> norm_num
  · have hx : x (D.mark j) = 1 := (binary _).resolve_left hm
    change ((Z j).addr x s).2.1 = _ at he
    simp [rawPayment,hm,discount,booked,Profile.inactive_book x s _ _ _ hm,
      reference,actualBill,he,hx]
    split_ifs <;> simp_all <;> grind

end System
end Reservations.Selection
#print axioms Reservations.Selection.System.physical_fee
