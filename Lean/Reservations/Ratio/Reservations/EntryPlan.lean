import Reservations.FamilyAverage
import Reservations.SeedDonors

/-!
# The reference prices in a single plan

At active entries the reference price uses the one-eighth discount.
At a retained A slot a negative coefficient receives the cap. The
reference plan computes means and will be compared with the actual
cut-feasible adjustments.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1000000

def actualBill (u : Data) (r good : Bool) (l h : ℝ) :=
  if u.2.1 = 1 then
    if decide (u.1 = 1) = r ∧ good then l else 3/2
  else if r then h else l

def retained (a h : F) (r : Bool) : ℝ :=
  if (if r then a+h else a) = 0 then 1 else 0
def slope (h : F) (s r : Bool) : ℝ :=
  if h = 0 ∧ s = r then -1 else 1

theorem slot_bill_eval (u : Data) (r good : Bool) (l h : ℝ) :
    (slotBill r good u).evaluate l h =
    1/2+3/10*(retained u.1 u.2.1 r*slope u.2.1 u.2.2 r) -
      1/5*(retained u.1 u.2.1 r*slope u.2.1 u.2.2 r*actualBill u r good l h) := by
  obtain ⟨a,b,s⟩ := u
  rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl <;>
    cases r <;> cases good <;> cases s <;>
    simp [slotBill,Bill.evaluate,retained,slope,actualBill,double_zero] <;> ring

theorem mark_bill_eval (u : Data) (g : Bool → Bool) (l h : ℝ) :
    (markBill u).evaluate l h = 1/2+1/10*(if u.2.1 = 0 then 1 else 0) -
      1/5*((if u.2.1 = 0 then 1 else 0) *
        (actualBill u true (g true) l h + actualBill u false (g false) l h)) := by
  obtain ⟨a,b,s⟩ := u
  rcases binary b with rfl|rfl <;> norm_num [markBill,Bill.evaluate,actualBill] ; ring

namespace System
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} {j : J}
  (p : D.Profile j) (Z : D.Family) (x : Mask A) (s : J → Bool)

def Profile.amountAt (p : D.Profile j) (Z : D.Family) (x : Mask A) (s : J → Bool) (r : Bool) :=
  padding (fun a => entryFee p.code r (p.read x s) (p.first Z x s a) (p.next Z x s a) /
    (unit:ℝ))/4

theorem Profile.aligned (p : D.Profile j) (Z : D.Family) (x : Mask A) (s : J → Bool)
    (g : Data → Bill) :
    p.quoteAt Z g x s = (g (p.addr x s)).evaluate (p.amountAt Z x s false) (p.amountAt Z x s true) := by
  simp only [quoteAt,amountAt,historyQuote,addr,padding,Bill.evaluate]
  ring

theorem Profile.held (p : D.Profile j) (x : Mask A) (s : J → Bool) (b : Bool) :
    retained (p.addr x s).1 (p.addr x s).2.1 (p.zero ^^ b) = miss (D.value j b) x := by
  rw [p.addr_val]
  by_cases he : p.zero = b
  · simp [he,retained,miss,ind]
  · have e : b = !p.zero := by cases b <;> cases h : p.zero <;> simp_all
    have eq : D.value j (!p.zero) = D.value j p.zero + D.mark j := by
      rw [← D.partner _ _,← add_assoc,double_zero,zero_add]
    simp [e,eq,retained,miss,ind]

theorem Profile.sign (p : D.Profile j) (x : Mask A) (s : J → Bool) (b : Bool) :
    slope (p.addr x s).2.1 (p.addr x s).2.2 (p.zero ^^ b) = D.dir j b x s := by
  rw [p.addr_val]
  cases p.zero <;> cases b <;> cases h : s j <;> simp [slope,dir,h]

def reference (Z : D.Family) (w : J → Bool → ℝ) (j : J) (b : Bool)
    (x : Mask A) (s : J → Bool) :=
  let p := Z j
  actualBill (p.addr x s) (p.zero ^^ b) (decide (0 ≤ w j b))
    (p.amountAt Z x s false) (p.amountAt Z x s true)

theorem ref_slot (w : J → Bool → ℝ) (j : J) (b : Bool) :
    let p := Z j
    p.quoteAt Z (slotBill (p.zero ^^ b) (decide (0 ≤ w j b))) x s =
    1/2 + 3/10*(miss (D.value j b) x * D.dir j b x s) -
      1/5*(miss (D.value j b) x * D.dir j b x s * reference Z w j b x s) := by
  intro p
  rw [p.aligned,slot_bill_eval,p.held,p.sign]
  rfl

theorem ref_mark (w : J → Bool → ℝ) (j : J) :
    (Z j).quoteAt Z markBill x s = 1/2 + 1/10*miss (D.mark j) x -
      1/5*(miss (D.mark j) x * (reference Z w j true x s+reference Z w j false x s)) := by
  rw [Profile.aligned]
  let p := Z j
  let g := fun r => decide (0 ≤ w j (p.zero ^^ r))
  rw [mark_bill_eval _ g]
  have he : (p.addr x s).2.1 = x (D.mark j) := by rw [p.addr_val]
  simp only [reference,g,p,miss,ind] at he ⊢
  rw [he]
  by_cases hm : x (D.mark j) = 0 <;> cases (Z j).zero <;> simp [hm] <;> ring

end System
end Reservations.Selection
#print axioms Reservations.Selection.System.ref_slot
#print axioms Reservations.Selection.System.ref_mark
