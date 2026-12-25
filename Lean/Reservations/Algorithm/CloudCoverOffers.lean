import Reservations.SignedPurchase
import CloudCoverSlots
import CloudCoverNumber
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Purchasing a numbered list of columns. Each arm of an auxiliary
column carries two physical labels and the true side of its split,
specified by the list of cities there. Column indices, ticket hits
and the linear objective are all computed from the same list. -/
namespace Reservations.Paper.DirectedLP
open SmallCut Flex

abbrev Header := ℕ × Pair × Pair
abbrev Arm := Pair × ℕ × Cell
abbrev Bid := Header × ℚ × Arm × Arm
abbrev Sheet := List Bid
abbrev Docket := List ℕ × Sheet
abbrev Auction := ((ℕ × Cells) × Sides) × Docket

def stub : Bid := ((0,(0,0),(0,0)),0,((0,0),0,[]),((0,0),0,[]))

def addressed (k : ℕ) (r : Header) : Wire := ((k,r.1),r.2)

def strings (B : Sheet) := (List.range B.length).map fun k => addressed k (B.getD k stub).1

def triggered (r : Arm) (v : Header) :=
  v.1 == r.2.1 && (r.2.2.contains v.2.2.1 || r.2.2.contains v.2.2.2)

def armRule (W : List Wire) (r : Arm) : Rule :=
  (r.1,(W.filter (fun v => triggered r (v.1.2,v.2))).map (fun v => (v.1.2,v.1.1)))

def priceTags (B : Sheet) := B.map fun v => v.2.1

def receiptFor (W : List Wire) (k : ℕ) (b : Bid) : Ticket :=
  (k,armRule W b.2.2.1,armRule W b.2.2.2)

def slips (B : Sheet) :=
  (List.range B.length).map fun k => receiptFor (strings B) k (B.getD k stub)

noncomputable section
open Finset Matrix Classical Cover Multi Purchase Purchase.Offer Purchase.Offer.Diagram TSPGap
set_option maxHeartbeats 1500000
set_option maxRecDepth 7900
variable {n : ℕ} {P I C : Type} [Fintype C] [Fintype I] [DecidableEq I]
  {u : P → ℕ} {d : Dir I → ℕ} {label : Edge n → ℕ} {c : Edge n → ℝ}
  {F : Offer n I P C} {B : Sheet} {m : ℕ} {a : C ≃ Fin m}

def header (F : Offer n I P C) (u : P → ℕ) (d : Dir I → ℕ) (j : C) : Header :=
  (code d (F.scope j).direction,tag u F.parent (F.scope j), (F.edge j).1.val,(F.edge j).2.val)

def arm (v : Bid) (b : Bool) : Arm := if b then v.2.2.2 else v.2.2.1

def face (label : Edge n → ℕ) (b : Bool) (q : Buy n I) : Pair :=
  match q with
  | .primary _ e => (0,if b then 0 else label e+1)
  | .extra e => (0,if b then 0 else code label e)
  | .auxiliary A => (label (A.label b false)+1,label (A.label b true)+1)

def hit (F : Offer n I P C) (j : C) (b : Bool) (k : C) : Prop :=
  match F.buy j with
  | .auxiliary A => splitMatches F A b k
  | _ => False

structure ValidBid (F : Offer n I P C) (c : Edge n → ℝ) (label : Edge n → ℕ)
    (u : P → ℕ) (d : Dir I → ℕ) (j : C) (v : Bid) : Prop where
  layout : v.1 = header F u d j
  cost : (v.2.1 : ℝ) = costs F c j
  emit : ∀ b, (arm v b).1 = face label b (F.buy j)
  locate : ∀ b k, triggered (arm v b) (header F u d k) = true ↔ hit F j b k

def ValidSheet (F : Offer n I P C) (c : Edge n → ℝ) (label : Edge n → ℕ)
    (u : P → ℕ) (d : Dir I → ℕ) (B : Sheet) :=
  ∃ f : C → Bid, Lists B f ∧ ∀ j, ValidBid F c label u d j (f j)

def SlotsValid (F : Offer n I P C) (c : Edge n → ℝ) (label : Edge n → ℕ)
    (u : P → ℕ) (d : Dir I → ℕ) (B : Sheet) (a : C ≃ Fin (priceTags B).length) :=
  ∀ j, ValidBid F c label u d j (B.getD (a j).val stub)

theorem ValidSheet.number (h : ValidSheet F c label u d B) :
    ∃ a : C ≃ Fin (priceTags B).length, SlotsValid F c label u d B a := by
  obtain ⟨f,hf,valid⟩ := h
  obtain ⟨a,ha⟩ := hf.number stub
  refine ⟨a.trans (finCongr (by simp [priceTags])),fun j => ?_⟩
  change ValidBid F c label u d j (B.getD (a j).val stub)
  rw [ha]
  exact valid j

variable {a' : C ≃ Fin (priceTags B).length}

theorem tags_perm (a : C ≃ Fin (priceTags B).length) :
    Lists (List.range B.length) (fun i => (a i).val) := by
  rw [show B.length = (priceTags B).length by simp [priceTags]]
  exact lists_range a

theorem SlotsValid.prices (h : SlotsValid F c label u d B a') :
    readCopies a' (priceTags B) = costs F c := by
  funext i
  have ee (k : ℕ) : (priceTags B).getD k 0 = (B.getD k stub).2.1 := by
    rw [priceTags,List.getD_eq_getElem?_getD,List.getElem?_map,List.getD_eq_getElem?_getD]
    cases B[k]? <;> rfl
  rw [readCopies,ee]
  exact (h i).cost

theorem SlotsValid.strings_perm (h : SlotsValid F c label u d B a') :
    Lists (strings B) (wire a' Fin.val u d F.scope F.parent F.edge) := by
  have e := (tags_perm a').map (fun k => addressed k (B.getD k stub).1)
  unfold Lists at *
  apply e.trans
  apply List.Perm.of_eq
  exact List.map_congr_left fun i _ => by rw [(h i).layout]; rfl

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.ValidSheet.number
#print axioms Reservations.Paper.DirectedLP.SlotsValid.strings_perm
