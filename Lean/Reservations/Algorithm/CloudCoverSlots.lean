import CloudCoverSelect
import Reservations.PurchaseGraph

/-! Materializing one record for every paid occurrence. A split
column consults the chosen primary's address on each side. The two
fields of its rule are the labels to emit on the opposite side. -/
namespace Reservations.Paper.DirectedLP

abbrev Rule := Pair × List Pair
abbrev Ticket := ℕ × Rule × Rule
abbrev Receipt := Pair × Pair
abbrev Selection := List ℚ × List Pair

def emit (M : List Pair) (R : Rule) : ℕ :=
  if R.2.any (fun p => M.contains p) then R.1.1 else R.1.2

def repeats (q : ℚ) : List ℕ :=
  if q == 0 then [] else if q == 1 then [0] else [0,1]

def issue (s : Selection) (j : Ticket) : List Receipt :=
  (repeats (s.1.getD j.1 0)).map fun k =>
    ((j.1,k),emit s.2 j.2.1,emit s.2 j.2.2)

def paidSlots (s : Selection) (L : List Ticket) := L.flatMap (issue s)

def purchase (solve : SmallCut.Solver) (p : Query × List Ticket) :=
  let s := book solve p.1
  (s.2,paidSlots s p.2)

noncomputable section
open Finset Matrix Classical Cover Multi Purchase TSPGap
set_option maxHeartbeats 1600000
set_option maxRecDepth 7800
variable {n m : ℕ} {P I C : Type} [Fintype C] [Fintype I] [DecidableEq I]
  {a : C ≃ Fin m} {x : C → ℝ} {d : Dir I → ℕ} {z : List ℚ}
  {F : Offer n I P C} {take : Dir I ↪ Units x} {M : List Pair}

def splitMatches (F : Offer n I P C) (A : Split n I) (b : Bool) (i : C) :=
  ∃ e, F.buy i = .primary (A.direction b) e ∧ A.side b e = true

def ticketRule (F : Offer n I P C) (a : C ≃ Fin m) (d : Dir I → ℕ) (label : Edge n → ℕ)
    (i : C) (b : Bool) : Rule :=
  match F.buy i with
  | .primary _ e => ((0, if b then 0 else label e+1),[])
  | .extra e => ((0, if b then 0 else code label e),[])
  | .auxiliary A =>
    ((label (A.label b false)+1,label (A.label b true)+1),
      ((univ : Finset C).filter (splitMatches F A b)).toList.map
        (fun j => (d (A.direction b)+1,(a j).val)))

def tickets (F : Offer n I P C) (a : C ≃ Fin m) (d : Dir I → ℕ) (label : Edge n → ℕ) :=
  (univ : Finset C).toList.map fun i =>
    ((a i).val,ticketRule F a d label i false,ticketRule F a d label i true)

def records (F : Offer n I P C) (a : C ≃ Fin m) (label : Edge n → ℕ)
    (x : C → ℝ) (main : Dir I → Edge n) :=
  (univ : Finset C).toList.flatMap fun i =>
    (List.range (mult (x i))).map fun k =>
      (((a i).val,k),code label ((F.buy i).make main false),code label ((F.buy i).make main true))

theorem repeats_eq (q : ℚ) : repeats q = List.range (mult (q:ℝ)) := by
  by_cases h : q = 0
  · simp [h,repeats,mult]
  by_cases j : q = 1
  · simp [j,repeats,mult]
  have hq : (q:ℝ) ≠ 1 := by exact_mod_cast j
  simp [repeats,mult,h,j,hq]
  <;> rfl

theorem rule_correct (hd : Function.Injective d) (label : Edge n → ℕ)
    {main : Dir I → Edge n} (buy : ∀ t, F.buy (take t).1 = .primary t (main t))
    (hm : M = (univ : Finset (Dir I)).toList.map fun t => (d t+1,(a (take t).1).val))
    (i : C) (b : Bool) :
    emit M (ticketRule F a d label i b) = code label ((F.buy i).make main b) := by
  cases hi : F.buy i with
  | primary t e => cases b <;> simp [ticketRule,hi,emit,Buy.make,code]
  | extra e => cases b <;> simp [ticketRule,hi,emit,Buy.make,code]
  | auxiliary A =>
    have mem (j : C) : (d (A.direction b)+1,(a j).val) ∈ M ↔ (take (A.direction b)).1 = j := by
      simp [hm,hd.eq_iff,Fin.val_inj,a.injective.eq_iff]
    have side : (((univ : Finset C).filter (splitMatches F A b)).toList.map
        (fun j => (d (A.direction b)+1,(a j).val))).any (fun p => M.contains p) = true ↔
        A.side b (main (A.direction b)) = true := by
      simp [List.any_eq_true,mem,splitMatches,buy]
    simp only [ticketRule,hi,emit,side,Buy.make,Split.other,code]
    cases A.side b (main (A.direction b)) <;> rfl

theorem paid_correct (hd : Function.Injective d) (label : Edge n → ℕ)
    {main : Dir I → Edge n} (buy : ∀ t, F.buy (take t).1 = .primary t (main t))
    (hm : M = (univ : Finset (Dir I)).toList.map fun t => (d t+1,(a (take t).1).val)) :
    paidSlots (z,M) (tickets F a d label) = records F a label (readCopies a z) main := by
  simp only [paidSlots,tickets,List.flatMap_map,issue,repeats_eq,
    rule_correct hd label buy hm,records,readCopies]

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.paid_correct
