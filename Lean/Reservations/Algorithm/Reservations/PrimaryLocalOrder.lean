import Reservations.PrimaryLocalChain
import Reservations.TransferPathFacts
/-!
# Ordering a positive connected support in the represented flow
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares
open Finset Parity LocalBits Classical PathHall
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {s : Finset J}
    (G : PathFacts Z) (h : Connected (demand Z) s)

inductive Ordered (Z : D.Family) (s : Finset J) : Prop
  | one (a : J) (eq : s = {a})
  | two (a b : J) (eq : s = {a,b}) (ab : Adj Z a b)
  | three (a b c : J) (eq : s = {a,b,c}) (ab : Adj Z a b) (bc : Adj Z b c) (ac : a ≠ c)
  | four (a b c d : J) (eq : s = {a,b,c,d}) (ab : Adj Z a b) (bc : Adj Z b c)
      (cd : Adj Z c d) (ac : a ≠ c) (bd : b ≠ d)

include G h
theorem close_four {a b c d : J} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (ab : Adj Z a b) (bc : Adj Z b c) (cd : Adj Z c d) (ac : a ≠ c) (bd : b ≠ d) :
    Ordered Z s := by
  by_cases eq : s = {a,b,c,d}
  · exact .four a b c d eq ab bc cd ac bd
  have sub : ({a,b,c,d} : Finset J) ⊂ s :=
    Finset.ssubset_iff_subset_ne.mpr ⟨by simp [Finset.insert_subset_iff,ha,hb,hc,hd],Ne.symm eq⟩
  obtain ⟨i,hi,x,_,hx,e⟩ := h.2 _ sub (insert_nonempty ..)
  simp only [mem_insert,mem_singleton,not_or] at hi hx
  obtain ⟨xa,xb,xc,xd⟩ := hx
  rcases hi with rfl|rfl|rfl|rfl
  · exact (G.no_five (G.symm e) ab bc cd xb ac bd xd).elim
  · exact (G.degree_two (G.symm ab) bc e ac (Ne.symm xc) (Ne.symm xa)).elim
  · exact (G.degree_two (G.symm bc) cd e bd (Ne.symm xd) (Ne.symm xb)).elim
  exact (G.no_five ab bc cd e ac bd (Ne.symm xc) (Ne.symm xa)).elim

theorem close_three {a b c : J} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (ab : Adj Z a b) (bc : Adj Z b c) (ac : a ≠ c) : Ordered Z s := by
  by_cases eq : s = {a,b,c}
  · exact .three a b c eq ab bc ac
  have sub : ({a,b,c} : Finset J) ⊂ s :=
    Finset.ssubset_iff_subset_ne.mpr ⟨by simp [Finset.insert_subset_iff,ha,hb,hc],Ne.symm eq⟩
  obtain ⟨i,hi,x,hs,hx,e⟩ := h.2 _ sub (insert_nonempty ..)
  simp only [mem_insert,mem_singleton,not_or] at hi hx
  obtain ⟨xa,xb,xc⟩ := hx
  rcases hi with rfl|rfl|rfl
  · exact close_four G h hs ha hb hc (G.symm e) ab bc xb ac
  · exact (G.degree_two (G.symm ab) bc e ac (Ne.symm xc) (Ne.symm xa)).elim
  exact close_four G h ha hb hc hs ab bc e ac (Ne.symm xb)

theorem order_support : Ordered Z s := by
  obtain ⟨a,ha⟩ := h.1
  by_cases eq : s = {a}
  · exact .one a eq
  have sub : ({a} : Finset J) ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨by simp [ha],Ne.symm eq⟩
  obtain ⟨i,hi,b,hb,_,ab⟩ := h.2 _ sub (singleton_nonempty _)
  obtain rfl := mem_singleton.mp hi
  by_cases eq : s = {i,b}
  · exact .two i b eq ab
  have sub : ({i,b} : Finset J) ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨by simp [Finset.insert_subset_iff,ha,hb],Ne.symm eq⟩
  obtain ⟨j,hj,c,hc,out,e⟩ := h.2 _ sub (insert_nonempty ..)
  simp only [mem_insert,mem_singleton,not_or] at hj out
  rcases hj with rfl|rfl
  · exact close_three G h hc ha hb (G.symm e) ab out.2
  exact close_three G h ha hb hc ab e (Ne.symm out.1)

#print axioms order_support
end Reservations.Selection.System.Transfer.FixedShares
