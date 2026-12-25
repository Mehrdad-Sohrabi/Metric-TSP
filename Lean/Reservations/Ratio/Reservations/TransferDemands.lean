import Reservations.TransferChoices
import Reservations.TransferGifts

/-!
# The event demands at each owner

The unmarked charge is the union of the assigned singletons.
For a marked type-zero owner the full regime and the active triples
are paid first. A covered vertex pays no additional amount. An incident
pair with a fully funded neighbor can always be omitted. A type-one
triple is also omitted if one of its three slots pays the entire unit,
including through a guaranteed negative increase at a type-zero vertex.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 1400000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {x : Mask A} {s : J → Bool}
    {i j k : J} {b : Bool}

def full (D : System I J A) (j : J) (x : Mask A) :=
  x (D.mark j) = 0 ∧ ∃ M b, D.Top (D.ht M) (D.mark j) ∧
    x (D.mark j + D.value M b) = 0 ∧ x (D.mark M) = 0

def upfront (Z : D.Family) (j : J) (x : Mask A) (s : J → Bool) : Prop :=
  number (Z j).code = 0 ∧ (full D j x ∨ D.TripleEvent x s j)

def funded (Z : D.Family) (i : J) (b : Bool) (x : Mask A) (s : J → Bool) : Prop :=
  1 ≤ slotCredit Z i b x s ∨ (s i ≠ b ∧ upfront Z i x s)

def outstanding (Z : D.Family) (j : J) (x : Mask A) (s : J → Bool) :=
  x (D.mark j) = 0 ∧ ∃ i k l b c e, i ≠ k ∧ i ≠ l ∧ k ≠ l ∧
    D.mark j = D.value i b + (D.value k c + D.value l e) ∧
    x (D.mark i) = 0 ∧ x (D.mark k) = 0 ∧ x (D.mark l) = 0 ∧
    Even (pop (decide (s i = b)) + pop (decide (s k = c)) + pop (decide (s l = e))) ∧
    ¬funded Z i b x s ∧ ¬funded Z k c x s ∧ ¬funded Z l e x s

theorem outstanding.event (h : outstanding Z j x s) : D.TripleEvent x s j := by
  obtain ⟨a,i,k,l,b,c,e,ab,ac,bc,eq,hi,hk,hl,sign,_⟩ := h
  exact ⟨a,i,k,l,b,c,e,ab,ac,bc,eq,hi,hk,hl,sign⟩

theorem zero_not_protected (z : number (Z j).code = 0) : ¬(Z j).protectedAt x s := by
  unfold Profile.protectedAt protectedPair
  rw [z]
  norm_num

theorem empty_code (reg : D.Regular) (hh : D.Distinct)
    (u : unmarked D j) : number (Z j).code = 0 := by
  have no := unmarked_no reg hh u
  cases Z j with
  | empty n => exact code_empty n
  | single q => exact (no ⟨q.k,q.i,q.c,q.b,q.earlier,q.pair.trans (add_comm _ _)⟩).elim
  | double P => exact (no ⟨P.i,P.k,P.d,P.b,P.lt,P.left⟩).elim

theorem upfront.marked (reg : D.Regular) (hh : D.Distinct)
    (h : upfront Z j x s) : ¬unmarked D j := by
  intro u
  rcases h.2 with ⟨_,M,b,t,_⟩|tr
  · exact u M (D.unique_top t (D.height_top reg (hh.nz j)))
  exact unmarked_no_triple reg hh u x s tr

/-- A lower inactive mark guarantees that an uncovered strict
test at this owner cannot itself be dropped by the three reductions. -/
def locked (Z : D.Family) (j : J) (x : Mask A) :=
  ∃ p : D.SinglePair j, Z j = .single p ∧ x (D.mark p.i) ≠ 0

theorem unlocked {q : D.SinglePair j} (hz : Z j = .single q) (act : x (D.mark q.i) = 0) :
    ¬locked Z j x := by
  rintro ⟨p,h,np⟩
  have eq := Profile.single.inj (h.symm.trans hz)
  subst p
  exact np act

/-- Payment by an uncovered strict test strictly below the current
top. The lock prevents recursive omissions of both payments. -/
def reserve (Z : D.Family) (j : J) (x : Mask A) (s : J → Bool) : Prop :=
  locked Z j x ∧ ∃ k i b, level D k < level D j ∧
    D.PairEventAt x s j k i b ∧ ¬(Z k).protectedAt x s

def chargeable (Z : D.Family) (j k : J) (x : Mask A) (s : J → Bool) :=
  (level D k < level D j ∧ locked Z j x) ∨ (¬upfront Z k x s ∧ ¬reserve Z k x s)

namespace Allocation
variable (u : Allocation Z) (a : Tickets D)

/-- Shared charge after the full-payment omissions. -/
def edgeCharge (j : J) (r : J × J × Bool) : Draw J A := fun x s =>
  if D.PairEventAt x s j r.1 r.2.1 r.2.2 ∧ ¬(Z r.1).protectedAt x s ∧ chargeable Z j r.1 x s
  then u.S.σ j r.1 r.2.1 r.2.2 x s else 0

def edgeMax (j : J) : Draw J A := fun x s => ⨆ r, u.edgeCharge j r x s

def main (Z : D.Family) (j : J) (x : Mask A) (s : J → Bool) : Prop :=
  upfront Z j x s ∨ D.SingleEvent x s j ∨ outstanding Z j x s

def due (j : J) : Draw J A := fun x s =>
  if unmarked D j then a.demand j x s
  else if (Z j).protectedAt x s then 0
  else max (ind (main Z j x s)) (u.edgeMax j x s)

theorem edge_limits (j : J) (r : J × J × Bool) (x : Mask A) (s : J → Bool) :
    0 ≤ u.edgeCharge j r x s ∧ u.edgeCharge j r x s ≤ 1 := by
  rw [edgeCharge]
  split
  · exact ⟨u.S.nonneg _ _ _ _ _ _,u.S.le_one _ _ _ _ _ _⟩
  norm_num

theorem due_limits (j : J) (x : Mask A) (s : J → Bool) :
    0 ≤ u.due a j x s ∧ u.due a j x s ≤ 1 := by
  rw [due]
  split
  · exact ⟨ind_nonneg _,ind_le_one _⟩
  split
  · norm_num
  exact ⟨le_max_of_le_left (ind_nonneg _),max_le (ind_le_one _)
    (Real.iSup_le (fun r => (u.edge_limits j r x s).2) zero_le_one)⟩

theorem get_edge (e : D.PairEventAt x s j k i b)
    (oj : ¬ (Z j).protectedAt x s) (ok : ¬ (Z k).protectedAt x s)
    (off : chargeable Z j k x s) (mk : ¬unmarked D j) :
    u.S.σ j k i b x s ≤ u.due a j x s := by
  rw [due,ite_eq_right mk,ite_eq_right oj]
  apply le_max_of_le_right
  have bd : BddAbove (Set.range fun r => u.edgeCharge j r x s) :=
    ⟨1,by rintro _ ⟨r,rfl⟩; exact (u.edge_limits _ _ _ _).2⟩
  have h := le_ciSup bd (k,i,b)
  simpa only [edgeMax,edgeCharge,ite_eq_left (show D.PairEventAt x s j k i b ∧ _ ∧ _ from ⟨e,ok,off⟩)] using h

theorem get_main (mk : ¬unmarked D j) (off : ¬ (Z j).protectedAt x s)
    (h : main Z j x s) : 1 ≤ u.due a j x s := by
  rw [due,ite_eq_right mk,ite_eq_right off]
  exact le_max_of_le_left (one_le_ind h)

theorem get_ticket (mk : unmarked D j) (act : x (D.mark j) = 0) (pc : D.PositiveC x s i b)
    (hit : (i,b) ∈ a.picks j) : 1 ≤ u.due a j x s := by
  rw [due,ite_eq_left mk,Tickets.demand]
  exact one_le_ind ⟨act,(i,b),hit,pc⟩

theorem get_full (reg : D.Regular) (hh : D.Distinct) (h : upfront Z j x s) :
    1 ≤ u.due a j x s :=
  u.get_main a (h.marked reg hh) (zero_not_protected h.1) (.inl h)

theorem clear_high (reg : D.Regular) (hh : D.Distinct)
    (h0 : number (Z j).code ≠ 0) (h1 : number (Z j).code ≠ 100) :
    u.due a j x s = 0 := by
  have zero := u.clear j h0 h1 x s
  have mk : ¬unmarked D j := fun h => h0 (empty_code reg hh h)
  have no : ¬main Z j x s := by
    rintro (h|h|h)
    · exact h0 h.1
    · linarith only [zero,u.has_single h]
    linarith only [zero,u.has_triple h.event]
  have low := (u.due_limits a j x s).1
  apply le_antisymm _ low
  rw [due,ite_eq_right mk]
  split
  · exact le_rfl
  apply max_le (by simp [ind,no])
  apply Real.iSup_le _ le_rfl
  intro r
  unfold edgeCharge
  split
  next hit => exact (u.has_pair hit.1).trans_eq zero
  exact le_rfl

theorem get_reserve (reg : D.Regular) (hh : D.Distinct)
    (off : ¬(Z j).protectedAt x s) (h : reserve Z j x s) :
    1 ≤ u.due a j x s := by
  obtain ⟨lock,k,i,b,lt,ev,ok⟩ := h
  have mk : ¬unmarked D j := fun n => n _ (strict_top reg hh ev.2.2.1 lt)
  have hit := u.get_edge a ev off ok (.inl ⟨lt,lock⟩) mk
  rwa [u.higher ev lt] at hit

theorem pair_cost (reg : D.Regular) (hh : D.Distinct)
    (ev : D.PairEventAt x s j k i b) (oj : ¬(Z j).protectedAt x s)
    (ok : ¬(Z k).protectedAt x s) :
    1 ≤ u.due a j x s + u.due a k x s := by
  have j0 := (u.due_limits a j x s).1
  have k0 := (u.due_limits a k x s).1
  have rev : D.PairEventAt x s k j i b :=
    ⟨ev.2.1,ev.1,(cancel_right ev.2.2.1).symm,ev.2.2.2⟩
  by_cases payj : upfront Z j x s
  · exact (u.get_full a reg hh payj).trans (le_add_of_nonneg_right k0)
  by_cases payk : upfront Z k x s
  · exact (u.get_full a reg hh payk).trans (le_add_of_nonneg_left j0)
  by_cases rj : reserve Z j x s
  · exact (u.get_reserve a reg hh oj rj).trans (le_add_of_nonneg_right k0)
  by_cases rk : reserve Z k x s
  · exact (u.get_reserve a reg hh ok rk).trans (le_add_of_nonneg_left j0)
  have ck : chargeable Z j k x s := .inr ⟨payk,rk⟩
  have cj : chargeable Z k j x s := .inr ⟨payj,rj⟩
  by_cases uj : unmarked D j
  · rcases le_or_gt (level D k) (level D j) with le|lt
    · obtain ⟨same,_,uk⟩ := unmarked_pair reg hh uj ev.2.2.1 le
      rcases a.pair j k i b uj same ev.2.2.1 with jhit|khit
      · exact (u.get_ticket a uj ev.1 ev.2.2.2 jhit).trans (le_add_of_nonneg_right k0)
      exact (u.get_ticket a uk ev.2.1 ev.2.2.2 khit).trans (le_add_of_nonneg_left j0)
    have mk : ¬unmarked D k := fun h => h _ (strict_top reg hh rev.2.2.1 lt)
    have h := u.get_edge a rev ok oj cj mk
    rw [u.higher rev lt] at h
    exact h.trans (le_add_of_nonneg_left j0)
  by_cases uk : unmarked D k
  · have lt : level D k < level D j := by
      by_contra! le
      exact uj (unmarked_pair reg hh uk rev.2.2.1 le).2.2
    have h := u.get_edge a ev oj ok ck uj
    rw [u.higher ev lt] at h
    exact h.trans (le_add_of_nonneg_right k0)
  exact (u.S.cover _ _ _ _ _ _ ev).trans
    (add_le_add (u.get_edge a ev oj ok ck uj) (u.get_edge a rev ok oj cj uk))
end Allocation
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.Allocation.pair_cost
