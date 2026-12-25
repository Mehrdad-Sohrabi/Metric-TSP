import Reservations.DonorTurn

/-!
# §13, assigning exceptions on complete-pair edges

The first endpoint takes all equal-height events and every event on
which the lower mark is nonzero. Remaining events are charged to
the upper triple at the opposite endpoint. Only adjacent vertices
are considered. A vertex cannot take two such exceptions at once.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.EmptyRow
open Finset Parity Classical FixedShares DonorTickets SharedBits
set_option maxHeartbeats 2700000
set_option maxRecDepth 14000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool}
    {p : D.SinglePair j} {q : D.SinglePair k}
    {x : Mask A} {s : J → Bool}

def atHome (Z : D.Family) (j k : J) (x : Mask A) (s : J → Bool) :=
  ∃ p : D.SinglePair j, ∃ i b, Z j = .single p ∧ ¬D.Represented (row p) ∧
    live Z j k i b x s ∧ x (D.mark p.k) = 0 ∧
    (D.height (D.mark p.k) = D.ht p.i ∨ x (D.mark p.i) ≠ 0)

def fromOther (Z : D.Family) (j k : J) (x : Mask A) (s : J → Bool) :=
  ∃ q : D.SinglePair k, ∃ i b, Z k = .single q ∧ ¬D.Represented (row q) ∧
    live Z k j i b x s ∧ x (D.mark q.k) = 0 ∧
    D.height (D.mark q.k) ≠ D.ht q.i ∧ x (D.mark q.i) = 0

def rescue (Z : D.Family) : Omitted J A := fun j k x s =>
  atHome Z j k x s ∨ fromOther Z j k x s

theorem genuine (a : rescue Z j k x s) : ∃ i b, live Z j k i b x s := by
  rcases a with ⟨_,i,b,_,_,ev,_⟩|⟨_,i,b,_,_,ev,_⟩
  · exact ⟨i,b,ev⟩
  exact ⟨i,b,ev.swap⟩

theorem no_primary (h : Adj Z j k) (a : rescue Z j k x s) :
    x (D.mark j) = 0 ∧ ¬primary Z j x s := by
  obtain ⟨_,_,ev⟩ := genuine a
  exact ⟨ev.2.1.1,fun t => ev.2.2.1 (.inr (.inr ⟨h.facts.1.1,t⟩))⟩

theorem ineligible (hp : Z j = .single p) (yes : D.Represented (row p)) :
    ¬atHome Z j k x s := by
  rintro ⟨r,_,_,h,n,_⟩
  obtain rfl := Profile.single.inj (hp.symm.trans h)
  exact n yes

variable (reg : D.Regular) (hh : D.Distinct)
include reg hh

theorem receiving (h : Adj Z j k) (p : D.SinglePair j) (a : fromOther Z j k x s) :
    D.Represented (row p) ∧ D.mark k = D.mark j + D.value p.i (!p.b) ∧
    D.height (D.mark p.k) < D.ht p.i := by
  obtain ⟨q,i,b,_,no,ev,_,diff,_⟩ := a
  have e := ev.2.1.2.2.1
  obtain ⟨eq,opp,mark⟩ := complete reg hh h.symm p no e
  refine ⟨(opposite reg hh h.symm no e p).2.1,by rw [eq,opp,Bool.not_not];exact e,?_⟩
  rw [←(upper_opposite reg hh h.symm q p).1,eq]
  exact (higher reg hh mark diff).2

theorem exclusive (h : Adj Z j k) (g : Adj Z j l) (ne : k ≠ l)
    (a : rescue Z j k x s) (c : rescue Z j l x s) : False := by
  obtain ⟨p,hp⟩ := h.is_single
  by_cases yes : D.Represented (row p)
  · have e := (receiving reg hh h p (a.resolve_left (ineligible hp yes))).2.1
    have f := (receiving reg hh g p (c.resolve_left (ineligible hp yes))).2.1
    exact ne (hh.inj (e.trans f.symm))
  obtain ⟨q,_⟩ := h.symm.is_single
  obtain ⟨r,_⟩ := g.symm.is_single
  obtain ⟨i,b,ab⟩ := genuine a
  obtain ⟨u,v,cd⟩ := genuine c
  exact neighbor_exclusion reg hh h yes ab.2.1.2.2.1 q r g cd.2.1.2.2.1 ne ab cd

theorem active (h : Adj Z j k) (hp : Z j = .single p)
    (a : fromOther Z j k x s) :
    ¬(Z j).protectedAt x s ∧ ∃ B : RowPair D (row p), Isolated.activeTriple p B.u B.t B.a B.b x s := by
  obtain ⟨q,i,b,hq,no,ev,act,diff,low⟩ := a
  obtain ⟨_,_,lt,roweq,event⟩ := turn reg hh h.symm no hq hp ev act low diff
  exact ⟨fun t => ev.2.2.2 (.inl t),⟨p.i,q.i,!p.b,q.b,lt,roweq⟩,event⟩

omit hh reg in
theorem excluded (hp : Z j = .single p) (un : ¬D.Represented (row p))
    (ev : remainder Z (rescue Z) j k i b x s) : x (D.mark p.k) ≠ 0 := by
  intro act
  by_cases a : D.height (D.mark p.k) = D.ht p.i ∨ x (D.mark p.i) ≠ 0
  · exact ev.2.1 (.inl ⟨p,i,b,hp,un,ev.1,act,a⟩)
  push Not at a
  exact ev.2.2 (.inr ⟨p,i,b,hp,un,ev.1,act,a⟩)

theorem remaining_1024 (h : Adj Z j k) (hp : Z j = .single p)
    (un : ¬D.Represented (row p)) (e : D.mark j = D.mark k + D.value i b) :
    ticks D (remainder Z (rescue Z) j k i b) ≤ 1024 :=
  (ticks_mono (fun _ _ hit => ⟨hit.1,excluded hp un hit⟩)).trans
    (inactive_limit reg hh h e p.k)

end Reservations.Selection.System.Transfer.EmptyRow
#print axioms Reservations.Selection.System.Transfer.EmptyRow.exclusive
#print axioms Reservations.Selection.System.Transfer.EmptyRow.remaining_1024
