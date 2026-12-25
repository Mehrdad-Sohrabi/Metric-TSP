import Reservations.DonorNextExactGrid

/-! # §13. Independence of the three zero pivots in either physical order -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)


namespace HighExact
open LocalBits OneHigh SharedBits PartnerCharge
variable {R : Type} {x : Mask A} {s : J → Bool}
    (B : RowPair D (row p))
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (eq : q.i = i) (e : D.mark j = D.mark k + D.value i b)
    (hi : high p) (once : ¬twice D (row p))

theorem switch [Fintype R] {r : R → A} {u v : A} (fr : D.Fresh (adjoin u (adjoin v r))) :
    D.Fresh (adjoin v (adjoin u r)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    let z : Option (Option R) → F :=
      fun x => x.elim (w (some none)) (fun l => l.elim (w none) (fun k => w (some (some k))))
    have e : combination (adjoin u (adjoin v r)) z = 0 := by
      change (∑ i,z i • adjoin u (adjoin v r) i) = 0
      change (∑ i,w i • adjoin v (adjoin u r) i) = 0 at hw
      rw [Fintype.sum_option,Fintype.sum_option] at hw ⊢
      rw [add_left_comm]
      exact hw
    have h : z = 0 := fr.inj (e.trans (map_zero _).symm)
    funext i
    rcases i with _|(_|i)
    · exact congrFun h (some none)
    · exact congrFun h none
    · exact congrFun h (some (some i))
  rintro (_|_|i)
  · exact fr.bounded (some none)
  · exact fr.bounded none
  exact fr.bounded (some (some i))

def pivots (p : D.SinglePair j) (i : J) (b : Bool) (r : R → A) :=
  adjoin (D.value p.k p.c) (adjoin (D.value p.i p.b) (adjoin (D.value i b) r))

theorem two [Fintype R] {r : R → A} {u v : J} {a c : Bool}
    (fr : D.Fresh r) (low : ∀ l, D.Below (D.ht u) (r l)) (lt : D.ht u < D.ht v) :
    D.Fresh (adjoin (D.value v c) (adjoin (D.value u a) r)) :=
  D.adjoin_fresh (D.adjoin_fresh fr (D.top u a) (D.bound _) low) (D.top v c) (D.bound _) (by
    rintro (_|l)
    · exact value_below_of_lt _ lt
    exact fun k hk => low l k (lt.le.trans hk))

theorem third [Fintype R] {r : R → A}
    (fr : D.Fresh (adjoin (D.value p.i p.b) (adjoin (D.value i b) r)))
    (lt : D.ht i < D.ht p.k) (lo : ∀ l, D.Below (D.ht p.i) (r l)) :
    D.Fresh (pivots p i b r) :=
  D.adjoin_fresh fr (D.top p.k p.c) (D.bound _) (by
    rintro (_|_|l)
    · exact value_below_of_lt _ p.earlier
    · exact value_below_of_lt _ lt
    exact fun k hk => lo l k (p.earlier.le.trans hk))

include reg hh adj eq e hi
theorem independent : D.Fresh (pivots p i b (OneHigh.rows B)) := by
  obtain ⟨a,c⟩ := QSingle.order B reg hh adj eq e
  have lt := OneHigh.lower B reg hh hi
  apply third _ c (below_rows B lt)
  have ne : D.ht p.i ≠ D.ht i := fun h => (edge reg hh adj p q e).flip.p_exclusive hh eq (D.inj h)
  rcases lt_or_gt_of_ne ne with u|u
  · exact switch (two (OneHigh.independent B hh) (below_rows B lt) u)
  exact two (OneHigh.independent B hh) (D.pair_lower B.a B.b a (B.lt.trans a)) u

theorem independent_alt (fr : D.Fresh (adjoin (D.mark p.i) (OneHigh.rows B)))
    (lt : D.ht p.i < D.ht i) : D.Fresh (pivots p i b (adjoin (D.mark p.i) (OneHigh.rows B))) := by
  have low : ∀ l, D.Below (D.ht p.i) (adjoin (D.mark p.i) (OneHigh.rows B) l) := by
    rintro (_|l)
    · exact D.mark_lower _
    exact below_rows B (OneHigh.lower B reg hh hi) l
  exact third (switch (two fr low lt)) (QSingle.order B reg hh adj eq e).2 low

theorem independent_swap (fr : D.Fresh (adjoin (D.mark p.i) (adjoin (D.value i b) (OneHigh.rows B))))
    (lt : D.ht i < D.ht p.i) : D.Fresh (pivots p i b (adjoin (D.mark p.i) (OneHigh.rows B))) := by
  have low : ∀ l, D.Below (D.ht p.i) (adjoin (D.mark p.i) (OneHigh.rows B) l) := by
    rintro (_|l)
    · exact D.mark_lower _
    exact below_rows B (OneHigh.lower B reg hh hi) l
  apply third _ (QSingle.order B reg hh adj eq e).2 low
  exact D.adjoin_fresh (switch fr) (D.top p.i p.b) (D.bound _) (by
    rintro (_|l)
    · exact value_below_of_lt _ lt
    exact low l)

end HighExact

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighExact.independent
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighExact.independent_swap
