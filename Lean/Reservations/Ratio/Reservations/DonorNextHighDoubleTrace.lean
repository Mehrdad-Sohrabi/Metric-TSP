import Reservations.DonorNextHighDoubleGrid

/-! # §13. Lifting the double grid to the observed masks -/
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


namespace HighDouble
open LocalBits UpperPanel SharedBits PartnerCharge HighExact
variable {R : Type} {x : Mask A} {s : J → Bool}
    (B : ResidualPair D (row p))
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (eq : q.i = i) (e : D.mark j = D.mark k + D.value i b)
    (hi : high p)


theorem below_summands (lt : D.ht B.k < D.ht i) : ∀ l, D.Below (D.ht i) (B.rows l) := by
  rintro (_|l)
  · exact value_below_of_lt _ lt
  exact D.pair_lower _ _ (B.tk.trans lt) (B.zk.trans lt) l

include reg hh adj eq e hi
theorem independent : D.Fresh (pivots p i b B.rows) := by
  obtain ⟨a,c⟩ := QDouble.order B reg hh adj eq e
  have lt := UpperPanel.panel_below B reg hh hi
  apply HighExact.third _ c (rows_low B lt)
  have ne : D.ht p.i ≠ D.ht i := fun h => (edge reg hh adj p q e).flip.p_exclusive hh eq (D.inj h)
  rcases lt_or_gt_of_ne ne with u|u
  · exact switch (two (B.fresh hh) (rows_low B lt) u)
  exact two (B.fresh hh) (below_summands B a) u

theorem independent_alt (fr : D.Fresh (adjoin (D.mark p.i) B.rows))
    (lt : D.ht p.i < D.ht i) : D.Fresh (pivots p i b (adjoin (D.mark p.i) B.rows)) := by
  have low : ∀ l, D.Below (D.ht p.i) (adjoin (D.mark p.i) B.rows l) := by
    rintro (_|l)
    · exact D.mark_lower _
    exact rows_low B (UpperPanel.panel_below B reg hh hi) l
  exact HighExact.third (switch (two fr low lt)) (QDouble.order B reg hh adj eq e).2 low

theorem independent_swap (fr : D.Fresh (adjoin (D.mark p.i) (adjoin (D.value i b) B.rows)))
    (lt : D.ht i < D.ht p.i) : D.Fresh (pivots p i b (adjoin (D.mark p.i) B.rows)) := by
  have low : ∀ l, D.Below (D.ht p.i) (adjoin (D.mark p.i) B.rows l) := by
    rintro (_|l)
    · exact D.mark_lower _
    exact rows_low B (UpperPanel.panel_below B reg hh hi) l
  apply HighExact.third _ (QDouble.order B reg hh adj eq e).2 low
  exact D.adjoin_fresh (switch fr) (D.top p.i p.b) (D.bound _) (by
    rintro (_|l)
    · exact value_below_of_lt _ lt
    exact low l)

omit hi
include reg hh adj hp hq eq e
theorem bound [Fintype R] [DecidableEq R] {r : R → A}
    (fr : D.Fresh (pivots p i b r))
    (z : (R → F) → PanelState) (d : (R → F) → F)
    (he : ∀ x, z (observe r x) = observe B.rows x)
    (hd : ∀ x : Mask A, x (D.value i b) = 0 →
      x (D.value B.k B.d) = x (D.value B.t B.e) → x (D.value B.t B.e) = x (D.value B.z B.f) →
      d (observe r x) = x (D.mark p.i))
    (a : ℕ) (n : 32768 / (2:ℝ)^(Fintype.card R+8) = a) :
    ticks D (segment Z p k i b) ≤ ((a * ∑ w, ∑ s, cell (z w) (d w) s : ℕ) : ℝ) := by
  obtain ⟨mid,upper⟩ := QDouble.order B reg hh adj eq e
  let v : (R → F) → F := fun _ => 0
  let g := fun w s => (cell (z w) (d w) s : ℝ)
  have h := D.oriented_table reg.complete fr (QDouble.ids B i) (QDouble.injective B hh mid upper)
    (QDouble.signs B b) (UpperPanel.extend (fun _ => 0) (QDouble.liftCell v g))
  rw [←QDouble.law v (fun w s => cell (z w) (d w) s) a n]
  erw [←h,ticks]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  change ind (segment Z p k i b x s) ≤
    if x (D.value p.k p.c) = 0 then if x (D.value p.i p.b) = 0 then
      if x (D.value i b) = 0 then g (observe r x) (QDouble.orientation B i b s)
      else 0 else 0 else 0
  by_cases ev : segment Z p k i b x s
  · obtain ⟨u,o,c,m,f,test⟩ := detected reg hh B adj hp hq eq e ev
    rw [ind_oneP ev,ite_eq_left u,ite_eq_left c,ite_eq_left o]
    unfold g
    rw [he,hd x o m f,test,Nat.cast_one]
  rw [ind_zeroP ev]
  have nn : 0 ≤ g (observe r x) (QDouble.orientation B i b s) := Nat.cast_nonneg _
  split_ifs <;> first | exact nn | exact le_rfl

theorem lifted_count (fr : D.Fresh (pivots p i b (adjoin (D.mark p.i) B.rows))) :
    ticks D (segment Z p k i b) ≤ 72 := by
  have h : ticks D (segment Z p k i b) ≤ (lifted:ℝ) :=
    bound reg hh B adj hp hq eq e fr
      (fun w => w ∘ some) (fun w => w none) (fun _ => rfl) (fun _ _ _ _ => rfl) 2 (by norm_num)
  exact h.trans (by exact_mod_cast lifted_ok)


end HighDouble
end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighDouble.lifted_count
