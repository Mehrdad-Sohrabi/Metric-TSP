import Reservations.DonorNextExactLift

/-! # §13. Bounding the complete-pair charge using the three physical pivots -/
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

include reg hh adj hp hq eq e once
theorem bound [Fintype R] [DecidableEq R] {r : R → A}
    (fr : D.Fresh (pivots p i b r))
    (z : (R → F) → Bits) (d : (R → F) → F)
    (he : ∀ x, z (observe r x) = observe (OneHigh.rows B) x)
    (hd : ∀ x : Mask A, x (D.value i b) = 0 → d (observe r x) = x (D.mark p.i))
    (a : ℕ) (n : 32768 / (2:ℝ)^(Fintype.card R+7) = a) :
    ticks D (segment Z p k i b) ≤ ((a * ∑ w, ∑ s, cell (z w) (d w) s : ℕ) : ℝ) := by
  obtain ⟨mid,upper⟩ := QSingle.order B reg hh adj eq e
  let v : (R → F) → F := fun _ => 0
  let g := fun w s => (cell (z w) (d w) s : ℝ)
  have h := D.oriented_table reg.complete fr (QSingle.ids B i) (QSingle.injective B mid upper)
    (QSingle.signs B b) (foldRows (fun _ => 0) (QSingle.liftCell v g))
  rw [←QSingle.law v (fun w s => cell (z w) (d w) s) a n]
  erw [←h,ticks]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  change ind (segment Z p k i b x s) ≤
    if x (D.value p.k p.c) = 0 then if x (D.value p.i p.b) = 0 then
      if x (D.value i b) = 0 then g (observe r x) (QSingle.orientation B i b s)
      else 0 else 0 else 0
  by_cases ev : segment Z p k i b x s
  · obtain ⟨u,o,c,test⟩ := detected reg hh B adj hp hq eq e once ev
    rw [ind_oneP ev,ite_eq_left u,ite_eq_left c,ite_eq_left o]
    unfold g
    rw [he,hd x o,test,Nat.cast_one]
  rw [ind_zeroP ev]
  have nn : 0 ≤ g (observe r x) (QSingle.orientation B i b s) := Nat.cast_nonneg _
  split_ifs <;> first | exact nn | exact le_rfl

theorem lifted_count (fr : D.Fresh (pivots p i b (adjoin (D.mark p.i) (OneHigh.rows B)))) :
    1024 + ticks D (segment Z p k i b) ≤ (Form.free.charge:ℝ) := by
  have h : ticks D (segment Z p k i b) ≤ (lifted:ℝ) :=
    bound reg hh B adj hp hq eq e once fr
      (fun w => w ∘ some) (fun w => w none) (fun _ => rfl) (fun _ _ => rfl) 8 (by norm_num)
  exact (add_le_add_right h _).trans (by exact_mod_cast lifted_ok)

include hi
theorem linear_count (w : Bits) (test : ∀ x : Mask A, x (D.value i b) = 0 →
    x (combination (OneHigh.rows B) w) = x (D.mark p.i)) :
    ticks D (segment Z p k i b) ≤ (amount w:ℝ) := by
  exact bound reg hh B adj hp hq eq e once (independent reg hh B adj eq e hi)
    id (lin (w 0) (w 1) (w 2) (w 3)) (fun _ => rfl)
    (fun x z => (observe_lin B w x).symm.trans (test x z)) 16 (by norm_num)

theorem fresh_count (fr : D.Fresh (adjoin (D.mark p.i) (OneHigh.rows B))) :
    1024 + ticks D (segment Z p k i b) ≤ (Form.free.charge:ℝ) := by
  have ne : D.ht p.i ≠ D.ht i := fun h => (edge reg hh adj p q e).flip.p_exclusive hh eq (D.inj h)
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact lifted_count reg hh B adj hp hq eq e once (independent_alt reg hh B adj eq e hi fr lt)
  have mid := (QSingle.order B reg hh adj eq e).1
  have base := D.adjoin_fresh (OneHigh.independent B hh) (D.top i b) (D.bound _)
    (D.pair_lower B.a B.b mid (B.lt.trans mid))
  rcases UpperPanel.span_or_fresh base (D.mark_below p.i) with ⟨w,rel⟩|indep
  · have h := linear_count reg hh B adj hp hq eq e hi once (w ∘ some) (by
      intro x z
      change D.mark p.i = ∑ a, w a • adjoin (D.value i b) (OneHigh.rows B) a at rel
      rw [Fintype.sum_option] at rel
      change D.mark p.i = w none • D.value i b + combination (OneHigh.rows B) (w ∘ some) at rel
      rw [rel,map_add,map_smul,z,smul_zero,zero_add])
    exact (add_le_add_right h _).trans (by exact_mod_cast worst (w ∘ some))
  exact lifted_count reg hh B adj hp hq eq e once (independent_swap reg hh B adj eq e hi indep lt)

theorem segment_price (f : Form) (fit : f.fits B) :
    1024 + ticks D (segment Z p k i b) ≤ (f.charge:ℝ) := by
  unfold Form.fits at fit
  split at fit
  next h =>
    subst f
    exact fresh_count reg hh B adj hp hq eq e hi once fit
  have h := linear_count reg hh B adj hp hq eq e hi once f.bits (fun x _ => congrArg x fit.symm)
  exact (add_le_add_right h _).trans (by exact_mod_cast physical_charge f)

end HighExact

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighExact.segment_price
