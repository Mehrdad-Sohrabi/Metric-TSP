import Reservations.DonorNextHighFlip

/-! # §13. Joint coverage on the single complete-pair owner -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry
set_option maxHeartbeats 8000000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)


namespace HighSpread.SpreadOne
open HighExact HighExact
open LocalBits OneHigh SharedBits PartnerCharge
variable {R : Type} {x : Mask A} {s : J → Bool}
    (B : RowPair D (row p))
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (eq : q.i = i) (e : D.mark j = D.mark k + D.value i b)
    (hi : high p) (once : ¬twice D (row p))

def segment (Z : D.Family) (p : D.SinglePair j) (k i : J) (b : Bool) : SharedBits.Event J A :=
  fun x s => QSingle.excessEvent Z p k i b x s ∧ x (D.mark p.i) ≠ 0

def cell (z : Bits) (v : F) (s : Signs) : ℕ :=
  if z 0 = z 2 ∧ s 0 = true ∧ s 1 = true ∧
      strictCover (z 0) (z 1) (z 3) (s 2) (s 3) = true then (if v = 0 then 1 else 2) else 0

def amount (w : Bits) :=
  16 * ∑ z : Bits, ∑ s : Signs, cell z (lin (w 0) (w 1) (w 2) (w 3) z) s

theorem physical_charge (f : Form) : 896 + amount f.bits ≤ f.charge := by
  cases f <;> decide +kernel

set_option maxHeartbeats 8500000 in
theorem worst : ∀ w : Bits, 896 + amount w ≤ Form.free.charge := by decide +kernel

def lifted := 8 * ∑ z : Option (Fin 4) → F, ∑ s : Signs, cell (z ∘ some) (z none) s

theorem lifted_ok : 896 + lifted ≤ Form.free.charge := by decide +kernel

include reg hh adj hp hq eq e once
theorem detectedOne (hit : covered Z p k i b x s) :
    x (D.value p.k p.c) = 0 ∧ x (D.value i b) = 0 ∧ x (D.value p.i p.b) = 0 ∧
    cell (observe (OneHigh.rows B) x) (x (D.mark p.i)) (QSingle.orientation B i b s) = (if x (D.mark p.i) = 0 then 1 else 2) := by
  have E := edge reg hh adj p q e
  have opp := E.flip.p_ne hh eq
  have m := E.flip.owner hh eq
  rw [eq] at m
  have event := hit.1
  have cov := hit.2.2
  have z : x (row p) = 0 := by rw [m];exact event.2.1.2.2.2.1
  have same : x (D.value B.u B.a) = x (D.value B.t B.b) := by
    have zz := z
    rw [B.eq,map_add] at zz
    exact add_right_cancel (zz.trans (double_zero _).symm)
  have t : x (D.value p.i p.b) = 0 := by
    rw [row,map_add,hit.2.1,zero_add] at z
    exact z
  have pos := CompleteIncidence.positive reg hh adj hq eq opp p event hit.2.1
  have top := event.2.1.1
  rw [p.pair,map_add,t,zero_add] at top
  refine ⟨top,event.2.1.2.2.2.2.1,t,?_⟩
  unfold cell
  apply ite_eq_left
  exact ⟨same,decide_eq_true pos.2.2,decide_eq_true event.2.1.2.2.2.2.2,
    CompleteIncidence.seen B once m z hh cov⟩

include hi
theorem detected (hit : either Z p k i b x s) :
    x (D.value p.k p.c) = 0 ∧ x (D.value i b) = 0 ∧ x (D.value p.i p.b) = 0 ∧
    cell (observe (OneHigh.rows B) x) (x (D.mark p.i)) (QSingle.orientation B i b s) = (if x (D.mark p.i) = 0 then 1 else 2) := by
  rcases hit with y|y
  · exact detectedOne reg hh B adj hp hq eq e once y
  have a := detectedOne reg hh B adj hp hq eq e once y
  have pi := ((edge reg hh adj p q e).flip.p_exclusive hh eq).symm
  have pk := D.ht_ne p.earlier
  have pu := D.ht_ne (OneHigh.lower B reg hh hi)
  have pt := D.ht_ne (B.lt.trans (OneHigh.lower B reg hh hi))
  have swap : QSingle.orientation B i b (flip p.i s) = QSingle.orientation B i b s := by
    funext u
    fin_cases u <;> simp [QSingle.orientation,QSingle.ids,flip,pi,pk,pu.symm,pt.symm] <;> rfl
  rw [swap] at a
  exact a
theorem bound [Fintype R] [DecidableEq R] {r : R → A}
    (fr : D.Fresh (pivots p i b r))
    (z : (R → F) → Bits) (d : (R → F) → F)
    (he : ∀ x, z (observe r x) = observe (OneHigh.rows B) x)
    (hd : ∀ x : Mask A, x (D.value i b) = 0 → d (observe r x) = x (D.mark p.i))
    (a : ℕ) (n : 32768 / (2:ℝ)^(Fintype.card R+7) = a) :
    (ticks D (either Z p k i b) + ticks D (nonzero Z p k i b)) ≤ ((a * ∑ w, ∑ s, cell (z w) (d w) s : ℕ) : ℝ) := by
  obtain ⟨mid,upper⟩ := QSingle.order B reg hh adj eq e
  let v : (R → F) → F := fun _ => 0
  let g := fun w s => (cell (z w) (d w) s : ℝ)
  have h := D.oriented_table reg.complete fr (QSingle.ids B i) (QSingle.injective B mid upper)
    (QSingle.signs B b) (foldRows (fun _ => 0) (QSingle.liftCell v g))
  rw [←QSingle.law v (fun w s => cell (z w) (d w) s) a n]
  erw [←h,ticks,ticks,←mul_add,←D.mean_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  change ind (either Z p k i b x s) + ind (nonzero Z p k i b x s) ≤
    if x (D.value p.k p.c) = 0 then if x (D.value p.i p.b) = 0 then
      if x (D.value i b) = 0 then g (observe r x) (QSingle.orientation B i b s)
      else 0 else 0 else 0
  by_cases ev : either Z p k i b x s
  · obtain ⟨u,o,c,test⟩ := detected reg hh B adj hp hq eq e hi once ev
    rw [ind_oneP ev,ite_eq_left u,ite_eq_left c,ite_eq_left o]
    unfold g
    rw [he,hd x o,test]
    by_cases z : x (D.mark p.i) = 0 <;> norm_num [ind,nonzero,ev,z]
  rw [ind_zeroP ev,ind_zeroP (show ¬nonzero Z p k i b x s from fun h => ev h.1),zero_add]
  have nn : 0 ≤ g (observe r x) (QSingle.orientation B i b s) := Nat.cast_nonneg _
  split_ifs <;> first | exact nn | exact le_rfl

theorem lifted_count (fr : D.Fresh (pivots p i b (adjoin (D.mark p.i) (OneHigh.rows B)))) :
    896 + (ticks D (either Z p k i b) + ticks D (nonzero Z p k i b)) ≤ (Form.free.charge:ℝ) := by
  have h : (ticks D (either Z p k i b) + ticks D (nonzero Z p k i b)) ≤ (lifted:ℝ) :=
    bound reg hh B adj hp hq eq e hi once fr
      (fun w => w ∘ some) (fun w => w none) (fun _ => rfl) (fun _ _ => rfl) 8 (by norm_num)
  exact (add_le_add_right h _).trans (by exact_mod_cast lifted_ok)

include hi
theorem linear_count (w : Bits) (test : ∀ x : Mask A, x (D.value i b) = 0 →
    x (combination (OneHigh.rows B) w) = x (D.mark p.i)) :
    (ticks D (either Z p k i b) + ticks D (nonzero Z p k i b)) ≤ (amount w:ℝ) := by
  exact bound reg hh B adj hp hq eq e hi once (independent reg hh B adj eq e hi)
    id (lin (w 0) (w 1) (w 2) (w 3)) (fun _ => rfl)
    (fun x z => (observe_lin B w x).symm.trans (test x z)) 16 (by norm_num)

theorem fresh_count (fr : D.Fresh (adjoin (D.mark p.i) (OneHigh.rows B))) :
    896 + (ticks D (either Z p k i b) + ticks D (nonzero Z p k i b)) ≤ (Form.free.charge:ℝ) := by
  have ne : D.ht p.i ≠ D.ht i := fun h => (edge reg hh adj p q e).flip.p_exclusive hh eq (D.inj h)
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact lifted_count reg hh B adj hp hq eq e hi once (independent_alt reg hh B adj eq e hi fr lt)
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
  exact lifted_count reg hh B adj hp hq eq e hi once (independent_swap reg hh B adj eq e hi indep lt)

theorem segment_price (f : Form) (fit : f.fits B) :
    896 + (ticks D (either Z p k i b) + ticks D (nonzero Z p k i b)) ≤ (f.charge:ℝ) := by
  unfold Form.fits at fit
  split at fit
  next h =>
    subst f
    exact fresh_count reg hh B adj hp hq eq e hi once fit
  have h := linear_count reg hh B adj hp hq eq e hi once f.bits (fun x _ => congrArg x fit.symm)
  exact (add_le_add_right h _).trans (by exact_mod_cast physical_charge f)


end HighSpread.SpreadOne
end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighSpread.SpreadOne.segment_price
