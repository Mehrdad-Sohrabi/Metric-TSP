import Reservations.ZeroNextRLower
/-! # §13. Physical count bounds for the enlarged invoices -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
  LowerOne SharedBits PartnerCharge
set_option maxHeartbeats 1800000
set_option maxRecDepth 25000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {M : J → Menu (A:=A)}
    {p : D.SinglePair j} {q : D.SinglePair k} {B : RowPair D (row p)}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b)

variable {R : Type} (B : RowPair D (row p))
    (lt : D.ht p.i < D.ht B.u) (no : ¬paired p)
    (once : ¬twice D (row p)) (hz : Z j = .single p)
    (lo₀ : low p) {t : LowerOne.Form} (rel : t.fits B)
include reg hh lt no once hz lo₀ rel
theorem invoice_count [Fintype R] [DecidableEq R] {r : R → A}
    (fr : D.Fresh r) (lo : ∀ i, D.Below (D.ht B.u) (r i))
    (z : (R → F) → Bits) (d : (R → F) → F)
    (he : ∀ x, z (observe r x) = observe (OneLow.basis B) x)
    (hd : ∀ x, d (observe r x) = x (D.mark B.u))
    (k : ℕ) (n : 16384 * 2 / (2:ℝ)^(Fintype.card R+6) = k) :
    RSingle.bill Z p ≤ ((k * ∑ w, ∑ s, countEvent (decide (owned p)) t.block (z w) (d w) s : ℕ) : ℝ) := by
  let v := fun w => (z w) 0
  let u := fun w => (z w) 0 + (z w) 2
  let g := fun w s => (countEvent (decide (owned p)) t.block (z w) (d w) s : ℝ)
  have up : D.ht B.u < D.ht p.k := (OneLow.panel B lt no).ki
  have f := D.adjoin_fresh fr (D.top B.u B.a) (D.bound _) lo
  have f' := D.adjoin_fresh f (D.top p.k p.c) (D.bound _) (by
    rintro (_|i)
    · exact value_below_of_lt _ up
    exact fun l hl => lo i l (up.le.trans hl))
  have h := D.oriented_table reg.complete f' (ids B) (orient_indep B hh lt no)
    (tags B) (activate v u g)
  rw [activate_eq] at h
  simp only [Fintype.card_option,Fintype.card_fin,add_assoc] at h
  rw [←norm_count (fun w s => countEvent (decide (owned p)) t.block (z w) (d w) s) k n]
  erw [← h,RSingle.bill,chargeMean,←mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  change miss (D.mark j) x * ind (invoice Z p x s) ≤
    if x (D.value p.k p.c) = v (observe r x) then
      if x (D.value B.u B.a) = u (observe r x) then g (observe r x) (OneHigh.read B s) else 0 else 0
  have nn : 0 ≤ g (observe r x) (OneHigh.read B s) := by unfold g; positivity
  by_cases hact : x (D.mark j) = 0
  swap
  · simp only [miss,ind,ite_eq_right hact,zero_mul]
    split_ifs <;> first | exact nn | exact le_rfl
  by_cases ev : invoice Z p x s
  swap
  · rw [ind,ite_eq_right ev,mul_zero]
    split_ifs <;> first | exact nn | exact le_rfl
  have xa : x (D.value p.i p.b) = x (row p) := by
    rw [row,map_add,active ev,zero_add]
  have xp : x (D.value p.k p.c) = x (row p) := by
    have eq := hact
    rw [p.pair,map_add] at eq
    rw [←xa,←cancel_left eq.symm,zero_add]

  have hv : v (observe r x) = x (D.value p.i p.b) := by unfold v;rw [he]; rfl
  have xu : x (D.value B.u B.a) = u (observe r x) := by
    change x (D.value B.u B.a) = v (observe r x) + z (observe r x) 2
    rw [hv,he,xa,(congrArg x B.eq).trans (map_add _ _ _)]
    change _ = _ + _ + x (D.value B.t B.b)
    rw [add_assoc,double_zero,add_zero]
  rw [ite_eq_left (xp.trans (xa.symm.trans hv.symm)),ite_eq_left xu]

  have on : countEvent (decide (owned p)) t.block (z (observe r x)) (d (observe r x))
      (OneHigh.read B s) = 1 := by
    rw [hd,he]
    exact lower_grid hh hz lt no once lo₀ rel ev xp xa
  unfold g
  rw [on]
  simp [miss,ind,ev,hact]

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.invoice_count
