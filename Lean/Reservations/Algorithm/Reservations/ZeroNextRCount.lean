import Reservations.ZeroNextRGrid
/-! # §13. Evaluating the grid under the actual signed law -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
  LowerOne SharedBits PartnerCharge
set_option maxHeartbeats 5200000
set_option maxRecDepth 25000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {M : J → Menu (A:=A)}
    {p : D.SinglePair j} {q : D.SinglePair k} {B : RowPair D (row p)}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b)

def Aligned (B : RowPair D (row p)) (q : D.SinglePair k) (i : J) (b up : Bool) :=
  if up then B.u = i ∧ B.a = b ∧ B.t = q.i ∧ B.b = q.b
  else B.u = q.i ∧ B.a = q.b ∧ B.t = i ∧ B.b = b

variable {up : Bool} (align : Aligned B q i b up)

include hp hq e align
theorem grid_detect (a : event Z p q i b x s) :
    grid up (observe (OneLow.basis B) x) (x (D.mark B.u)) (x (D.value B.u B.a))
      (OneHigh.read B s) = 1 := by
  have d := detected hp hq e a
  obtain ⟨mark,val,sign⟩ := a.1.2.1.2.2.2
  cases up
  · obtain ⟨hu,ha,ht,hb⟩ := align
    change (if x (D.value B.t B.b) = 0 ∧ x (D.mark B.t) = 0 ∧
      decide (s B.t = B.b) = true ∧ both (x (D.value p.i p.b)) (x (D.mark p.i))
      (x (D.value B.u B.a)) (x (D.mark B.u)) (decide (s p.k = p.c)) (decide (s p.i = p.b))
      (decide (s B.u = B.a)) = true then 1 else 0) = 1
    rw [hu,ha,ht,hb]
    exact ite_eq_left ⟨val,mark,decide_eq_true sign,d⟩
  obtain ⟨hu,ha,ht,hb⟩ := align
  change (if x (D.value B.u B.a) = 0 ∧ x (D.mark B.u) = 0 ∧
    decide (s B.u = B.a) = true ∧ both (x (D.value p.i p.b)) (x (D.mark p.i))
    (x (D.value B.t B.b)) (x (D.mark B.t)) (decide (s p.k = p.c)) (decide (s p.i = p.b))
    (decide (s B.t = B.b)) = true then 1 else 0) = 1
  rw [hu,ha,ht,hb]
  exact ite_eq_left ⟨val,mark,decide_eq_true sign,d⟩

variable {R : Type} (lt : D.ht p.i < D.ht B.u) (no : ¬paired p)
include reg hh lt no
theorem counted [Fintype R] [DecidableEq R] {r : R → A}
    (fr : D.Fresh r) (lo : ∀ i, D.Below (D.ht B.u) (r i))
    (z : (R → F) → Bits) (d : (R → F) → F)
    (he : ∀ x, z (observe r x) = observe (OneLow.basis B) x)
    (hd : ∀ x, d (observe r x) = x (D.mark B.u))
    (c : ℕ) (n : 32768 / (2:ℝ)^(Fintype.card R+6) = c) :
    ticks D (event Z p q i b) ≤
      ((c * ∑ w : Option R → F, ∑ s : Signs, grid up (z (w ∘ some)) (d (w ∘ some)) (w none) s : ℕ) : ℝ) := by
  let v := fun w : Option R → F => z (w ∘ some) 0
  let g := fun (w : Option R → F) s => (grid up (z (w ∘ some)) (d (w ∘ some)) (w none) s : ℝ)
  have ht : D.ht B.u < D.ht p.k := (OneLow.panel B lt no).ki
  have f := D.adjoin_fresh fr (D.top B.u B.a) (D.bound _) lo
  have f' := D.adjoin_fresh f (D.top p.k p.c) (D.bound _) (by
    rintro (_|i)
    · exact value_below_of_lt _ ht
    exact fun l hl => lo i l (ht.le.trans hl))
  have h := D.oriented_table reg.complete f' (ids B) (orient_indep B hh lt no)
    (tags B) (QSingle.liftCell v g)
  change _ = tally (QSingle.liftCell v g) / _ at h
  rw [QSingle.total_lift] at h
  simp only [Fintype.card_option,Fintype.card_fin,add_assoc] at h
  have eq : 32768 * (tally g / (2:ℝ)^(Fintype.card R+6)) =
      ((c * ∑ w : Option R → F, ∑ s : Signs, grid up (z (w ∘ some)) (d (w ∘ some)) (w none) s : ℕ) : ℝ) := by
    rw [←mul_div_assoc,mul_div_right_comm,n]
    simp only [tally,g,Nat.cast_mul,Nat.cast_sum]
    apply congrArg (fun t : ℝ => (c:ℝ) * t)
    refine sum_congr (by ext i; simp) fun w _ => ?_
    exact sum_congr (by ext i; simp) (fun _ _ => rfl)
  rw [←eq]
  erw [←h,ticks]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  let w := observe (adjoin (D.value B.u B.a) r) x
  change ind (event Z p q i b x s) ≤
    if x (D.value p.k p.c) = v w then g w (OneHigh.read B s) else 0
  by_cases a : event Z p q i b x s
  · have hv : v w = x (D.value p.i p.b) := by
      change z (observe r x) 0 = _
      rw [he];rfl
    rw [ind_oneP a,ite_eq_left ((top a).trans hv.symm)]
    change 1 ≤ (grid up (z (observe r x)) (d (observe r x)) (x (D.value B.u B.a)) (OneHigh.read B s) : ℝ)
    rw [he,hd,grid_detect hp hq e align a,Nat.cast_one]
  rw [ind_zeroP a]
  split
  · exact Nat.cast_nonneg _
  exact le_rfl

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.counted
