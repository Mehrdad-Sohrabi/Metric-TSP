import Reservations.QSingleRated
/-! # §13. The full price of a Q incidence at a lower unpaired single -/
noncomputable section
namespace Reservations.Selection.System.Transfer.QSingle
open Finset Classical Parity LocalBits OneHigh UpperPanel SharedBits FixedShares PartnerCharge DonorTickets
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (B : RowPair D (row p)) (reg : D.Regular) (hh : D.Distinct)
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (eq : q.i = i) (e : D.mark j = D.mark k + D.value i b)
    (low : D.ht p.i < D.height (D.mark p.k)) (once : ¬twice D (row p))
    (no : ¬paired p)

include reg hh adj e in
theorem charge_split (p : D.SinglePair j) :
    ticks D (remainder Z (omitAt Z) j k i b) ≤ 1024 + ticks D (excessEvent Z p k i b) := by
  apply le_trans _ (add_le_add_left (EmptyRow.inactive_limit reg hh adj e p.k) _)
  unfold ticks
  rw [←mul_add,←D.mean_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  by_cases h : remainder Z (omitAt Z) j k i b x s
  · rw [ind_oneP h]
    by_cases act : x (D.mark p.k) = 0
    · rw [ind_oneP (show excessEvent Z p k i b x s from ⟨h,act⟩)]
      exact le_add_of_nonneg_left (ind_nonneg _)
    rw [ind_oneP (show live Z j k i b x s ∧ x (D.mark p.k) ≠ 0 from ⟨h.1,act⟩)]
    exact le_add_of_nonneg_right (ind_nonneg _)
  rw [ind_zeroP h]
  exact add_nonneg (ind_nonneg _) (ind_nonneg _)

include reg hh adj hp hq eq e low once no
theorem total (n : ℕ)
    (witness : (∃ w : Bits, D.mark B.u = combination (OneLow.basis B) w ∧
      n = tariff (w 0) (w 1) (w 2) (w 3)) ∨
      (D.Fresh (adjoin (D.mark B.u) (OneLow.basis B)) ∧ n = 1088)) :
    ticks D (remainder Z (omitAt Z) j k i b) ≤ (n:ℝ) := by
  have top := PortLaw.low_exact reg hh (p:=p) low
  have hi := low.trans_eq (D.unique_top top (D.repr_top _ _ B.lt B.eq))
  apply (charge_split reg hh adj e p).trans
  rcases witness with ⟨w,h,rfl⟩|⟨fr,rfl⟩
  · let d := lin (w 0) (w 1) (w 2) (w 3)
    have a : ticks D (excessEvent Z p k i b) ≤ (valueAt (w 0) (w 1) (w 2) (w 3):ℝ) :=
      bound B reg hh adj hp hq eq e low once (OneLow.basis_indep B hh hi no)
        (OneLow.basis_low B hi) id d (fun _ => rfl)
        (fun x => by rw [h,OneLow.two_planes]) 16 (by norm_num)
    have c := (OneLow.projections B hh hi w h).2
    rw [←paid _ _ _ _ c,Nat.cast_add]
    exact add_le_add (by norm_num) a
  have a : ticks D (excessEvent Z p k i b) ≤ (freshAt:ℝ) :=
    bound B reg hh adj hp hq eq e low once fr (by
      rintro (_|l)
      · exact D.mark_lower _
      exact OneLow.basis_low B hi l)
      (fun v => v ∘ some) (fun v => v none) (fun _ => rfl) (fun _ => rfl) 8 (by norm_num)
  rw [freshPaid] at a
  norm_num at a ⊢
  linarith only [a]

theorem Rated.price {m : PortLaw.Menu (A:=A)} (rate : Rated p m) {P : Port}
    (mem : P ∈ checkedColumns.ports (EmptyRow.col p))
    (a : P.role = .P) (y : P.represented = true) :
    let T := ticks D (remainder Z (omitAt Z) j k i b)
    let Q := (m.pick (D.value i b)).side.port
    T ≤ (P.weight Q:ℝ) ∧ T ≤ (Q.weight P:ℝ) := by
  obtain ⟨B,n,w,r⟩ := rate
  have E := PortLaw.edge reg hh adj p q e
  have h := E.flip.owner hh eq
  rw [eq] at h
  obtain ⟨l,u⟩ := r h ⟨k,e⟩ P mem a y
  have bound := total B reg hh adj hp hq eq e low once no n w
  exact ⟨bound.trans (Nat.cast_le.mpr l),bound.trans (Nat.cast_le.mpr u)⟩

end Reservations.Selection.System.Transfer.QSingle
#print axioms Reservations.Selection.System.Transfer.QSingle.Rated.price
