import Reservations.IsoTodayBoundary
/-!
# §13, all isolated 640 bounds in OwnerCases

The low single case only needs the exceptional mask relation. Its
residual count and the existence of an actual strict owner are immaterial
for the live-mass estimate. The high case needs only a representation
of r and the fact that both donors are unrepresented.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j}
    (hh : D.Distinct) (B : LowerPair q)

include hh in
theorem low_nonslot (lt : D.ht q.i < D.ht B.u) (ne : q.i ≠ B.t)
    (anomaly : D.mark B.u = D.value q.i (!q.b) + D.mark B.t) :
    D.Nonslot (W q) := by
  intro z v eq
  have top : D.Top (D.ht B.u) (W q) := by
    rw [W,add_comm]
    exact D.iso_top_add_belowP (D.repr_top _ _ B.lt B.eq)
      (fun m hm => D.mark_lower q.i m (lt.le.trans hm))
  have up := D.inj (D.unique_top (D.top z v) (eq ▸ top))
  subst z
  have sum : W q = D.value B.u B.a + (D.value B.t B.b + D.mark q.i) := by
    rw [W,B.eq,add_comm,add_assoc]
  by_cases same : v = B.a
  · rw [same] at eq
    have h := cancelL sum
    rw [eq,double_zero] at h
    exact hh.sep q.i B.t B.b (add_left_cancel (h.symm.trans (double_zero _).symm))
  have nv : v = !B.a := by cases v <;> cases e : B.a <;> simp_all
  rw [nv,← D.mark_partner] at eq
  have side : D.value B.t B.b + D.mark q.i = D.mark B.u :=
    add_left_cancel (sum.symm.trans eq)
  rw [anomaly,← D.mark_partner q.i q.b,add_right_comm (D.value q.i _)] at side
  have tt := add_right_cancel side
  have ac : D.value q.i q.b = D.value B.t (!B.b) := by
    rw [← D.mark_partner B.t B.b,tt,add_assoc,double_zero,add_zero]
  exact ne (D.slot_unique hh ac).1


theorem high_nonslot (h : D.Top (D.ht q.i) (D.mark q.k))
    (un : ¬ D.Represented (D.mark q.k)) : D.Nonslot (W q) := by
  intro z v e
  have low : D.Below (D.ht q.i) (W q) := D.below_add (D.mark_lower q.i) (D.translate _ h q.b)
  have less : D.ht z < D.ht q.i := D.lower_top (D.top z v) (e ▸ low)
  apply un
  refine ⟨q.i,z,!q.b,v,less,?_⟩
  rw [← e,W_eq,add_comm (D.mark q.k),←add_assoc,double_zero,zero_add]

variable [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ)
    (complete : D.Coordinates) {y i : J} {b : Bool} (bd : Boundary q y i b)
include hh hg complete bd

theorem low_640 (lt : D.ht q.i < D.ht B.u) (ne : q.i ≠ B.t)
    (anomaly : D.mark B.u = D.value q.i (!q.b) + D.mark B.t) :
    16384 * charge q i b ≤ 2 * (640:ℝ) :=
  reduce complete hh bd.earlier
    (not_mark hh B bd hg (index_ne lt).symm ne (.inl lt))
    (low_nonslot hh B lt ne anomaly)

theorem high_640 (rep : D.Represented (tailRow q))
    (top : D.Top (D.ht q.i) (D.mark q.k))
    (un : ¬ D.Represented (D.mark q.k)) (off : ¬D.Represented (D.mark q.i)) :
    16384 * charge q i b ≤ 2 * (640:ℝ) := by
  obtain ⟨m,t,c,d,lt,he⟩ := rep
  let P : LowerPair q := ⟨m,t,c,d,lt,he⟩
  have lower : D.ht m < D.ht q.i :=
    D.lower_top (D.repr_top _ _ lt he) (D.translate _ top q.b)
  exact reduce complete hh bd.earlier
    (not_mark hh P bd hg (index_ne lower) (index_ne (lt.trans lower)) (.inr off))
    (high_nonslot top un)

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.low_640
#print axioms Reservations.Selection.System.Transfer.Isolated.high_640
