import Reservations.ZeroNextRForms
/-! # §13. Ordinary incidences at unique representations -/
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

variable (o : Ordinary p q i) (once : ¬twice D (row p))

def entry (e : Edge p q i b) : Entry p := ⟨i,q.i,b,q.b,e.left,k,e.slot⟩

include hh e o once
theorem aligned (B : RowPair D (row p)) : Aligned B q i b (decide (D.ht q.i < D.ht i)) := by
  rcases (entry e).decode hh B once with h|⟨h,g,c,d⟩|⟨h,g,c,d⟩
  · exact (o.right h.symm).elim
  · have lt : D.ht q.i < D.ht i := by
      change D.ht (entry e).t < D.ht (entry e).i
      rw [h,g];exact B.lt
    rw [decide_eq_true lt]
    exact ⟨h.symm,c.symm,g.symm,d.symm⟩
  have lt : D.ht i < D.ht q.i := by
    change D.ht (entry e).i < D.ht (entry e).t
    rw [h,g];exact B.lt
  rw [decide_eq_false lt.not_gt]
  exact ⟨g.symm,d.symm,h.symm,c.symm⟩

omit once in
theorem portAt (r : SingleSheet) :
    (((r.plan p).menu.pick (D.value i b)).side.port) =
      atSlot (decide (D.ht q.i < D.ht i)) r := by
  rw [show (r.plan p).menu.pick (D.value i b) = r.chosen (entry e) from
    (r.plan p).pick hh (entry e)]
  simp only [SingleSheet.chosen,entry,o.right.symm,↓reduceIte,atSlot,decide_eq_true_eq]
  by_cases h : D.ht q.i < D.ht i <;> simp [h]

include reg
theorem unpaired (lo : low p) : ¬paired p := by
  rintro ⟨t,c,eq⟩
  have top := OnePaired.low_top reg hh lo eq
  let B : RowPair D (row p) :=
    ⟨t,p.i,c,!p.b,lo.trans_eq top.symm,(Third.eq_pair p eq).trans (add_comm _ _)⟩
  have u := aligned hh e o once B
  unfold Aligned at u
  split at u
  · exact o.apart u.2.2.1
  exact o.left u.2.2.1

omit e o once in
theorem below (lo : low p) (B : RowPair D (row p)) : D.ht p.i < D.ht B.u :=
  lo.trans_eq (D.unique_top (low_exact reg hh lo) (D.repr_top _ _ B.lt B.eq))

omit once in
theorem up_low (lo : low p) (y : low q) : decide (D.ht q.i < D.ht i) = true := by
  have lt : ¬D.ht i < D.ht q.i := fun l => y.ne' ((e.regular_flip reg hh o lo).mp l)
  exact decide_eq_true (lt_of_le_of_ne (le_of_not_gt lt) (fun eq => o.right (D.inj eq)))

omit once in
theorem down_high (lo : low p) (y : high q) : decide (D.ht q.i < D.ht i) = false :=
  decide_eq_false ((e.regular_flip reg hh o lo).mpr y).not_gt

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.unpaired
