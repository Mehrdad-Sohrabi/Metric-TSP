import Reservations.DonorAdvanceMateBill
import Reservations.DonorAdvancePreferred
import Reservations.ZeroNextRDoubleQuote

/-! # §13. The paired double and its 1011 peer both quote 960 -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.MatePay
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel
  SharedBits PartnerCharge
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {P : ResidualPair D (row p)}
    {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

theorem tariff : RSingle.meet 960 (RDouble.benchmark true) (RSingle.lowRef true .d1011) := by
  unfold RSingle.meet
  decide +kernel

variable (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b) (o : Ordinary p q i)
    (one : ¬twice D (row q)) (rq : D.Represented (row q))
    (lo : lowPair p) (lq : low q) (tw : twice D (row p))
    (w : SheetsRich Z raw M)

include reg hh e o lo lq
theorem placement (tw : twice D (row p)) :
    ∃ P : ResidualPair D (row p), p.i = P.t ∧ p.b = !P.e ∧ FirstAt P.swap q i b := by
  obtain ⟨S⟩ := tw.pair
  obtain ⟨P,_,same,bit⟩ := LowerPanel.Mate.choose_side S hh
    (DoubleSheet.low_side reg hh S lo.1) lo.2
  have lt := of_decide_eq_true (RSingle.up_low reg hh e o lo.1 lq)
  let U : RowPair D (row p) := ⟨i,q.i,b,q.b,lt,e.left.trans (add_comm _ _)⟩
  rcases P.cases_pair hh U with h|h
  · exact (o.apart (same.trans (congrArg RowPair.t h.symm))).elim
  exact ⟨P,same,bit,⟨congrArg RowPair.u h.symm,congrArg RowPair.a h.symm,
    congrArg RowPair.t h.symm,congrArg RowPair.b h.symm⟩⟩

include w
include hp tw in
theorem own_price : RSingle.same (((select Z M j).pick (D.value i b)).side.port)
    (RDouble.benchmark true) := by
  have s := w p hp tw.repr
  have r := (s.localRow.port e.left ⟨k,e.slot⟩).2.label
  rw [role,ite_eq_right o.right,ite_eq_right o.left,ite_eq_right o.apart] at r
  obtain ⟨B,_,m⟩ := s.doubled lo.1 tw
  have h : ((M j).pick (D.value i b)).side.port =
      (if decide (b = B.d) then (DoubleSheet.which p).table.upper
      else (DoubleSheet.which p).table.upper').side.port := by
    rw [m,show (((DoubleSheet.which p).table.plan B).menu.pick (D.value i b)) =
      (DoubleSheet.which p).table.choice B (RSingle.entry e) from Plan.pick _ hh (RSingle.entry e)]
    have lt := of_decide_eq_true (RSingle.up_low reg hh e o lo.1 lq)
    by_cases same : b = B.d <;> simp [DoubleSheet.choice,RSingle.entry,o.right.symm,lt,same]
  rw [h] at r
  rw [select,dite_eq_right (Adaptive.unchanged hp (fun g => g.2.2 lo.2)),h]
  simpa only [decide_eq_true lo.2] using RDouble.single_slot p lo.1 _ r

include hq one rq
theorem peer_price (same : p.i = P.t) (bit : p.b = !P.e) (atB : FirstAt P.swap q i b) :
    RSingle.same (((select Z M k).pick (D.value i b)).side.port) (RSingle.lowRef true .d1011) := by
  have no := RSingle.unpaired reg hh e.flip o.flip one lq
  obtain ⟨t,v,C,fit,_,m⟩ := ((w q hq rq).lowerOne lq one no).2
  have al := RSingle.aligned hh e.flip o.flip one C
  have up := RSingle.up_low reg hh e.flip o.flip lq lo.1
  rw [up] at al
  obtain ⟨cu,_,ct,cb⟩ := al
  have y : D.mark C.u = combination (OneLow.basis C) LowerOne.Form.d1011.bits := by
    have uk : P.k = i := atB.up
    have lc : P.z = q.i := atB.lower
    have lb : P.f = q.b := atB.flag
    rw [cu,←uk,P.owner,lc,lb,add_comm]
    have eq : D.value P.t P.e = D.value p.i p.b + D.mark p.i := by
      rw [same,bit,D.mark_partner,Bool.not_not]
    rw [eq]
    simp [OneLow.basis,ct,cb,combination,pairRows,LowerOne.Form.bits,Fin.sum_univ_succ]
  have fr := OneLow.basis_indep C hh (RSingle.below reg hh lq C) no
  have eq : t.label.form = .d1011 := by
    have bits : t.label.form.bits = LowerOne.Form.d1011.bits := by
      rcases RSingle.from_low fit with ⟨f,_⟩|z
      · exact (RSingle.incompatible f y).elim
      exact fr.inj (z.symm.trans y)
    generalize t.label.form = r at bits ⊢
    cases r <;> first | rfl | exact absurd bits (by decide +kernel)
  rw [select,dite_eq_right (Adaptive.unchanged hq (fun g => one g.2.1)),m,
      RSingle.portAt hh e.flip o.flip,up,←eq]
  exact RSingle.low_profile t v true

include hp tw
theorem paid (a : Adj Z j k) :
    Due Z (cost Z raw) (select Z M) j k i b ∧ Due Z (cost Z raw) (select Z M) k j i b := by
  obtain ⟨P,same,bit,atB⟩ := placement reg hh e o lo lq tw
  have u := own_price reg hh hp e o lo lq tw w
  have v := peer_price reg hh hq e o one rq lo lq w same bit atB
  have debit := paired_debit reg hh hp hq a e o one rq lo tw same bit atB raw
  unfold Due quote
  rw [u.weight v,v.weight u,tariff.1,tariff.2,adjusted_symm Z _ j k]
  exact ⟨by simpa only [Nat.cast_ofNat] using debit,by simpa only [Nat.cast_ofNat] using debit⟩

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.MatePay
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.MatePay.paid
