import Reservations.DonorAdvanceMateLower
import Reservations.DonorAdvanceLowerPaid

/-! # §13. The paired low double's remaining lower price is 768 in either order -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.MatePay
open Finset Parity Classical LocalBits DonorTickets DonorGeometry SharedBits PartnerCharge
open LowerPanel LowerPanel.Joint
open Adaptive.Model (AtLower readHigh read_bits)
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {P : ResidualPair D (row p)}
    {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

theorem lower_slot (p : D.SinglePair j) (lo : lowPair p) (first : Bool)
    (label : (if first then (DoubleSheet.which p).table.lower
      else (DoubleSheet.which p).table.lower').side.port.role = .R) :
    RSingle.same (if first then (DoubleSheet.which p).table.lower
      else (DoubleSheet.which p).table.lower').side.port Absent.p155 := by
  by_cases own : D.Represented (D.mark p.i) <;> cases first <;>
    simp only [DoubleSheet.which,show low p from lo.1,lo.2,own,↓reduceIte,
      Bool.false_eq_true] at label ⊢ <;> first | exact ⟨rfl,rfl⟩ | contradiction

theorem lower_fee (up : Bool) :
    let v := RSingle.highRef up (readHigh .d1110 up)
    Absent.p155.weight v = 768 ∧ v.weight Absent.p155 = 768 := by
  cases up <;> decide +kernel

variable (hp : Z j = .single p) (hq : Z k = .single q)
    (a : Adj Z j k) (e : Edge p q i b) (o : Ordinary p q i)
    (one : ¬twice D (row q)) (rq : D.Represented (row q)) (lo : lowPair p) (hi : high q)
    (tw : twice D (row p)) (w : SheetsRich Z raw M)
    (same : p.i = P.t) (bit : p.b = !P.e) (pos : AtLower P.swap q i b)

include reg hh e o lo hi
include tw in
theorem low_placement :
    ∃ P : ResidualPair D (row p), p.i = P.t ∧ p.b = !P.e ∧ AtLower P.swap q i b := by
  obtain ⟨S⟩ := tw.pair
  obtain ⟨P,_,same,bit⟩ := LowerPanel.Mate.choose_side S hh
    (DoubleSheet.low_side reg hh S lo.1) lo.2
  have lt := of_decide_eq_false (RSingle.down_high reg hh e o lo.1 hi)
  have lc := lt_of_le_of_ne (not_lt.mp lt) (fun u => o.right (D.inj u.symm))
  let C : RowPair D (row p) := ⟨q.i,i,q.b,b,lc,e.left⟩
  rcases P.cases_pair hh C with h|h
  · exact (o.left (same.trans (congrArg RowPair.t h.symm))).elim
  exact ⟨P,same,bit,⟨congrArg RowPair.u h.symm,congrArg RowPair.a h.symm,
    congrArg RowPair.t h.symm,congrArg RowPair.b h.symm⟩⟩

include w
include hp tw in
theorem lower_own :
    RSingle.same (((select Z M j).pick (D.value i b)).side.port) Absent.p155 := by
  have s := w p hp tw.repr
  have r := (s.localRow.port e.left ⟨k,e.slot⟩).2.label
  rw [role,ite_eq_right o.right,ite_eq_right o.left,ite_eq_right o.apart] at r
  obtain ⟨B,_,m⟩ := s.doubled lo.1 tw
  have h : ((M j).pick (D.value i b)).side.port =
      (if decide (q.b = B.d) then (DoubleSheet.which p).table.lower
      else (DoubleSheet.which p).table.lower').side.port := by
    rw [m,show (((DoubleSheet.which p).table.plan B).menu.pick (D.value i b)) =
      (DoubleSheet.which p).table.choice B (RSingle.entry e) from Plan.pick _ hh (RSingle.entry e)]
    have lt := of_decide_eq_false (RSingle.down_high reg hh e o lo.1 hi)
    by_cases same : q.b = B.d <;> simp [DoubleSheet.choice,RSingle.entry,o.right.symm,lt,same]
  rw [h] at r
  rw [select,dite_eq_right (Adaptive.unchanged hp (fun g => g.2.2 lo.2)),h]
  exact lower_slot p lo _ r

include hq one rq
include same bit pos in
theorem lower_peer :
    let up := decide (D.ht p.i < D.ht i)
    RSingle.same (((select Z M k).pick (D.value i b)).side.port)
      (RSingle.highRef up (readHigh .d1110 up)) := by
  obtain ⟨t,v,C,c,_,m⟩ := ((w q hq rq).higherOne hi one).1
  have al := RSingle.aligned hh e.flip o.flip one C
  let up := decide (D.ht p.i < D.ht i)
  have g := RSingle.from_high c
  rw [←pos.up] at g
  have fr : D.Fresh (D.pairRows p.i i p.b b) := D.pair_fresh hh o.left _ _
  have rel : RSingle.Identifies D (D.pairRows p.i i p.b b) (D.mark P.swap.k)
      HighExact.Form.d1110.bits := by
    right
    have u : D.mark P.swap.k = D.value p.i (!p.b) + D.value i b := by
      rw [same,bit,Bool.not_not,←pos.lower,←pos.flag]
      exact P.owner
    rw [←D.mark_partner,add_assoc] at u
    simpa [HighExact.Form.bits,combination,pairRows,Fin.sum_univ_succ] using u
  have eq : t.label.form = readHigh .d1110 up := by
    apply read_bits
    apply RSingle.same_relation (up:=up) fr rel g
    intro z
    rw [OneHigh.rows]
    change RSingle.Aligned C p i b up at al
    unfold RSingle.Aligned at al
    split at al <;> rename_i d <;> obtain ⟨cu,ca,ct,cb⟩ := al <;>
      rw [cu,ca,ct,cb,RSingle.turn]
    · rw [ite_eq_left d]
      exact RSingle.pair_switch D _ _ _ _ _
    rw [ite_eq_right d]
  change RSingle.same _ (RSingle.highRef up _)
  rw [select,dite_eq_right (Adaptive.unchanged hq (fun g => one g.2.1)),m,
    RSingle.portAt hh e.flip o.flip,←eq]
  exact RSingle.high_profile t v up

include hp tw a
theorem mixed_paid :
    Due Z (cost Z raw) (select Z M) j k i b ∧ Due Z (cost Z raw) (select Z M) k j i b := by
  obtain ⟨P,same,bit,pos⟩ := low_placement reg hh e o lo hi tw
  have u := lower_own reg hh hp e o lo hi tw w
  have v := lower_peer reg hh hq e o one rq lo hi w same bit pos
  have debit := lower_debit reg hh hp hq a e o one rq lo hi tw same bit pos raw
  obtain ⟨c,d⟩ := lower_fee (decide (D.ht p.i < D.ht i))
  unfold Due quote
  rw [u.weight v,v.weight u,c,d,adjusted_symm Z _ j k]
  exact ⟨by simpa only [Nat.cast_ofNat] using debit,by simpa only [Nat.cast_ofNat] using debit⟩

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.MatePay
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.MatePay.mixed_paid
