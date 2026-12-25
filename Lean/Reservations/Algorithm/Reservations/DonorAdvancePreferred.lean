import Reservations.DonorAdvanceIncidence
import Reservations.DonorAdvancePayment

/-! # §13. Payment for either direction of the distinguished low incidence

The selected double record determines its preferred slot. For the
unique endpoint the physical dependence determines the portfolio
profile. The unused part of the double primary bound pays for the
difference between the incidence charge and its 992-tick price.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel
  SharedBits PartnerCharge
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {r : Witness.Form}
    {B : ResidualPair D (row p)} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

def preferred (Z : D.Family) (j k : J) : Prop := ∃ h : active Z j, chosen h k

def peerForm : Witness.Form → LowerOne.Form
  | .d0101 => .d0101
  | .d1111 => .d1111

theorem lower_bits {a : LowerOne.Form} (eq : a.bits = (peerForm r).bits) : a = peerForm r := by
  cases a <;> cases r <;> first | rfl | exact absurd eq (by decide +kernel)

theorem peer_ref (r : Witness.Form) : RSingle.lowRef true (peerForm r) = Witness.peer r := by
  cases r <;> rfl

theorem compatible (r : Witness.Form) (o : Bool) :
    RSingle.same (Witness.upper r o).side.port (Witness.upper r o).side.port := by
  cases r <;> cases o <;> exact ⟨rfl,rfl⟩

theorem identify (atB : FirstAt B q i b) (rel : LowerPanel.Related B r) :
    D.mark i = combination (D.pairRows q.i p.i q.b p.b) (peerForm r).bits := by
  have h := B.owner
  rw [atB.up,atB.lower,atB.flag] at h
  cases r
  · change D.mark p.i = D.value B.t B.e + D.mark B.t + D.value B.z B.f at rel
    rw [atB.lower,atB.flag] at rel
    suffices D.mark i = D.mark q.i + D.mark p.i by
      simpa [peerForm,LowerOne.Form.bits,combination,pairRows,Fin.sum_univ_succ] using this
    rw [h,rel,add_assoc,add_left_comm (D.mark q.i),←add_assoc (D.mark q.i),double_zero,zero_add]
  change D.value p.i (!p.b) = D.mark B.t + D.value B.z B.f at rel
  rw [atB.lower] at rel
  suffices D.mark i = D.value q.i q.b + (D.mark q.i + (D.value p.i p.b + D.mark p.i)) by
    simpa [peerForm,LowerOne.Form.bits,combination,pairRows,Fin.sum_univ_succ] using this
  rw [D.mark_partner,rel,←add_assoc (D.mark q.i),double_zero,zero_add,h]

variable (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b) (o : Ordinary p q i) (one : ¬twice D (row q))
    (rq : D.Represented (row q)) (lo : low p) (lq : low q) (w : SheetsRich Z raw M)

include reg hh hq e o one rq lo lq w in
theorem peer_profile (atB : FirstAt B q i b) (rel : LowerPanel.Related B r) :
    RSingle.same (((select Z M k).pick (D.value i b)).side.port) (Witness.peer r) := by
  have no := RSingle.unpaired reg hh e.flip o.flip one lq
  obtain ⟨t,v,C,fit,_,m⟩ := ((w q hq rq).lowerOne lq one no).2
  have al := RSingle.aligned hh e.flip o.flip one C
  have up := RSingle.up_low reg hh e.flip o.flip lq lo
  rw [up] at al
  obtain ⟨cu,_,ct,cb⟩ := al
  have y : D.mark C.u = combination (OneLow.basis C) (peerForm r).bits := by
    rw [cu,OneLow.basis,ct,cb]
    exact identify atB rel
  have fr := OneLow.basis_indep C hh (RSingle.below reg hh lq C) no
  have eq : t.label.form = peerForm r := by
    apply lower_bits
    rcases RSingle.from_low fit with ⟨f,_⟩|z
    · exact (RSingle.incompatible f y).elim
    exact fr.inj (z.symm.trans y)
  rw [select,dite_eq_right (unchanged hq (fun g => one g.2.1)),m,
      RSingle.portAt hh e.flip o.flip,up,←peer_ref,←eq]
  exact RSingle.low_profile t v true

include hh e in
theorem preferred_data (hp : Z j = .single p) (h : active Z j) (chosenB : chosen h k) :
    ∃ (B : ResidualPair D (row p)) (r : Witness.Form), Boost p ∧
      LowerPanel.Related B r ∧ FirstAt B q i b ∧ select Z M j = menu B r ∧
      Isolated.revise Z (count Z raw) j = r.cap := by
  unfold chosen at chosenB
  rw [e.label] at chosenB
  rw [select,dite_eq_left h,count_on h]
  generalize witness h = U at chosenB ⊢
  obtain ⟨p',hp',good,B,r,rel⟩ := U
  obtain rfl := Profile.single.inj (hp.symm.trans hp')
  change D.value i b = D.value B.k B.d at chosenB
  obtain ⟨u,v⟩ := value_inj hh chosenB.symm
  have g := B.left.symm.trans e.left
  rw [u,v,add_comm (D.value q.i q.b)] at g
  obtain ⟨c,d⟩ := value_inj hh (add_left_cancel g)
  exact ⟨B,r,good,rel,⟨u,v,c,d⟩,rfl,rfl⟩

include reg hh hp hq e o one rq lo lq w
theorem preferred_paid (a : Adj Z j k) (yes : preferred Z j k) :
    Due Z (pay Z raw) (select Z M) j k i b ∧ Due Z (pay Z raw) (select Z M) k j i b := by
  obtain ⟨h,c⟩ := yes
  obtain ⟨B,r,good,rel,atB,m,cap⟩ := preferred_data (M:=M) (raw:=raw) hh e hp h c
  have bill := joint_bill reg hh hp hq e o one rq atB a good rel
  have bounds : (r.cap : ℝ) - primaryCount Z j ≤ pay Z raw j k := by
    rw [pay,dite_eq_left h,ite_eq_left c,surplus,ite_eq_left a.actual_path,
      local_single _ p hp,cap,firstCount,ite_eq_left good.2.1.repr]
    exact le_max_right ..
  have u := adjusted_upper hh a e.slot (HighRebate.omitted Z)
  have v := ordinary_ticket Z raw k j
  have debit : adjusted Z (pay Z raw) j k ≤ 992 := by
    unfold adjusted at u ⊢
    rw [ticket_zero h k] at u
    linarith only [u,v,bounds,bill]
  have peer := peer_profile reg hh hq e o one rq lo lq w atB rel
  have entry : (((select Z M j).pick (D.value i b)).side.port) =
      (Witness.upper r (own p)).side.port := by
    rw [m,menu,show (((sheet r (own p)).plan B).menu.pick (D.value i b)) =
      (sheet r (own p)).choice B (RSingle.entry e) from Plan.pick _ hh (RSingle.entry e)]
    have lt := of_decide_eq_true (RSingle.up_low reg hh e o lo lq)
    simp [DoubleSheet.choice,RSingle.entry,o.right.symm,lt,atB.sign,sheet]
  have left := compatible r (own p)
  obtain ⟨a',b'⟩ := Witness.price r (own p)
  unfold Due quote
  rw [entry,left.weight peer,peer.weight left,a',b',adjusted_symm Z _ j k]
  exact ⟨by simpa only [Nat.cast_ofNat] using debit,by simpa only [Nat.cast_ofNat] using debit⟩

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.preferred_paid
