import Reservations.DonorAdvanceSkyLabel
import Reservations.DonorAdvanceSkyToll

/-! # §13. Payment and profile at the low end of any high-double incidence -/
noncomputable section
namespace Reservations.Selection.System.Transfer.UpperPanel.Sky
open Finset Parity Classical LocalBits FixedShares FixedShares.PortLaw
  DonorTickets DonorGeometry SharedBits PartnerCharge
open Cover.CycleTree (Represents)
set_option maxHeartbeats 6500000
set_option maxRecDepth 18500
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k i : J} {b : Bool} {Z : D.Family}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    {P : ResidualPair D (row q)} {t : Option Shape} {raw : J → ℕ}
    (reg : D.Regular) (hh : D.Distinct)
open LowerPanel.Joint
open Adaptive.Model (AtLower)

def peer : HighExact.Form → Port
  | .free => Absent.p146
  | .d0101 | .d0110 | .d0111 => Absent.p180
  | .d1001 | .d1011 => Absent.p206
  | .d1101 | .d1111 => Absent.p124
  | .d1110 => Absent.p155

theorem one_peer {r : HighExact.Form} {u : LowerOne.Form}
    (h : u.bits = r.bits) : (RSingle.lowRef false u).profile = (peer r).profile := by
  cases u <;> cases r <;> first | rfl | exact absurd h (by decide +kernel)

theorem two_peer {r : HighExact.Form} {l : LowerPanel.Layout} (o : Bool)
    (h : (Adaptive.Model.residue l).bits = r.bits) :
    RSingle.same (Adaptive.Model.lower l o false) (peer r) := by
  have eq : Adaptive.Model.residue l = r := by
    generalize Adaptive.Model.residue l = a at h ⊢
    cases a <;> cases r <;> first | rfl | exact absurd h (by decide +kernel)
  rw [←eq]
  cases l with
  | independent => cases o <;> exact ⟨rfl,rfl⟩
  | marked m => cases m <;> cases o <;> exact ⟨rfl,rfl⟩
  | one u v => cases u <;> cases v <;> cases o <;> exact ⟨rfl,rfl⟩

variable {B : ResidualPair D (row p)} {l : LowerPanel.Layout} {M : J → Menu (A:=A)}
    {up : Bool} (a : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b) (o : PortLaw.Ordinary p q i)
    (rp : D.Represented (row p)) (lo : low p) (g : Good q)
    (w : SheetsRich Z raw M) (fit : Fits P t) (pos : At P p i b up)

def PeerPaid (Z : D.Family) (p : D.SinglePair j) (q : D.SinglePair k)
    (raw : J → ℕ) (M : J → Menu (A:=A)) (i : J) (b : Bool) (r : HighExact.Form) : Prop :=
  ticks D (toll Z p q i b) ≤ Adaptive.Model.cost Z raw j k ∧
    RSingle.same (((Adaptive.Model.select Z M j).pick (D.value i b)).side.port) (peer r)

include reg hh hp e o g fit pos

include hq rp lo w in
theorem unique_paid (one : ¬twice D (row p)) :
    PeerPaid Z p q raw M i b (relation t up) := by
  refine ⟨single_toll reg hh hp hq e o rp g one raw,?_⟩
  have ok := RSingle.unpaired reg hh e o one lo
  obtain ⟨u,v,C,f,_,m⟩ := ((w p hp rp).lowerOne lo one ok).2
  have al := RSingle.aligned hh e o one C
  have dn := RSingle.down_high reg hh e o lo g.1
  rw [dn] at al
  obtain ⟨cu,_,ct,cb⟩ := al
  have h := RSingle.from_low f
  rw [cu,OneLow.basis,ct,cb] at h
  have ueq := RSingle.same_relation (up:=false) (D.pair_fresh hh o.left p.b b)
    (identifies reg hh fit pos) h (fun _ => rfl)
  have z := RSingle.low_profile u v false
  rw [Adaptive.Model.select,dite_eq_right (Adaptive.Model.absent hp (fun g => one g.2.1)),m,
    RSingle.portAt hh e o,dn]
  exact ⟨z.1.trans (one_peer ueq),z.2⟩

include a in
theorem both_unpaired (h : Adaptive.Model.hasEntry Z j)
    (good : Boost p) (f : LowerPanel.Fits B l)
    (dn : AtLower B q i b) (grant : Adaptive.Model.grants h B k)
    (pick : ((Adaptive.Model.select Z M j).pick (D.value i b)).side.port =
      Adaptive.Model.lower l (Adaptive.own p) false) :
    PeerPaid Z p q raw M i b (relation t up) := by
  constructor
  · rw [Adaptive.Model.cost,dite_eq_left h]
    exact ticks_mono fun x s v => grant x s (lower_request a hp e dn v)
  rw [pick]
  have rel := Adaptive.Model.residue_sound reg hh good f
  rw [OneLow.basis] at rel
  change RSingle.Identifies D (D.pairRows p.i B.t p.b B.e) (D.mark B.k) _ at rel
  rw [dn.lower,dn.flag,dn.up] at rel
  apply two_peer
  exact RSingle.same_relation (up:=false) (D.pair_fresh hh o.left p.b b)
    (identifies reg hh fit pos) rel (fun _ => rfl)

include a lo w
theorem both_paired (pair : paired p) (tw : twice D (row p)) :
    PeerPaid Z p q raw M i b (relation t up) := by
  have low : lowPair p := ⟨lo,pair⟩
  obtain ⟨B,same,bit,dn⟩ := Adaptive.MatePay.low_placement reg hh e o low g.1 tw
  constructor
  · have lt := DoubleSheet.low_side reg hh B lo
    have ne : D.value B.k B.d ≠ singletonRow D j k := by
      rw [e.label,←dn.lower,←dn.flag]
      intro y
      exact B.zk.ne (congrArg D.ht (value_inj hh y).1.symm)
    obtain ⟨_,_,off⟩ := single_of_code (Z:=Z) a.facts.1.1
    have both := (common_claim reg hh hp off ne tw.repr
      (P:=B) (fun _ _ t h => Adaptive.MatePay.into_primary reg hh hp low same bit a t (.inl h))).trans
      (paired_capacity B reg hh lt same bit)
    have r : ticks D (Adaptive.MatePay.reserve Z j) ≤ ticks D (call Z B (D.value B.k B.d)) :=
      ticks_mono fun _ _ u => Adaptive.MatePay.reserve_call reg hh hp a low same bit u
    have v : ticks D (toll Z p q i b) ≤ ticks D (call Z B (singletonRow D j k)) :=
      ticks_mono fun _ _ u => turn_call B (lower_request a hp e dn u)
    have no : ¬Boost p := fun z => z.2.2 pair
    have bad : ¬RSingle.Eligible p := fun z => z.2.1 tw
    have cap : Isolated.revise Z (Adaptive.count Z raw) j = 1728 := by
      rw [Adaptive.count_off (Adaptive.unchanged hp no),RSingle.off hp bad,PortLaw.unchanged hp no,
        change_eq reg hh hp low,boundAt,ite_eq_left tw]
    have dst : Adaptive.MatePay.target Z j k := by
      refine ⟨p,hp,low,tw,B.k,!B.d,by rw [Bool.not_not];exact Adaptive.MatePay.main_link same bit,.inr ?_⟩
      rw [e.label,←dn.lower,←dn.flag,add_comm]
      exact B.right
    rw [Adaptive.Model.cost,dite_eq_right (Adaptive.Model.absent hp no),Adaptive.MatePay.cost,ite_eq_left dst]
    refine le_trans ?_ (le_max_right ..)
    rw [FixedShares.surplus,ite_eq_left a.actual_path,local_single _ p hp,cap,firstCount,ite_eq_left tw.repr]
    push_cast
    apply le_trans _ (sub_le_sub (le_max_right ..) (le_refl _))
    linarith only [both,r,v]
  have rel : RSingle.Identifies D (D.pairRows p.i i p.b b) (D.mark q.i)
      HighExact.Form.d1110.bits := by
    right
    have u : D.mark q.i = D.value p.i (!p.b) + D.value i b := by
      rw [same,bit,Bool.not_not,←dn.lower,←dn.flag,←dn.up]
      exact B.owner
    rw [←D.mark_partner,add_assoc] at u
    simpa [HighExact.Form.bits,combination,pairRows,Fin.sum_univ_succ] using u
  have eq : relation t up = .d1110 := by
    have y : HighExact.Form.d1110.bits = (relation t up).bits :=
      RSingle.same_relation (up:=false) (D.pair_fresh hh o.left p.b b)
        (identifies reg hh fit pos) rel (fun _ => rfl)
    generalize relation t up = z at y ⊢
    cases z <;> first | rfl | exact absurd y (by decide +kernel)
  rw [eq,Adaptive.Model.select,dite_eq_right (Adaptive.Model.absent hp (fun v => v.2.2 pair))]
  have z := Adaptive.MatePay.lower_own reg hh hp e o low g.1 tw w
  rw [Adaptive.select,dite_eq_right (Adaptive.unchanged hp (fun v => v.2.2 pair))] at z
  exact z

include hq rp
theorem peer_paid : PeerPaid Z p q raw M i b (relation t up) := by
  by_cases tw : twice D (row p)
  swap
  · exact unique_paid reg hh hp hq e o rp lo g w fit pos tw
  by_cases pair : paired p
  · exact both_paired reg hh a hp e o lo g w fit pos pair tw
  have good : Boost p := ⟨lo,tw,pair⟩
  have h := Adaptive.Model.present reg hh hp good
  obtain ⟨B,l,_,f,m,z⟩ := Adaptive.Model.data (M:=M) hp h k
  have lc := of_decide_eq_false (RSingle.down_high reg hh e o lo g.1)
  have lt : D.ht i < D.ht q.i := lt_of_le_of_ne (not_lt.mp lc)
    (fun h => o.right (D.inj h.symm))
  let C : RowPair D (row p) := ⟨q.i,i,q.b,b,lt,e.left⟩
  rcases B.cases_pair hh C with y|y
  · have u : AtLower B q i b := ⟨congrArg RowPair.u y.symm,congrArg RowPair.a y.symm,
      congrArg RowPair.t y.symm,congrArg RowPair.b y.symm⟩
    apply both_unpaired reg hh a hp e o g fit pos h good f u z
    rw [m]
    exact Adaptive.Model.lower_pick reg hh e o g.1 good B l false u
  have u : AtLower B.swap q i b := ⟨congrArg RowPair.u y.symm,congrArg RowPair.a y.symm,
    congrArg RowPair.t y.symm,congrArg RowPair.b y.symm⟩
  apply both_unpaired reg hh a hp e o g fit pos h good (LowerPanel.Fits.swap f) u
    (Adaptive.Model.grants_swap h z)
  rw [m,←Adaptive.Model.lower_flip]
  exact Adaptive.Model.lower_pick reg hh e o g.1 good B l true u

end Reservations.Selection.System.Transfer.UpperPanel.Sky
#print axioms Reservations.Selection.System.Transfer.UpperPanel.Sky.peer_paid
