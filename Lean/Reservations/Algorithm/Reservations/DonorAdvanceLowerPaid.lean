import Reservations.DonorAdvanceLowerPort
import Reservations.DonorAdvanceLowPaid

/-! # §13. Pay a low unpaired double opposite a unique high endpoint -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model
open Finset Parity Classical LocalBits DonorTickets DonorGeometry SharedBits PartnerCharge
open LowerPanel LowerPanel.Joint
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {l : Layout}
    {P : ResidualPair D (row p)} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

variable (a : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b) (o : Ordinary p q i) (one : ¬twice D (row q))
    (rq : D.Represented (row q)) (hi : high q)
    (w : SheetsRich Z raw M) (pos : AtLower P q i b)
    (good : Boost p) (fit : LowerPanel.Fits P l)

include reg hh e o hi good in
theorem lower_pick (P : ResidualPair D (row p)) (l : Layout) (rev : Bool)
    (pos : AtLower (if rev then P.swap else P) q i b) :
    (((menu P l).pick (D.value i b)).side.port) = lower l (own p) rev := by
  let U := if l.reversed then P.swap else P
  let T := l.style.sheet (own p)
  change ((T.plan U).menu.pick (D.value i b)).side.port = _
  rw [show (T.plan U).menu.pick (D.value i b) = T.choice U (RSingle.entry e) from
    Plan.pick _ hh (RSingle.entry e)]
  have lt := of_decide_eq_false (RSingle.down_high reg hh e o good.1 hi)
  have sig := pos.sign
  have comp : (q.b = U.d) ↔ rev = l.reversed := by
    unfold U
    cases rev <;> cases h : l.reversed <;>
      simp [ResidualPair.swap] at sig ⊢ <;> simp [sig]
  simp [DoubleSheet.choice,RSingle.entry,o.right.symm,lt,comp,lower,T]

include reg hh hq e o one rq hi w pos good fit in
theorem peer_lower :
    let up := decide (D.ht p.i < D.ht i)
    RSingle.same (((M k).pick (D.value i b)).side.port)
      (RSingle.highRef up (readHigh (residue l) up)) := by
  obtain ⟨t,v,C,c,_,m⟩ := ((w q hq rq).higherOne hi one).1
  have al := RSingle.aligned hh e.flip o.flip one C
  let up := decide (D.ht p.i < D.ht i)
  have g := RSingle.from_high c
  rw [←pos.up] at g
  have fr : D.Fresh (OneLow.basis P.first) := D.pair_fresh hh
    ((fstLow P (DoubleSheet.low_side reg hh P good.1) good.2.2).distinct hh).symm _ _
  have eq : t.label.form = readHigh (residue l) up := by
    apply read_bits
    apply RSingle.same_relation (up:=up) fr (residue_sound reg hh good fit) g
    intro z
    rw [OneLow.basis,OneHigh.rows]
    change combination (D.pairRows p.i P.t p.b P.e) z = _
    rw [pos.lower,pos.flag]
    change RSingle.Aligned C p i b up at al
    unfold RSingle.Aligned at al
    split at al <;> rename_i d <;> obtain ⟨cu,ca,ct,cb⟩ := al <;>
      rw [cu,ca,ct,cb,RSingle.turn]
    · rw [ite_eq_left d]
      exact RSingle.pair_switch D _ _ _ _ _
    rw [ite_eq_right d]
  change RSingle.same _ (RSingle.highRef up _)
  rw [m,RSingle.portAt hh e.flip o.flip,←eq]
  exact RSingle.high_profile t v up

include reg hh a hp hq e o one rq hi pos good fit in
theorem lower_bound (h : hasEntry Z j) (g : grants h P k) :
    adjusted Z (cost Z raw) j k ≤ (lowerRate l : ℝ) := by
  have lt := DoubleSheet.low_side reg hh P good.1
  have cap : ticks D (downPanel P 0) + ticks D (downPanel P 1) ≤ (lowerRate l : ℝ) := by
    rw [←lower_count,Nat.cast_add]
    exact add_le_add
      (LowerPanel.Joint.count P reg hh lt good.2.2 fit (downCharge 0) (fun _ _ => 0))
      (LowerPanel.Joint.count P reg hh lt good.2.2 fit (downCharge 1) (fun _ _ => 1))
  have t : ticks D (remainder Z (HighRebate.omitted Z) j k i b) ≤
      ticks D (downPanel P 0) + ticks D (downPanel P 1) + cost Z raw j k := by
    rw [cost,dite_eq_left h]
    unfold ticks
    rw [←mul_add,←mul_add,←D.mean_add,←D.mean_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply D.mean_mono
    intro x s
    by_cases ev : remainder Z (HighRebate.omitted Z) j k i b x s
    swap
    · rw [ind_zeroP ev]
      exact add_nonneg (add_nonneg (ind_nonneg _) (ind_nonneg _)) (ind_nonneg _)
    rw [ind_oneP ev]
    rcases down_mem reg hh a hp hq e o one rq hi pos ev with v|v
    · rw [ind_oneP (g x s v)]
      exact le_add_of_nonneg_left (add_nonneg (ind_nonneg _) (ind_nonneg _))
    apply le_add_of_le_of_nonneg _ (ind_nonneg _)
    rcases binary (x (D.value P.k P.d)) with z|z <;> rw [z] at v <;> rw [ind_oneP v]
    · exact le_add_of_nonneg_right (ind_nonneg _)
    exact le_add_of_nonneg_left (ind_nonneg _)
  have u := adjusted_upper hh a e.slot (HighRebate.omitted Z)
  have v := ticket_le Z raw k j
  unfold adjusted at u ⊢
  rw [ticket_zero h k] at u
  linarith only [u,v,t,cap]

include reg hh a hp hq e o one rq hi w good
theorem lower_paid (h : hasEntry Z j) (fit : LowerPanel.Fits P l) (pos : AtLower P q i b)
    (g : grants h P k)
    (mp : (((select Z M j).pick (D.value i b)).side.port) = lower l (own p) false) :
    Due Z (cost Z raw) (select Z M) j k i b ∧ Due Z (cost Z raw) (select Z M) k j i b := by
  have cap := lower_bound (raw:=raw) reg hh a hp hq e o one rq hi pos good fit h g
  have peer := peer_lower reg hh hq e o one rq hi w pos good fit
  obtain ⟨same,c,d⟩ := lower_price l (own p) (decide (D.ht p.i < D.ht i))
  unfold Due quote
  rw [mp,select,dite_eq_right (absent hq (fun g => one g.2.1)),
    same.weight peer,peer.weight same,c,d,adjusted_symm Z _ j k]
  exact ⟨cap,cap⟩

theorem mixed_one :
    Due Z (cost Z raw) (select Z M) j k i b ∧ Due Z (cost Z raw) (select Z M) k j i b := by
  have h := present reg hh hp good
  obtain ⟨B,l,_,fit,m,g⟩ := data (M:=M) hp h k
  have lc := of_decide_eq_false (RSingle.down_high reg hh e o good.1 hi)
  have lt : D.ht i < D.ht q.i := lt_of_le_of_ne (not_lt.mp lc)
    (fun h => o.right (D.inj h.symm))
  let C : RowPair D (row p) := ⟨q.i,i,q.b,b,lt,e.left⟩
  rcases B.cases_pair hh C with y|y
  · have u : AtLower B q i b := ⟨congrArg RowPair.u y.symm,congrArg RowPair.a y.symm,
      congrArg RowPair.t y.symm,congrArg RowPair.b y.symm⟩
    apply lower_paid reg hh a hp hq e o one rq hi w good h fit u g
    rw [m]
    exact lower_pick reg hh e o hi good B l false u
  have u : AtLower B.swap q i b := ⟨congrArg RowPair.u y.symm,congrArg RowPair.a y.symm,
    congrArg RowPair.t y.symm,congrArg RowPair.b y.symm⟩
  apply lower_paid reg hh a hp hq e o one rq hi w good h
    (LowerPanel.Fits.swap fit) u (grants_swap h g)
  rw [m,←lower_flip]
  exact lower_pick reg hh e o hi good B l true u

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model.mixed_one
