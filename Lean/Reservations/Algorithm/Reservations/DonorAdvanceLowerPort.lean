import Reservations.DonorAdvanceLowPrice
import Reservations.DonorAdvanceLowerCell

/-! # §13. The lower profile read in the unique high peer's order -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model
open Finset Parity Classical LocalBits DonorTickets DonorGeometry SharedBits PartnerCharge
open LowerPanel LowerPanel.Joint RDouble
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {l : Layout}
    {P : ResidualPair D (row p)} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

def lower (l : Layout) (o rev : Bool) : Port :=
  let t := l.style.sheet o
  (if rev = l.reversed then t.lower else t.lower').side.port

theorem lower_flip (l : Layout) (o : Bool) :
    lower l o true = lower l.flip o false := by
  cases l with
  | independent => cases o <;> rfl
  | marked m => cases o <;> cases m <;> rfl
  | one a b => cases o <;> cases a <;> cases b <;> rfl

def residue : Layout → HighExact.Form
  | .marked .hf => .d0111
  | .marked .chf => .d0101
  | .one .hf false => .d1011
  | .one .hf true => .d1111
  | _ => .free

def readHigh : HighExact.Form → Bool → HighExact.Form
  | .d0111, true => .d1101
  | .d1011, true => .d1110
  | .d1101, true => .d0111
  | .d1110, true => .d1011
  | .d0110, true => .d1001
  | .d1001, true => .d0110
  | r, _ => r

theorem read_bits {r t : HighExact.Form} {up : Bool}
    (h : t.bits = RSingle.turn up r.bits) : t = readHigh r up := by
  cases r <;> cases up <;> cases t <;> first | rfl | exact absurd h (by decide +kernel)

theorem lower_price (l : Layout) (o up : Bool) :
    let u := lower l o false
    let v := RSingle.highRef up (readHigh (residue l) up)
    RSingle.same u u ∧ u.weight v = lowerRate l ∧ v.weight u = lowerRate l := by
  have t : ∀ f : Layout, ∀ own : Bool, RSingle.same (lower f own false) (lower f own false) := by
    intro f own
    cases f with
    | independent => cases own <;> exact ⟨rfl,rfl⟩
    | marked m => cases own <;> cases m <;> exact ⟨rfl,rfl⟩
    | one u v => cases own <;> cases u <;> cases v <;> exact ⟨rfl,rfl⟩
  refine ⟨t l o,?_⟩
  cases l with
  | independent => cases o <;> cases up <;> decide +kernel
  | marked m => cases o <;> cases up <;> cases m <;> decide +kernel
  | one u v => cases o <;> cases up <;> cases u <;> cases v <;> decide +kernel

theorem lower_0111 : D.mark p.i = LowerPanel.M P .hf ↔
    D.mark P.k = D.mark p.i + D.value P.t (!P.e) := by
  change D.mark p.i = D.mark P.t + D.value P.z P.f ↔ _
  have h : D.mark P.t + D.value P.z P.f = D.mark P.k + D.value P.t (!P.e) := by
    rw [P.owner,←D.mark_partner,add_add_add_comm,double_zero,zero_add,add_comm]
  rw [h]
  exact ⟨fun u => (cancel_right u).symm,fun u => (cancel_right u).symm⟩

theorem lower_1011 : D.value p.i p.b = LowerPanel.X P .hf ↔
    D.mark P.k = D.value p.i p.b + D.value P.t (!P.e) := by
  change D.value p.i p.b = D.mark P.t + D.value P.z P.f ↔ _
  have h : D.mark P.t + D.value P.z P.f = D.mark P.k + D.value P.t (!P.e) := by
    rw [P.owner,←D.mark_partner,add_add_add_comm,double_zero,zero_add,add_comm]
  rw [h]
  exact ⟨fun u => (cancel_right u).symm,fun u => (cancel_right u).symm⟩

include reg hh in
theorem residue_sound (good : Boost p) (fit : LowerPanel.Fits P l) :
    RSingle.Identifies D (OneLow.basis P.first) (D.mark P.k) (residue l).bits := by
  have lt := DoubleSheet.low_side reg hh P good.1
  have ne := (fstLow P lt good.2.2).distinct hh
  obtain ⟨r,u⟩ := RDouble.choose hh (B:=P.first) lt ne
  have same : r = residue l := by
    rcases restriction hh good.2.1 u with rfl|rfl|rfl|rfl|rfl|rfl
    · have fr : D.Fresh (adjoin (D.mark P.k) (OneLow.basis P.first)) := u
      have eq : residue l = .free := by
        by_cases h : l = .marked .hf
        · subst l
          obtain ⟨_,z⟩ := fit
          have t := lower_0111.mp z
          rw [←D.mark_partner] at t
          exact (RSingle.incompatible (w:=HighExact.Form.d0111.bits) fr
            (by simpa [HighExact.Form.bits,OneLow.basis,ResidualPair.first,combination,
              pairRows,Fin.sum_univ_succ] using t)).elim
        by_cases v : l = .marked .chf
        · subst l
          obtain ⟨_,z⟩ := fit
          have t := form_0101.mp z
          exact (RSingle.incompatible (w:=HighExact.Form.d0101.bits) fr
            (by simpa [HighExact.Form.bits,OneLow.basis,ResidualPair.first,combination,
              pairRows,Fin.sum_univ_succ] using t)).elim
        by_cases d : l = .one .hf false
        · subst l
          obtain ⟨_,z⟩ := fit
          have t := lower_1011.mp z
          rw [←D.mark_partner] at t
          exact (RSingle.incompatible (w:=HighExact.Form.d1011.bits) fr
            (by simpa [HighExact.Form.bits,OneLow.basis,ResidualPair.first,combination,
              pairRows,Fin.sum_univ_succ] using t)).elim
        by_cases y : l = .one .hf true
        · subst l
          obtain ⟨_,z⟩ := fit
          have t := form_1111.mp z
          rw [←D.mark_partner,←D.mark_partner,add_assoc] at t
          exact (RSingle.incompatible (w:=HighExact.Form.d1111.bits) fr
            (by simpa [HighExact.Form.bits,OneLow.basis,ResidualPair.first,combination,
              pairRows,Fin.sum_univ_succ] using t)).elim
        unfold residue
        split <;> first | rfl | contradiction
      exact eq.symm
    · have h : Related P .d0101 := by
        rw [form_0101]
        simpa [RDouble.fits,HighExact.Form.bits,OneLow.basis,ResidualPair.first,combination,
          pairRows,Fin.sum_univ_succ] using u
      rw [LowerPanel.Fits.markedCHF hh fit h]; rfl
    · have h : D.mark p.i = LowerPanel.M P .hf := by
        rw [lower_0111,←D.mark_partner]
        simpa [RDouble.fits,HighExact.Form.bits,OneLow.basis,ResidualPair.first,combination,
          pairRows,Fin.sum_univ_succ] using u
      rw [LowerPanel.Fits.markedHF hh fit h]; rfl
    · have h : D.value p.i p.b = LowerPanel.X P .hf := by
        rw [lower_1011,←D.mark_partner]
        simpa [RDouble.fits,HighExact.Form.bits,OneLow.basis,ResidualPair.first,combination,
          pairRows,Fin.sum_univ_succ] using u
      rw [LowerPanel.Fits.slotHF hh lt good.2.2 fit h]; rfl
    · exact (good.2.2 ((paired_iff hh u lt ne).mpr rfl)).elim
    have h : Related P .d1111 := by
      rw [form_1111,←D.mark_partner,←D.mark_partner,add_assoc]
      simpa [RDouble.fits,HighExact.Form.bits,OneLow.basis,ResidualPair.first,combination,
        pairRows,Fin.sum_univ_succ] using u
    rw [LowerPanel.Fits.oppositeHF hh lt good.2.2 fit h]; rfl
  rw [←same]
  unfold RDouble.fits at u
  split at u
  next h => rw [h]; exact .inl ⟨u,rfl⟩
  exact .inr u

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model.lower_price
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model.residue_sound
