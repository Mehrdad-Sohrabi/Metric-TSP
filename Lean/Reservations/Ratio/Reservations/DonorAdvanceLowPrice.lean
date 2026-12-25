import Reservations.DonorAdvanceTariff
import Reservations.DonorAdvanceCanonical
import Reservations.DonorAdvanceDependence

/-! # §13. Ordinary upper prices for the common low-double table

Two exceptional first-side forms would contract to the forbidden
plane. The two other distinguished first-side forms prescribe their
own unique peer profile. Every remaining upper incidence with a
unique low peer has the free profile.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model
open Finset Parity Classical LocalBits DonorTickets DonorGeometry SharedBits PartnerCharge
open LowerPanel RDouble
open Cover.CycleTree (Represents)
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {l : Layout}
    {B : ResidualPair D (row p)} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

def upper (l : Layout) (o rev : Bool) : Port :=
  let t := l.style.sheet o
  (if rev = l.reversed then t.upper else t.upper').side.port

theorem upper_flip (l : Layout) (o : Bool) :
    upper l o true = upper l.flip o false := by
  cases l with
  | independent => cases o <;> rfl
  | marked m => cases o <;> cases m <;> rfl
  | one a b => cases o <;> cases a <;> cases b <;> rfl

def peer : Layout → Port
  | .marked .chf => Witness.peer .d0101
  | .one .hf true => Witness.peer .d1111
  | _ => RSingle.lowRef true .free

theorem price (l : Layout) (o : Bool) (a : l ≠ .marked .hf) (b : l ≠ .one .hf false) :
    let u := upper l o false
    RSingle.same u u ∧ u.weight (peer l) = l.style.rate l.reversed ∧
      (peer l).weight u = l.style.rate l.reversed := by
  have t : ∀ f : Layout, ∀ own : Bool, RSingle.same (upper f own false) (upper f own false) := by
    intro f own
    cases f with
    | independent => cases own <;> exact ⟨rfl,rfl⟩
    | marked m => cases own <;> cases m <;> exact ⟨rfl,rfl⟩
    | one u v => cases own <;> cases u <;> cases v <;> exact ⟨rfl,rfl⟩
  refine ⟨t l o,?_⟩
  cases l with
  | independent => cases o <;> decide +kernel
  | marked m => cases o <;> cases m <;> first | contradiction | decide +kernel
  | one u v => cases o <;> cases u <;> cases v <;> first | contradiction | decide +kernel

variable (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b) (o : Ordinary p q i) (one : ¬twice D (row q))
    (rq : D.Represented (row q)) (lo : low p) (lq : low q)
    (w : SheetsRich Z raw M) (atB : FirstAt B q i b)
    (good : Boost p) (fit : LowerPanel.Fits B l)
    [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)

include reg hh hg e o lq atB good fit in
theorem possible_upper : l ≠ .marked .hf ∧ l ≠ .one .hf false := by
  have la := of_decide_eq_true (RSingle.up_low reg hh e.flip o.flip lq good.1)
  have lc := of_decide_eq_true (RSingle.up_low reg hh e o good.1 lq)
  have h := B.owner
  rw [atB.up,atB.lower,atB.flag] at h
  constructor
  · rintro rfl
    obtain ⟨_,m⟩ := fit
    change D.mark p.i = D.mark B.t + D.value B.z B.f at m
    rw [atB.lower] at m
    apply no_upper_configuration hg hh e o la lc good.2.1
    right
    rw [h,m,←D.mark_partner,add_comm (D.mark q.i),add_add_add_comm,double_zero,add_zero,add_comm]
  rintro rfl
  obtain ⟨_,m⟩ := fit
  change D.value p.i p.b = D.mark B.t + D.value B.z B.f at m
  rw [atB.lower] at m
  apply no_upper_plane hg hh e.same e.slot e.left o.apart la lc (companion e lc good.2.1)
  left
  exact ⟨q.i,!q.b,lc,by
    rw [h,m,←D.mark_partner,add_add_add_comm,double_zero,add_zero,add_comm]⟩

include reg hh hg hp hq e o one rq lq w atB good fit in
theorem peer_upper :
    RSingle.same (((M k).pick (D.value i b)).side.port) (peer l) := by
  have old : Adaptive.select Z M k = M k :=
    dite_eq_right (Adaptive.unchanged hq (fun g => one g.2.1))
  by_cases u : l = .marked .chf
  · subst l
    obtain ⟨_,m⟩ := fit
    rw [←old]
    exact peer_profile reg hh hq e o one rq good.1 lq w atB (r:=.d0101) m
  by_cases v : l = .one .hf true
  · subst l
    obtain ⟨_,m⟩ := fit
    rw [←old]
    exact peer_profile reg hh hq e o one rq good.1 lq w atB (r:=.d1111) m
  have off : ¬preferred Z j k := by
    rintro ⟨h,c⟩
    obtain ⟨T,r,_,rel,atT,_,_⟩ := preferred_data (M:=M) (raw:=raw) hh e hp h c
    cases r
    · apply u
      apply LowerPanel.Fits.markedCHF hh fit
      rw [form_0101,atB.up,atB.lower,←atT.up,←atT.lower]
      exact form_0101.mp rel
    apply v
    apply LowerPanel.Fits.oppositeHF hh (DoubleSheet.low_side reg hh B good.1) good.2.2 fit
    rw [form_1111,atB.up,atB.lower,atB.flag,←atT.up,←atT.lower,←atT.flag]
    exact form_1111.mp rel
  have fresh := (ordinary_cases reg hh hg hp e o good.1 lq good.2.1 off).resolve_left good.2.2
  have no := RSingle.unpaired reg hh e.flip o.flip one lq
  obtain ⟨t,y,C,fits,_,m⟩ := ((w q hq rq).lowerOne lq one no).2
  have al := RSingle.aligned hh e.flip o.flip one C
  have up := RSingle.up_low reg hh e.flip o.flip lq good.1
  rw [up] at al
  obtain ⟨cu,_,ct,cb⟩ := al
  have eq : t.label.form = .free := by
    rcases RSingle.from_low fits with ⟨_,f⟩|z
    · generalize t.label.form = g at f ⊢
      cases g <;> first | rfl | exact absurd f (by decide +kernel)
    rw [cu,OneLow.basis,ct,cb,RSingle.pair_switch] at z
    exact (RSingle.incompatible fresh z).elim
  have same : peer l = RSingle.lowRef true .free := by
    unfold peer
    split <;> first | rfl | contradiction
  rw [m,RSingle.portAt hh e.flip o.flip,up,same,←eq]
  exact RSingle.low_profile t y true

include reg hh e o lo lq in
theorem upper_pick (B : ResidualPair D (row p)) (l : Layout) (rev : Bool)
    (atB : FirstAt (if rev then B.swap else B) q i b) :
    (((menu B l).pick (D.value i b)).side.port) = upper l (own p) rev := by
  let U := if l.reversed then B.swap else B
  let T := l.style.sheet (own p)
  change ((T.plan U).menu.pick (D.value i b)).side.port = _
  rw [show (T.plan U).menu.pick (D.value i b) = T.choice U (RSingle.entry e) from
    Plan.pick _ hh (RSingle.entry e)]
  have lt := of_decide_eq_true (RSingle.up_low reg hh e o lo lq)
  have sig := atB.sign
  have comp : (b = U.d) ↔ rev = l.reversed := by
    unfold U
    cases rev <;> cases h : l.reversed <;>
      simp [ResidualPair.swap] at sig ⊢ <;> simp [sig]
  simp [DoubleSheet.choice,RSingle.entry,o.right.symm,lt,comp,upper,T]

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model.peer_upper
