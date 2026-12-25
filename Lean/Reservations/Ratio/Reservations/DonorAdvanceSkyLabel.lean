import Reservations.DonorAdvanceSkySwap
import Reservations.DonorAdvanceSkyPlane

/-! # §13. Shared four-row coordinates at the lower peer

When K is present, vary K with U,C,H,F fixed at zero. This is also
possible for a fresh D. In either case the lower peer sees a fresh
mark. The remaining shapes give the explicit four-bit relation.
-/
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

def probe : PanelState := fun i => i.elim 0 ![0,0,0,1]

theorem probe_value (t : Option Shape) (up : Bool) (h : relation t up = .free) :
    bits t probe 1 = 1 := by
  cases t with
  | none => rfl
  | some u => cases u <;> cases up <;> first | contradiction | decide +kernel

def basis (P : ResidualPair D (row q)) (up : Bool) : Fin 4 → A :=
  if up then D.pairRows P.t P.k P.e P.d else D.pairRows P.k P.t P.d P.e

theorem basis_at {up : Bool} (pos : At P p i b up) :
    basis P up = D.pairRows p.i i p.b b := by
  cases up
  · change Adaptive.Model.AtLower P p i b at pos
    simp [basis,pos.up,pos.lower,pos.sign,pos.flag]
  change Adaptive.FirstAt P p i b at pos
  simp [basis,pos.up,pos.lower,pos.sign,pos.flag]

include reg hh in
theorem free (fit : Fits P t) (up : Bool) (h : relation t up = .free) :
    D.Fresh (adjoin (D.mark q.i) (basis P up)) := by
  have ne : P.t ≠ P.k := fun z => P.tk.ne (congrArg D.ht z)
  have fr : D.Fresh (basis P up) := by
    cases up
    · exact D.pair_fresh hh ne.symm _ _
    exact D.pair_fresh hh ne _ _
  rcases span_or_fresh fr (D.mark_below q.i) with ⟨w,y⟩|v
  swap
  · exact v
  obtain ⟨x,u,m⟩ := realized reg hh fit probe 1
  have a : x (D.value P.k P.d) = 0 := congrFun u none
  have c : x (D.value P.t P.e) = 0 := congrFun u (some 0)
  have d : x (D.mark P.t) = 0 := congrFun u (some 1)
  have f : x (D.value P.z P.f) = 0 := congrFun u (some 2)
  rw [probe_value t up h,y] at m
  cases up <;> simp [basis,combination,Fin.sum_univ_succ,pairRows,P.owner,map_smul,a,c,d,f] at m

set_option maxHeartbeats 26000000 in
theorem known (fit : Fits P t) (up : Bool) (h : relation t up ≠ .free) :
    D.mark q.i = combination (basis P up) (relation t up).bits := by
  cases t with
  | none => cases up <;> contradiction
  | some u =>
    change D.mark q.i = value P u at fit
    rw [fit]
    have two (a : A) : (2 : ℤ) • a = 0 := by
      rw [show (2 : ℤ) = 1+1 by decide,add_smul,one_zsmul,double_zero]
    cases u <;> cases up <;> try contradiction
    all_goals
      simp [basis,combination,Fin.sum_univ_succ,pairRows,P.owner,value,Shape.form,relation,
        HighExact.Form.bits]
    all_goals abel_nf
    all_goals simp [two]

include reg hh
theorem identifies (fit : Fits P t) {up : Bool} (pos : At P p i b up) :
    RSingle.Identifies D (D.pairRows p.i i p.b b) (D.mark q.i) (relation t up).bits := by
  rw [←basis_at pos]
  by_cases h : relation t up = .free
  · exact .inl ⟨free reg hh fit up h,by rw [h];rfl⟩
  exact .inr (known fit up h)

end Reservations.Selection.System.Transfer.UpperPanel.Sky
#print axioms Reservations.Selection.System.Transfer.UpperPanel.Sky.identifies
