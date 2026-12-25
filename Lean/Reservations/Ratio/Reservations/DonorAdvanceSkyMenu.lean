import Reservations.DonorAdvanceSkyAmount

/-! # §13. Realize the high menu and read both orders of its ordinary price -/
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
open DoubleSheet

def menu (P : ResidualPair D (row q)) (t : Option Shape) : Menu (A:=A) :=
  ((sheet (kind t) (mode q)).plan (if reverse t then P.swap else P)).menu

def slot (u : Kind) (m : Mode) (first up : Bool) : Port :=
  let T := sheet u m
  (if first then (if up then T.upper else T.lower) else
    (if up then T.upper' else T.lower')).side.port

def atPort (t : Option Shape) (m : Mode) (rev up : Bool) :=
  slot (kind t) m (rev == reverse t) up

def fromSide (t : Option Shape) (rev : Bool) := if rev then flipped t else t

set_option maxHeartbeats 22000000 in
theorem slot_eq (u : Kind) (m : Mode) (first up : Bool) :
    RSingle.same (slot u m first up) (slot u .bare first up) := by
  cases u <;> cases m <;> cases first <;> cases up <;> exact ⟨rfl,rfl⟩

set_option maxHeartbeats 28000000 in
theorem bare_price (t : Option Shape) (rev up : Bool) (ok : t ≠ some .fu) :
    let y := fromSide t rev
    let a := atPort t .bare rev up
    let b := peer (relation y up)
    a.weight b = fee y up ∧ b.weight a = fee y up := by
  cases t with
  | none => cases rev <;> cases up <;> decide +kernel
  | some u => cases u <;> cases rev <;> cases up <;> first | contradiction | decide +kernel

theorem price (t : Option Shape) (rev up : Bool) (ok : t ≠ some .fu) (m : Mode)
    {v : Port} (h : RSingle.same v (peer (relation (fromSide t rev) up))) :
    (atPort t m rev up).weight v = fee (fromSide t rev) up ∧
    v.weight (atPort t m rev up) = fee (fromSide t rev) up := by
  have u : RSingle.same (atPort t m rev up) (atPort t .bare rev up) := slot_eq _ _ _ _
  rw [u.weight h,h.weight u]
  exact bare_price t rev up ok

variable (g : Good q)
include reg hh g
theorem labelled (u : Kind) : Labels q P (sheet u (mode q)) := by
  have tw := g.2.1
  obtain ⟨_,cat,off,_⟩ := data reg hh tw
  rw [mode_key g] at cat off
  have lt := panel_below P reg hh g.1
  have no : q.i ≠ P.t := fun h => (P.tk.trans lt).ne (congrArg D.ht h.symm)
  have nt : q.i ≠ P.k := fun h => lt.ne (congrArg D.ht h.symm)
  have nz : q.i ≠ P.z := fun h => (P.zk.trans lt).ne (congrArg D.ht h.symm)
  have tk : P.t ≠ P.k := fun h => P.tk.ne (congrArg D.ht h)
  have zk : P.z ≠ P.k := fun h => P.zk.ne (congrArg D.ht h)
  obtain ⟨v,w,v',w',y⟩ := tags u (mode q)
  exact ⟨ordinary_match reg hh tw cat off v nt no tk (decide_eq_false P.tk.not_gt).symm,
    ordinary_match reg hh tw cat off w no nt tk.symm (decide_eq_true P.tk).symm,
    ordinary_match reg hh tw cat off v' nt nz zk (decide_eq_false P.zk.not_gt).symm,
    ordinary_match reg hh tw cat off w' nz nt zk.symm (decide_eq_true P.zk).symm,
    complete_match reg hh tw cat off y⟩

theorem realizes (fit : Fits P t) (tally : HighTally Z q (cap t)) :
    Realizes q (cap t) (menu P t) := by
  have m := listed (kind t) (mode q)
  rw [←mode_key g,(data reg hh g.2.1).1] at m
  exact (valid hh g.2.1 (positions (kind t) (mode q)) (labelled reg hh g _) m
    (affordable reg hh g fit tally)).realizes hh

theorem rate : DoubleSheet.Rate q (menu P t) (1024 + (kind t).extra) := by
  intro i b owner see
  rw [menu,q_lookup hh _ _ owner see,←(data reg hh g.2.1).1,mode_key g]
  exact payment (kind t) (mode q)

omit reg g in
theorem pick (e : Edge p q i b) (o : PortLaw.Ordinary p q i) (t : Option Shape)
    (P : ResidualPair D (row q)) (rev up : Bool)
    (pos : At (if rev then P.swap else P) p i b up) :
    ((menu P t).pick (D.value i b)).side.port = atPort t (mode q) rev up := by
  let U := if reverse t then P.swap else P
  let T := sheet (kind t) (mode q)
  let B := if rev then P.swap else P
  have flag : (B.d = U.d) ↔ rev = reverse t := by
    unfold B U
    cases rev <;> cases h : reverse t <;> simp [ResidualPair.swap]
  change ((T.plan U).menu.pick (D.value i b)).side.port = _
  rw [show (T.plan U).menu.pick (D.value i b) = T.choice U (RSingle.entry e.flip) from
    Plan.pick _ hh (RSingle.entry e.flip)]
  cases up
  · change Adaptive.Model.AtLower B p i b at pos
    have n : ¬D.ht p.i < D.ht i := by rw [←pos.up,←pos.lower];exact B.tk.not_gt
    have h : (p.b = U.d) ↔ rev = reverse t := by rw [←pos.sign];exact flag
    simp [DoubleSheet.choice,RSingle.entry,o.left.symm,n,h,atPort,slot,T]
  change Adaptive.FirstAt B p i b at pos
  have n : D.ht p.i < D.ht i := by rw [←pos.up,←pos.lower];exact B.tk
  have h : (b = U.d) ↔ rev = reverse t := by rw [←pos.sign];exact flag
  simp [DoubleSheet.choice,RSingle.entry,o.left.symm,n,h,atPort,slot,T]

end Reservations.Selection.System.Transfer.UpperPanel.Sky
#print axioms Reservations.Selection.System.Transfer.UpperPanel.Sky.realizes
#print axioms Reservations.Selection.System.Transfer.UpperPanel.Sky.price
