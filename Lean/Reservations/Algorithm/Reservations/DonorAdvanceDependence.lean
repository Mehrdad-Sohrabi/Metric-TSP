import Reservations.DonorAdvanceScale

/-! # §13. The dependent upper price determines the layout uniquely -/
noncomputable section
namespace Reservations.Selection.System.Transfer.LowerPanel
open Finset Parity Classical LocalBits UpperPanel FixedShares DonorTickets SharedBits
set_option maxHeartbeats 3400000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j}
    {P : ResidualPair D (row q)} {l : Layout}
    (hh : D.Distinct) (lt : D.ht q.i < D.ht P.k) (no : ¬paired q)

private def bits (m : Mark) : Base :=
  match m with
  | .hk => ![0,1,0,1]
  | .hf => ![0,1,1,0]
  | .hfk => ![0,1,1,1]
  | .ck => ![1,0,0,1]
  | .chk => ![1,1,0,1]
  | .cfk => ![1,0,1,1]
  | .chf => ![1,1,1,0]
  | .chfk => ![1,1,1,1]

private def name : Slot → Mark
  | .hk => .hk
  | .hf => .hf
  | .hfk => .hfk
  | .ck => .ck
  | .chk => .chk

private theorem coeff (P : ResidualPair D (row q)) (m : Mark) :
    M P m = combination (base P) (bits m) := by
  cases m <;> simp [M,Mark.eval,bits,base,pairRows,combination,Fin.sum_univ_succ,add_assoc]

private theorem coeff' (P : ResidualPair D (row q)) (a : Slot) :
    X P a = combination (base P) (bits (name a)) := by
  rw [←coeff]
  cases a <;> rfl

private theorem outside {T : Type} [Fintype T] {r : T → A} {v : A} {w : T → F}
    (fr : D.Fresh (adjoin v r)) (eq : v = combination r w) : False := by
  let y : Option T → F := fun i => i.elim 1 w
  have zero : combination (adjoin v r) y = 0 := by
    change (∑ i,y i • adjoin v r i) = 0
    rw [Fintype.sum_option]
    change 1 • v + combination r w = 0
    rw [one_smul,←eq,double_zero]
  have f : y = 0 := fr.inj (zero.trans (map_zero _).symm)
  exact one_ne_zero (congrFun f none)

private theorem drop {T : Type} [Fintype T] {r : T → A} {v : A}
    (fr : D.Fresh (adjoin v r)) : D.Fresh r := by
  let ext (w : T → F) : Option T → F := fun i => i.elim 0 w
  have eq (w : T → F) : combination (adjoin v r) (ext w) = combination r w := by
    change (∑ i,ext w i • adjoin v r i) = _
    rw [Fintype.sum_option]
    change 0 • v + combination r w = _
    rw [zero_smul,zero_add]
  refine ⟨?_,fun i => fr.bounded (some i)⟩
  intro a b e
  have t := fr.inj ((eq a).trans (e.trans (eq b).symm))
  exact funext fun i => congrFun t (some i)

include hh
theorem Fits.markedCHF (u : Fits P l) (h : Related P .d0101) : l = .marked .chf := by
  have eq := (show D.mark q.i = M P .chf from h).trans (coeff ..)
  cases l
  · exact (outside (drop u) eq).elim
  · rename_i m
    obtain ⟨_,e⟩ := u
    have same := (fresh_base P hh).inj (((e.trans (coeff ..)).symm).trans eq)
    cases m <;> first | rfl | exact absurd same (by decide +kernel)
  obtain ⟨fr,_⟩ := u
  exact (outside fr eq).elim

include lt no
theorem Fits.oppositeHF (u : Fits P l) (h : Related P .d1111) : l = .one .hf true := by
  have eq := (show D.value q.i (!q.b) = X P .hf from h).trans (coeff' ..)
  cases l
  · let w : PanelState := fun i => i.elim 1 (bits .hf)
    apply (outside (w:=w) u ?_).elim
    change _ = ∑ i,w i • adjoin (D.mark q.i) (base P) i
    rw [Fintype.sum_option]
    change _ = 1 • D.mark q.i + combination (base P) (bits .hf)
    rw [show bits .hf = bits (name .hf) by rfl,one_smul,←eq,add_comm,D.mark_partner,Bool.not_not]
  · obtain ⟨_,e⟩ := u
    exact (outside (fresh_d1111 P hh lt no h) (e.trans (coeff ..))).elim
  rename_i a b
  obtain ⟨_,e⟩ := u
  cases b
  · exact (unaligned P hh lt no a .hf e h).elim
  have same := (fresh_base P hh).inj (((e.trans (coeff' ..)).symm).trans eq)
  cases a <;> first | rfl | exact absurd same (by decide +kernel)

omit lt no in
theorem Fits.markedHF (u : Fits P l) (h : D.mark q.i = M P .hf) : l = .marked .hf := by
  have eq := h.trans (coeff ..)
  cases l
  · exact (outside (drop u) eq).elim
  · rename_i m
    obtain ⟨_,e⟩ := u
    have same := (fresh_base P hh).inj (((e.trans (coeff ..)).symm).trans eq)
    cases m <;> first | rfl | exact absurd same (by decide +kernel)
  obtain ⟨fr,_⟩ := u
  exact (outside fr eq).elim

theorem Fits.slotHF (u : Fits P l) (h : D.value q.i q.b = X P .hf) :
    l = .one .hf false := by
  have eq := h.trans (coeff' ..)
  cases l
  · let w : PanelState := fun i => i.elim 0 (bits (name .hf))
    apply (outside (w:=w) u ?_).elim
    change _ = ∑ i,w i • adjoin (D.mark q.i) (base P) i
    rw [Fintype.sum_option]
    change _ = 0 • D.mark q.i + combination (base P) (bits (name .hf))
    rw [zero_smul,zero_add,←eq]
  · obtain ⟨fr,_⟩ := u
    exact (outside fr eq).elim
  rename_i a b
  obtain ⟨_,e⟩ := u
  cases b
  · have same := (fresh_base P hh).inj (((e.trans (coeff' ..)).symm).trans eq)
    cases a <;> first | rfl | exact absurd same (by decide +kernel)
  exact (unaligned P hh lt no .hf a h e).elim

end Reservations.Selection.System.Transfer.LowerPanel
#print axioms Reservations.Selection.System.Transfer.LowerPanel.Fits.oppositeHF
