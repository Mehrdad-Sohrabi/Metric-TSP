import Reservations.DonorAdvanceScale

/-! # §13. Invariance of the low double layout under exchange of the two sides -/
noncomputable section
namespace Reservations.Selection.System.Transfer.LowerPanel
open Finset Parity Classical LocalBits UpperPanel FixedShares DonorTickets SharedBits
set_option maxHeartbeats 3400000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j}
    {P : ResidualPair D (row q)} {l : Layout}

private theorem transform {T : Type} [Fintype T] {r t : T → A} (h : D.Fresh r)
    (e : T ≃ T) (eq : ∀ i, t i = r (e i)) : D.Fresh t := by
  constructor
  · have map (w : T → F) : combination r (w ∘ e.symm) = combination t w := by
      symm
      change ∑ i, w i • t i = ∑ i, (w ∘ e.symm) i • r i
      exact Fintype.sum_equiv e _ _ (fun i => by simp [eq])
    intro a b ab
    have u := h.inj ((map a).trans (ab.trans (map b).symm))
    funext i
    simpa using congrFun u (e i)
  exact fun i => eq i ▸ h.bounded (e i)

private def turn : Fin 4 ≃ Fin 4 where
  toFun i := i + 2
  invFun i := i + 2
  left_inv := by decide
  right_inv := by decide

private theorem turned (P : ResidualPair D (row q)) (i : Fin 4) :
    base P.swap i = base P (turn i) := by fin_cases i <;> rfl

private theorem single_turn {a : A} (fr : D.Fresh (adjoin a (base P))) :
    D.Fresh (adjoin a (base P.swap)) := by
  apply transform fr (Equiv.optionCongr turn)
  rintro (_|i)
  · rfl
  exact turned P i

def Slot.flip : Slot → Slot
  | .hk => .hk
  | .hf => .ck
  | .hfk => .chk
  | .ck => .hf
  | .chk => .hfk

def Mark.flip : Mark → Mark
  | .hk => .hk
  | .hf => .ck
  | .hfk => .chk
  | .ck => .hf
  | .chk => .hfk
  | .cfk => .chf
  | .chf => .cfk
  | .chfk => .chfk

def Layout.flip : Layout → Layout
  | .independent => .independent
  | .marked m => .marked m.flip
  | .one a b => .one a.flip b

theorem X_swap (P : ResidualPair D (row q)) (a : Slot) : X P a = X P.swap a.flip := by
  cases a <;> simp only [X,Slot.flip,Slot.eval,ResidualPair.swap] <;> ac_rfl

theorem M_swap (P : ResidualPair D (row q)) (m : Mark) : M P m = M P.swap m.flip := by
  cases m <;> simp only [M,Mark.flip,Mark.eval,ResidualPair.swap] <;> ac_rfl

theorem Fits.swap (h : Fits P l) : Fits P.swap l.flip := by
  cases l
  · change D.Fresh (adjoin (D.value q.i q.b) (adjoin (D.mark q.i) (base P.swap)))
    change D.Fresh (adjoin (D.value q.i q.b) (adjoin (D.mark q.i) (base P))) at h
    apply transform h (Equiv.optionCongr (Equiv.optionCongr turn))
    rintro (_|(_|i))
    · rfl
    · rfl
    exact turned P i
  · rename_i m
    obtain ⟨fr,eq⟩ := h
    exact ⟨single_turn fr,eq.trans (M_swap P m)⟩
  rename_i a b
  obtain ⟨fr,eq⟩ := h
  exact ⟨single_turn fr,eq.trans (X_swap P a)⟩

theorem Layout.style_flip (l : Layout) : l.flip.style = l.style := by
  cases l with
  | independent => rfl
  | marked m => cases m <;> rfl
  | one a b => cases a <;> cases b <;> rfl

end Reservations.Selection.System.Transfer.LowerPanel
#print axioms Reservations.Selection.System.Transfer.LowerPanel.Fits.swap
