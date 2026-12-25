import Reservations.DonorAdvanceWitness

/-! # §13. An unpaired lower row cannot have both slots in the two residual planes

Within the lower span a slot equals either H + K, H plus a slot
of the second plane, or K plus a slot of the first. Two noncentral
forms with different leading marks force incompatible heights. With
the same leading mark the two slots would have a repeated mark.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.LowerPanel
open Finset Parity Classical LocalBits UpperPanel FixedShares DonorTickets SharedBits
set_option maxHeartbeats 3400000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j}
    (P : ResidualPair D (row q)) (hh : D.Distinct)
    (lt : D.ht q.i < D.ht P.k) (no : ¬ paired q)

private theorem forms (b : Bool) (a : Slot) (e : D.value q.i b = X P a) :
    D.value q.i b = D.mark P.t + D.mark P.z ∨
    (∃ d, D.value q.i b = D.mark P.t + D.value P.z d) ∨
    (∃ d, D.value q.i b = D.mark P.z + D.value P.t d) := by
  cases a
  · exact .inl e
  · exact .inr (.inl ⟨P.f,e⟩)
  · exact .inr (.inl ⟨!P.f,by rw [←D.mark_partner]; exact e⟩)
  · exact .inr (.inr ⟨P.e,e.trans (add_comm ..)⟩)
  exact .inr (.inr ⟨!P.e,by rw [←D.mark_partner]; exact e.trans (add_comm ..)⟩)

include hh in
private theorem central {a c d : J} {b e : Bool}
    (l : D.value a b = D.mark c + D.mark d)
    (r : D.value a (!b) = D.mark c + D.value d e) : False := by
  have u := D.partner a b
  rw [l,r,add_add_add_comm,double_zero,zero_add,add_comm,D.mark_partner] at u
  exact hh.sep _ _ _ u.symm

include hh in
private theorem common {a c d : J} {b e f : Bool} (ne : d ≠ a)
    (l : D.value a b = D.mark c + D.value d e)
    (r : D.value a (!b) = D.mark c + D.value d f) : False := by
  by_cases eq : e = f
  · subst e
    exact (show ∀ b : Bool, b ≠ !b by decide) b (D.slot_unique hh (l.trans r.symm)).2
  have h : f = !e := by cases e <;> cases f <;> simp_all
  have u := D.partner a b
  rw [l,r,h,add_add_add_comm,double_zero,zero_add,D.partner] at u
  exact ne (hh.inj u)

private theorem conflict {a c d : J} {b b' e f : Bool} (n : d ≠ a) (m : c ≠ a)
    (l : D.value a b = D.mark c + D.value d e)
    (r : D.value a b' = D.mark d + D.value c f) : False := by
  exact (both_below n.symm (cancel_right l).symm).2.asymm
    (both_below m.symm (cancel_right r).symm).2

include hh lt no
theorem unaligned (a t : Slot)
    (e : D.value q.i q.b = X P a) (u : D.value q.i (!q.b) = X P t) : False := by
  have m := (fstLow P lt no).distinct hh
  have n := (sndLow P lt no).distinct hh
  rcases forms P _ _ e with h|⟨d,h⟩|⟨d,h⟩ <;>
    rcases forms P _ _ u with v|⟨g,v⟩|⟨g,v⟩
  · exact (show ∀ b : Bool, b ≠ !b by decide) q.b (D.slot_unique hh (h.trans v.symm)).2
  · exact central hh h v
  · exact central hh (h.trans (add_comm ..)) v
  · exact central hh v (by rw [Bool.not_not]; exact h)
  · exact common hh n h v
  · exact conflict n m h v
  · exact central hh (v.trans (add_comm ..)) (by rw [Bool.not_not]; exact h)
  · exact conflict m n h v
  exact common hh m h v

inductive Layout
  | independent
  | marked (m : Mark)
  | one (a : Slot) (other : Bool)
  deriving DecidableEq

def Fits : Layout → Prop
  | .independent => D.Fresh (adjoin (D.value q.i q.b) (adjoin (D.mark q.i) (base P)))
  | .marked m => D.Fresh (adjoin (D.value q.i q.b) (base P)) ∧ D.mark q.i = M P m
  | .one a other => D.Fresh (adjoin (D.mark q.i) (base P)) ∧
      D.value q.i (if other then !q.b else q.b) = X P a

theorem layouts : ∃ l, Fits P l := by
  rcases span_or_fresh (fresh_base P hh) (D.mark_below q.i) with ⟨w,e⟩|fr
  · rcases span_or_fresh (fresh_base P hh) (D.value_below q.i q.b) with ⟨v,h⟩|fx
    · have h' : D.value q.i (!q.b) = combination (base P) (v + w) := by
        rw [map_add,←e,←h,D.mark_partner]
      obtain ⟨a,eq⟩ := slot_span P hh lt no _ v h
      obtain ⟨b,eq'⟩ := slot_span P hh lt no _ _ h'
      exact (unaligned P hh lt no a b eq eq').elim
    obtain ⟨m,eq⟩ := mark_span P hh lt no _ e
    exact ⟨.marked m,fx,eq⟩
  rcases span_or_fresh fr (D.value_below q.i q.b) with ⟨w,e⟩|bothFresh
  swap
  · exact ⟨.independent,bothFresh⟩
  change D.value q.i q.b = ∑ i, w i • adjoin (D.mark q.i) (base P) i at e
  rw [Fintype.sum_option] at e
  change D.value q.i q.b = w none • D.mark q.i + combination (base P) (w ∘ some) at e
  rcases binary (w none) with bit|bit
  · rw [bit,zero_smul,zero_add] at e
    obtain ⟨a,eq⟩ := slot_span P hh lt no _ _ e
    exact ⟨.one a false,fr,eq⟩
  rw [bit,one_smul] at e
  have e' := cancel_left e
  rw [D.mark_partner] at e'
  obtain ⟨a,eq⟩ := slot_span P hh lt no _ _ e'
  exact ⟨.one a true,fr,eq⟩

end Reservations.Selection.System.Transfer.LowerPanel
#print axioms Reservations.Selection.System.Transfer.LowerPanel.layouts
