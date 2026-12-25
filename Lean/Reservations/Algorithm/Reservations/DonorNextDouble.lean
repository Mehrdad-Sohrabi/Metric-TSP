import Reservations.DonorNextOptions

/-! # §13. Decoding both representations in a double residual -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)


structure DoubleSheet where
  record : Score.Record
  upper : Score.Pick
  lower : Score.Pick
  upper' : Score.Pick
  lower' : Score.Pick
  full : Score.Pick

namespace DoubleSheet
variable {r : DoubleSheet} {B : ResidualPair D (row p)}

def choice (r : DoubleSheet) (B : ResidualPair D (row p)) (e : Entry p) :=
  if e.i = e.t then r.full
  else if D.ht e.t < D.ht e.i then
    if e.b = B.d then r.upper else r.upper'
  else if e.d = B.d then r.lower else r.lower'

def plan (r : DoubleSheet) (B : ResidualPair D (row p)) : Plan p :=
   ⟨r.record,r.choice B⟩

structure Positions (r : DoubleSheet) : Prop where
  first : r.upper ∈ r.record.ports ∧ r.lower ∈ r.record.ports
  second : r.upper' ∈ r.record.ports ∧ r.lower' ∈ r.record.ports
  complete : r.full ∈ r.record.ports
  groups : r.upper.group = 0 ∧ r.lower.group = 0 ∧ r.upper'.group = 2 ∧
    r.lower'.group = 2 ∧ r.full.group = 1

structure Labels (p : D.SinglePair j) (B : ResidualPair D (row p)) (r : DoubleSheet) : Prop where
  upper : Matches p B.k B.t r.upper.side.port
  lower : Matches p B.t B.k r.lower.side.port
  upper' : Matches p B.k B.z r.upper'.side.port
  lower' : Matches p B.z B.k r.lower'.side.port
  full : ∀ y, Matches p y y r.full.side.port

def Placed (B : ResidualPair D (row p)) (e : Entry p) (g : ℕ) : Prop :=
  (g = 1 ∧ e.i = e.t) ∨
  (g = 0 ∧ (e.slot = D.value B.k B.d ∨ e.slot = D.value B.t B.e)) ∨
  (g = 2 ∧ (e.slot = D.value B.k (!B.d) ∨ e.slot = D.value B.z B.f))

theorem splitPair (hh : D.Distinct) (B : ResidualPair D (row p)) {u t : J} {a b : Bool}
    (lt : D.ht t < D.ht u) (h : row p = D.value u a + D.value t b) :
    u = B.k ∧ ((a = B.d ∧ t = B.t ∧ b = B.e) ∨
               (a = !B.d ∧ t = B.z ∧ b = B.f)) := by
  have e := D.inj (D.unique_top (D.repr_top _ _ lt h) B.top)
  refine ⟨e,?_⟩
  rw [e] at h
  by_cases same : a = B.d
  · rw [same] at h
    exact .inl ⟨same,value_inj hh (add_left_cancel (h.symm.trans B.left))⟩
  have diff := bool_neP same
  rw [diff] at h
  exact .inr ⟨diff,value_inj hh (add_left_cancel (h.symm.trans B.right))⟩

theorem decode (hh : D.Distinct) (pos : Positions r) (a : Labels p B r) (e : Entry p) :
    r.choice B e ∈ r.record.ports ∧ Matches p e.i e.t (r.choice B e).side.port ∧
      Placed B e (r.choice B e).group := by
  by_cases c : e.i = e.t
  · rw [choice,ite_eq_left c,c]
    exact ⟨pos.complete,a.full _,.inl ⟨pos.groups.2.2.2.2,c⟩⟩
  rcases lt_or_gt_of_ne (show D.ht e.t ≠ D.ht e.i from fun h => c (D.inj h.symm)) with lt|gt
  · rw [choice,ite_eq_right c,ite_eq_left lt]
    obtain ⟨u,⟨bit,t,_⟩|⟨bit,t,_⟩⟩ := splitPair hh B lt (e.sum.trans (add_comm _ _))
    · rw [ite_eq_left bit,u,t]
      exact ⟨pos.first.1,a.upper,.inr (.inl ⟨pos.groups.1,.inl (by rw [Entry.slot,u,bit])⟩)⟩
    have off : e.b ≠ B.d := by rw [bit];cases B.d <;> decide
    rw [ite_eq_right off,u,t]
    exact ⟨pos.second.1,a.upper',.inr (.inr ⟨pos.groups.2.2.1,.inl (by rw [Entry.slot,u,bit])⟩)⟩
  rw [choice,ite_eq_right c,ite_eq_right gt.not_gt]
  obtain ⟨u,⟨bit,t,d⟩|⟨bit,t,d⟩⟩ := splitPair hh B gt e.sum
  · rw [ite_eq_left bit,u,t]
    exact ⟨pos.first.2,a.lower,.inr (.inl ⟨pos.groups.2.1,.inr (by rw [Entry.slot,t,d])⟩)⟩
  have off : e.d ≠ B.d := by rw [bit];cases B.d <;> decide
  rw [ite_eq_right off,u,t]
  exact ⟨pos.second.2,a.lower',.inr (.inr ⟨pos.groups.2.2.2.1,.inr (by rw [Entry.slot,t,d])⟩)⟩

theorem paired_slots {x y z w : A} (h : row p = z + w)
    (a : x = z ∨ x = w) (b : y = z ∨ y = w) : x = y ∨ row p = x + y := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first | exact .inl rfl | exact .inr h |
    exact .inr (h.trans (add_comm _ _))

theorem turn (hh : D.Distinct) (tw : twice D (row p)) {e f : Entry p} {g : ℕ}
    (x : Placed B e g) (y : Placed B f g) :
    e.slot = f.slot ∨ (row p = e.slot + f.slot ∧ multiple p) := by
  rcases x with ⟨a,t⟩|⟨a,t⟩|⟨a,t⟩ <;> rcases y with ⟨d,w⟩|⟨d,w⟩|⟨d,w⟩ <;>
    try solve | omega
  · exact e.together f hh tw.repr t w
  · exact (paired_slots B.left t w).imp_right (fun h => ⟨h,.inl tw⟩)
  exact (paired_slots B.right t w).imp_right (fun h => ⟨h,.inl tw⟩)

theorem valid (hh : D.Distinct) (tw : twice D (row p)) (pos : Positions r) (a : Labels p B r)
    (member : r.record ∈ Score.actual.rows (EmptyRow.col p)) {n : ℕ} (bill : Affordable p n r.record) :
    Valid p n (r.plan B) := by
  refine ⟨member,bill,fun e => (decode hh pos a e).1,fun e => (decode hh pos a e).2.1,?_⟩
  intro e f h
  have x := (decode hh pos a e).2.2
  have y := (decode hh pos a f).2.2
  change (r.choice B e).group = (r.choice B f).group at h
  rw [h] at x
  exact turn hh tw x y

end DoubleSheet

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.DoubleSheet.valid
