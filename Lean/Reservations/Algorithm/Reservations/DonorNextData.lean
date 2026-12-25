import Reservations.DonorNextPrice

/-! # §13. From one-sided tables to actual donor records -/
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


/-- A one-owner record. Both its slot classifier and its table lookup are
independent of the choice of record made at the other end of a link. -/
structure Menu where
  record : Score.Record
  pick : A → Score.Pick

structure Realizes (p : D.SinglePair j) (n : ℕ) (m : Menu (A:=A)) : Prop where
  listed : m.record ∈ Score.actual.rows (EmptyRow.col p)
  price : Affordable p n m.record
  port : ∀ {i t : J} {b d : Bool}, row p = D.value t d + D.value i b →
    (∃ y, D.mark j = D.mark y + D.value i b) →
    m.pick (D.value i b) ∈ m.record.ports ∧
    Matches p i t (m.pick (D.value i b)).side.port
  group : ∀ {i t i' t' : J} {b d b' d' : Bool},
    row p = D.value t d + D.value i b → row p = D.value t' d' + D.value i' b' →
    (∃ y, D.mark j = D.mark y + D.value i b) →
    (∃ y, D.mark j = D.mark y + D.value i' b') →
    (m.pick (D.value i b)).group = (m.pick (D.value i' b')).group →
    D.value i b = D.value i' b' ∨ (row p = D.value i b + D.value i' b' ∧ multiple p)

/-- The vertex certificates alone. The remaining event estimates can use
the chosen positions, without proving any of the compatibility tests again. -/
def LocalMenus (Z : D.Family) (raw : J → ℕ) (M : J → Menu (A:=A)) : Prop :=
  ∀ {j k : J}, Adj Z j k → ∀ (p : D.SinglePair j), Z j = .single p →
    D.Represented (row p) → Realizes p (firstCount p (Isolated.revise Z raw j)) (M j)

namespace LocalMenus
variable {M : J → Menu (A:=A)} (v : LocalMenus Z raw M)

def picks (M : J → Menu (A:=A)) (j k : J) : Score.Pick :=
  (M j).pick (singletonRow D j k)

include v reg hh

theorem match_at (ad : Adj Z j k) (hp : Z j = .single p) (rep : D.Represented (row p))
    (q : D.SinglePair k) (s : D.mark j = D.mark k + D.value i b) :
    picks (D:=D) M j k ∈ (M j).record.ports ∧ Matches p i q.i (picks (D:=D) M j k).side.port := by
  have a := edge reg hh ad p q s
  rw [picks,a.label]
  exact (v ad p hp rep).port a.left ⟨k,s⟩

theorem used (ad : Adj Z j k) (yes : marked Z j) :
    picks (D:=D) M j k ∈ (M j).record.ports := by
  obtain ⟨p,hp,rep⟩ := yes
  obtain ⟨q,_⟩ := ad.symm.is_single
  obtain ⟨i,b,s⟩ := linked_repr ad.link
  exact (match_at reg hh v ad hp rep q s).1

theorem actual (ad : Adj Z j k) (hp : Z j = .single p) (rep : D.Represented (row p))
    (e : singletonRow D j k = D.value p.i (!p.b)) :
    (picks (D:=D) M j k).side.port.role = .P ∧
    (picks (D:=D) M j k).side.port.represented = decide (D.Represented (D.mark p.i)) := by
  obtain ⟨q,_⟩ := ad.symm.is_single
  obtain ⟨i,b,s⟩ := linked_repr ad.link
  have a := edge reg hh ad p q s
  have u := (value_inj hh (e.symm.trans a.label)).1
  exact (match_at reg hh v ad hp rep q s).2.atP u (a.p_exclusive hh u)

theorem matched (ad : Adj Z j k) (left : marked Z j) (right : marked Z k) :
    ((picks (D:=D) M j k).side.port.compatible (picks (D:=D) M k j).side.port) = true := by
  obtain ⟨p,hp,rep⟩ := left
  obtain ⟨q,hq,peer⟩ := right
  obtain ⟨i,b,s⟩ := linked_repr ad.link
  have a := edge reg hh ad p q s
  exact a.compatible (match_at reg hh v ad hp rep q s).2
    (match_at reg hh v ad.symm hq peer p a.flip.slot).2 reg hh rep peer

theorem paid (ad : Adj Z j k) (hp : Z j = .single p) (rep : D.Represented (row p))
    (w : ℕ) (hw : Score.validWeight w) :
    residualPrice p (firstCount p (Isolated.revise Z raw j)) w +
      w * ((if marked Z k then Port.credit (column Z j) (picks (D:=D) M j k).side.port
        (picks (D:=D) M k j).side.port else 0):ℝ) ≤ ((M j).record.cost.atWeight w:ℝ) := by
  split
  next yes =>
    apply (v ad p hp rep).price.price hw
    obtain ⟨q,hq,peer⟩ := yes
    obtain ⟨i,b,s⟩ := linked_repr ad.link
    have a := edge reg hh ad p q s
    exact a.paid hh hp peer (match_at reg hh v ad hp rep q s).2
      (match_at reg hh v ad.symm hq peer p a.flip.slot).2 _
  have z := (v ad p hp rep).price.price hw (c:=0) (by rw [Nat.cast_zero,add_zero]; exact basic _ _)
  simpa using z

def localData (reg : D.Regular) (hh : D.Distinct) (v : LocalMenus Z raw M) :
    LocalData Z raw where
  recd j := (M j).record
  pos := picks (D:=D) M
  listed := by
    intro j k ad yes
    obtain ⟨p,hp,rep⟩ := yes
    rw [column,hp]
    exact (v ad p hp rep).listed
  used := used reg hh v
  group := by
    intro j k l ad bd p hp rep
    obtain ⟨q,_⟩ := ad.symm.is_single
    obtain ⟨r,_⟩ := bd.symm.is_single
    obtain ⟨i,b,s⟩ := linked_repr ad.link
    obtain ⟨u,d,t⟩ := linked_repr bd.link
    have a := edge reg hh ad p q s
    have f := edge reg hh bd p r t
    rw [picks,picks,a.label,f.label]
    exact (v ad p hp rep).group a.left f.left ⟨k,s⟩ ⟨l,t⟩
  actualP := fun h _ hp rep => actual reg hh v h hp rep
  compatible := matched reg hh v
  price := fun h _ hp rep => paid reg hh v h hp rep

end LocalMenus

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.LocalMenus.localData
