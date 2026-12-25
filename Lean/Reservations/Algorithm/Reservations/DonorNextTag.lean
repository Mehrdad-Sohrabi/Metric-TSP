import Reservations.DonorNextTie

/-! # §13. Local data attached to an incidence -/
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


/-- Index i is the singleton, t is the slot paired with it in r. -/
def role (p : D.SinglePair j) (i t : J) : Role :=
  if t = i then .Q else if p.i = i then .P else if p.i = t then .D else .R

def offset (p : D.SinglePair j) : ℕ :=
  if D.ht p.i ≤ D.height (D.mark p.k) then
    if D.Represented (D.mark p.i) then 130
    else if high p ∧ D.Represented (D.mark p.k) ∧ shortUpper p then 52 else 0
  else if D.Represented (D.mark p.i) then 52 else 0

/-- The local decoding requirements. They only inspect a single endpoint and
a pair summing to its residual. They do not assert compatibility or prices. -/
structure Matches (p : D.SinglePair j) (i t : J) (v : Port) : Prop where
  label : v.role = role p i t
  flag : v.represented = (if t = i then true else if p.i = i then decide (D.Represented (D.mark p.i)) else false)
  highDouble : v.highDouble = true → high p
  cat : v.cat = category p
  reps : v.reps = (if twice D (row p) then 2 else 1)
  off : v.offset = offset p
  lowBit : t ≠ i → v.lower = decide (D.ht i < D.ht t)
  coin : category p = 0 → ¬twice D (row p) → v.coincidence = decide (coincidence p)
  alpha : category p = 2 → v.alpha = (if partners p then 160 else 208)

variable {v u : Port}

theorem Matches.positive (a : Matches p i k v) : 0 < v.reps := by
  rw [a.reps]
  split <;> decide

theorem Matches.twice_of_two (a : Matches p i k v) (e : v.reps = 2) :
    twice D (row p) := by
  rw [a.reps] at e
  split at e <;> first | assumption | contradiction

theorem Matches.atP (a : Matches p i k v) (e : p.i = i) (ne : k ≠ i) :
    v.role = .P ∧ v.represented = decide (D.Represented (D.mark p.i)) := by
  rw [a.label,a.flag]
  simp [role,ne,e]

theorem Matches.p_eq (a : Matches p i k v) (h : v.role = .P) : p.i = i := by
  rw [a.label,role] at h
  split_ifs at h; assumption

theorem Matches.atQ (a : Matches p i k v) (e : k = i) : v.role = .Q ∧ v.represented = true := by
  rw [a.label,a.flag]
  simp [role,e]

theorem Matches.d (a : Matches p i k v) (e : p.i = k) (ne : k ≠ i) :
    v.role = .D ∧ v.represented = false := by
  rw [a.label,a.flag]
  simp [role,e,ne]

theorem Matches.r (a : Matches p i q.i v) (o : Ordinary p q i) :
    v.role = .R ∧ v.represented = false := by
  rw [a.label,a.flag]
  simp [role,o.left,o.right,o.apart]

namespace Edge
variable (a : Edge p q i b) (h : Matches p i q.i v) (g : Matches q i p.i u)
include a h g

theorem priority (reg : D.Regular) (hh : D.Distinct) : (! (v.highDouble && u.highDouble)) = true := by
  by_cases hi : v.highDouble = true
  · have hx : u.highDouble ≠ true := fun e => a.not_both reg hh (h.highDouble hi) (g.highDouble e)
    simp [hx]
  simp [hi]

theorem d_off (reg : D.Regular) (hh : D.Distinct) (same : p.i = q.i) :
    v.offset = u.offset := by
  have no : ¬high p := fun hp => a.not_both reg hh hp (by simpa [high,a.same,same] using hp)
  have ng : ¬high q := fun hq => no (by simpa [high,a.same,same] using hq)
  rw [h.off,g.off]
  simp [offset,no,ng,a.same,same]

theorem d_cat (same : p.i = q.i) (hp : D.Represented (row p)) (hq : D.Represented (row q)) :
    v.cat = u.cat := by
  rw [h.cat,g.cat]
  simp only [category,hp,hq,↓reduceIte,a.same,same]

theorem r_test (reg : D.Regular) (hh : D.Distinct) (o : Ordinary p q i)
    (hp : D.Represented (row p)) (hq : D.Represented (row q)) : v.oneR u = true := by
  have tag : v.cat = 0 → v.lower = (u.cat == 5) := by
    rw [h.cat,g.cat,h.lowBit o.right]
    intro lo
    have cond := a.regular_flip reg hh o ((cat_zero hp).mp lo)
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,beq_iff_eq,cond,cat_five hq])
  have tick : v.reps = 2 → v.lower = true → u.offset = 130 := by
    rw [h.lowBit o.right,decide_eq_true_eq]
    intro tw lt
    obtain ⟨le,rep⟩ := a.regular_offset reg hh o lt (h.twice_of_two tw)
    rw [g.off,offset,ite_eq_left le,ite_eq_left rep]
  have charge : u.cat = 5 → v.reps = 2 → u.offset = 130 := by
    intro x tw
    rw [g.cat,cat_five hq] at x
    exact tick tw ((h.lowBit o.right).trans (decide_eq_true (a.flip.high_other_lower reg hh x o.left).2))
  simp only [Port.oneR,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,Bool.not_eq_true']
  exact ⟨⟨or_iff_not_imp_left.mpr (fun n => tag (not_not.mp n)),
    or_iff_not_imp_left.mpr (fun n => tick (not_not.mp (fun t => n (.inl t)))
      (Bool.eq_true_of_not_eq_false (fun t => n (.inr t))))⟩,
      or_iff_not_imp_left.mpr (fun n => charge (not_not.mp (fun t => n (.inl t)))
        (not_not.mp (fun t => n (.inr t))))⟩

end Edge

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Edge.r_test
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Edge.d_off
