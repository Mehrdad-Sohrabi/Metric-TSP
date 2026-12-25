import Reservations.QSingleUse

/-! # §13. Sufficiency of the remaining Q and R incidence comparisons -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical SharedBits DonorTickets PartnerCharge
open Cover.CycleTree (Represents)
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  [Fintype J] {Z : D.Family} {raw : J → ℕ} {M : J → Menu (A:=A)}
  (reg : D.Regular) (hh : D.Distinct)

def LaterQ {j : J} (p : D.SinglePair j) := high p ∨ (low p ∧ twice D (row p))

def OpenRates (Z : D.Family) (M : J → Menu (A:=A)) : Prop :=
  ∀ {j k i b}, Adj Z j k → D.mark j = D.mark k + D.value i b →
    ∀ (p : D.SinglePair j) (q : D.SinglePair k), Z j = .single p → Z k = .single q →
      D.Represented (row p) → D.Represented (row q) →
      (Ordinary p q i ∨ (q.i = i ∧ LaterQ p)) →
        priced Z M j k i b ∧ priced Z M k j i b

include reg hh
theorem LocalMenus.measured (v : LocalMenus Z raw M) (a : RateSingles Z M) (c : OpenRates Z M) :
    JointCounts Z M := by
  have pair {j k i b} (h : Adj Z j k) (e : D.mark j = D.mark k + D.value i b)
      (p : D.SinglePair j) (q : D.SinglePair k) (hp : Z j = .single p) (hq : Z k = .single q)
      (rp : D.Represented (row p)) (rq : D.Represented (row q)) (t : q.i = i)
      (le : D.ht p.i ≤ D.height (D.mark p.k)) :
      priced Z M j k i b ∧ priced Z M k j i b := by
    rcases le.eq_or_lt with eq|lo
    · exact c h e p q hp hq rp rq (.inr ⟨t,.inl eq.symm⟩)
    by_cases tw : twice D (row p)
    · exact c h e p q hp hq rp rq (.inr ⟨t,.inr ⟨lo,tw⟩⟩)
    exact v.low_single reg hh h e hp hq rp rq t lo tw a
  intro j k i b h e p q hp hq rp rq o
  by_cases t : q.i = i
  · exact (pair h e p q hp hq rp rq t (o.2.1 t)).1
  by_cases u : p.i = i
  · exact (pair h.symm (cancel_right e).symm q p hq hp rq rp u (o.2.2 u)).2
  exact (c h e p q hp hq rp rq (.inl ⟨u,t,o.1⟩)).1

def Resolved (Z : D.Family) (raw : J → ℕ) :=
  ∃ M, LocalMenus Z (changeAt Z raw) M ∧ RateSingles Z M ∧ OpenRates Z M

theorem Resolved.words [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
    (pre : PrimaryRecords Z raw)
    (sel : ∀ j (p : D.SinglePair j), Z j = .single p → Pick Z p (raw j)) (r : Resolved Z raw) :
    Words Z (enlarged Z (Isolated.revise Z raw)) := by
  obtain ⟨M,v,a,c⟩ := r
  exact v.words reg hh hg pre sel (v.measured reg hh a c)

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Resolved.words
