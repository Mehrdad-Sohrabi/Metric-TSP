import Reservations.PortCompleteEdge
/-!
# §13. The remaining physical tests after choosing a row for each owner

The joint comparison is required only at ordinary pairs and complete
pairs for which the Q owner is in category 0 or 5. Its two sides are
the actual remaining demand and the score of the two selected ports.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical SharedBits DonorTickets PartnerCharge
open Cover.CycleTree (Represents)
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  [Fintype J] {j k i : J} {b : Bool} {Z : D.Family} {raw : J → ℕ}
  {p : D.SinglePair j} {q : D.SinglePair k} {M : J → Menu (A:=A)}
  (reg : D.Regular) (hh : D.Distinct)

def OpenPair (p : D.SinglePair j) (q : D.SinglePair k) (i : J) :=
  p.i ≠ q.i ∧ (q.i = i → D.ht p.i ≤ D.height (D.mark p.k)) ∧
    (p.i = i → D.ht q.i ≤ D.height (D.mark q.k))

def JointCounts (Z : D.Family) (M : J → Menu (A:=A)) : Prop :=
  ∀ {j k i b}, Adj Z j k → D.mark j = D.mark k + D.value i b →
    ∀ (p : D.SinglePair j) (q : D.SinglePair k), Z j = .single p → Z k = .single q →
      D.Represented (row p) → D.Represented (row q) → OpenPair p q i →
      ticks D (remainder Z (omitAt Z) j k i b) ≤
        (((M j).pick (D.value i b)).side.port.weight ((M k).pick (D.value i b)).side.port : ℝ)

include reg hh
theorem LocalMenus.aligned (v : LocalMenus Z raw M) :
    (v.localData reg hh).Aligned := by
  intro j k i b h e p q hp hq rp _
  exact (v.match_at reg hh h hp rp q e).2

theorem LocalMenus.other (v : LocalMenus Z raw M) (c : JointCounts Z M) :
    (v.localData reg hh).OtherCharges := by
  intro j k i b h e p q hp hq rp rq ne
  have a : (v.localData reg hh).Aligned := v.aligned reg hh
  by_cases j0 : q.i = i → D.ht p.i ≤ D.height (D.mark p.k)
  swap
  · push Not at j0
    exact ((v.localData reg hh).complete_above reg hh a h e hp hq rp rq j0.1 j0.2).1
  by_cases k0 : p.i = i → D.ht q.i ≤ D.height (D.mark q.k)
  swap
  · push Not at k0
    exact ((v.localData reg hh).complete_above reg hh a h.symm (cancel_right e).symm hq hp rq rp k0.1 k0.2).2
  have E := edge reg hh h p q e
  have u := c h e p q hp hq rp rq ⟨ne,j0,k0⟩
  change _ ≤ ((LocalMenus.picks (D:=D) M j k).side.port.weight (LocalMenus.picks (D:=D) M k j).side.port:ℝ)
  rwa [LocalMenus.picks,LocalMenus.picks,E.label,E.flip.label]

theorem LocalMenus.words [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
    (pre : PrimaryRecords Z raw)
    (sel : ∀ j (p : D.SinglePair j), Z j = .single p → Pick Z p (raw j))
    (v : LocalMenus Z (changeAt Z raw) M) (c : JointCounts Z M) :
    Words Z (enlarged Z (Isolated.revise Z raw)) :=
  LocalData.transfer reg hh hg pre sel (v.localData reg hh) (v.aligned reg hh) (v.other reg hh c)

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.LocalMenus.words
