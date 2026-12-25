import Reservations.IsoTodayDouble
import Reservations.IsoTodayPick
import Reservations.IsoTodayRoom
import Reservations.PrimaryLocalResidual
/-!
# §13, running both flows without the separate owner hypotheses
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical TwoFlows
open Cover.CycleTree (Represents)
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {Z : D.Family} {q : D.SinglePair j}
    (reg : D.Regular) (hh : D.Distinct) {raw : J → ℕ}
    [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ)
include reg hh hg

theorem owner_pass (p : PrimaryRecords Z raw)
    (sel : ∀ j (q : D.SinglePair j), Z j = .single q → Pick Z q (raw j))
    (pay : ∀ j (q : D.SinglePair j), Z j = .single q → paid Z q (raw j)) :
    owners Z raw := by
  intro j q hz hp _
  have pn : primaryCount Z j ≤ firstCount q (raw j) := by
    rw [←local_single raw q hz]
    exact p.primary_le reg hh q hz hp
  have pick := sel j q hz
  by_cases rep : D.Represented (row q)
  swap
  · exact ordinary_pass (no_row_pass q rep) pn
  by_cases tw : twice D (row q)
  swap
  · apply ordinary_pass _ pn
    apply one_pass q rep tw pick
    rcases lt_trichotomy (D.height (D.mark q.k)) (D.ht q.i) with lt|eq|lt
    · exact one_paired reg hh q hz rep tw lt
    · exact OneHigh.single_high reg hh tw hz rep eq
    apply OneLow.unique_discount reg hh tw hz rep lt
    rintro no _ _ ⟨B,h⟩ _ _
    exact once reg hh hz hp hg lt no ⟨B.u,B.t,B.a,B.b,B.lt,B.eq⟩ h
  rcases lt_trichotomy (D.height (D.mark q.k)) (D.ht q.i) with lt|eq|lt
  · obtain ⟨M,b,e⟩ := high_paired q reg hh lt rep
    exact (Third.single_at reg hh q lt e tw).elim
  · exact high_double reg hh hz hp hg tw eq (pick.high tw eq) (pay j q hz)
  apply ordinary_pass _ pn
  by_cases pair : paired q
  · exact paired_low_pass reg hh hz tw lt pair pick
  exact low_unpaired q tw lt pair (pick.low tw lt pair).grid

theorem route_without_owners (ex : TopExclusion D)
    (p : PrimaryRecords Z raw)
    (sel : ∀ j (q : D.SinglePair j), Z j = .single q → Pick Z q (raw j))
    (pay : ∀ j (q : D.SinglePair j), Z j = .single q → paid Z q (raw j))
    (facts : FixedShares.PathFacts Z) (zero : ZeroData.LocalTests Z)
    {c : PathHall.Room J} (room : Available Z raw c) (paths : FixedShares.Words Z c) :
    ∃ M : StateTable Z, Solvency M raw := by
  obtain ⟨T,c,r,e,s⟩ := ZeroData.from_checks reg hh hg ex (zero.checks reg hh)
  exact flexible reg hh ex T c (T.geometric reg hh hg ex r e s)
    (fun _ q hz hp => p.primary_le reg hh q hz hp)
    (owner_pass reg hh hg p sel pay) room (FixedShares.words_fit facts paths)

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.route_without_owners
