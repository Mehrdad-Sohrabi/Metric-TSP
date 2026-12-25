import Reservations.QRichOrdinary
import Reservations.QRichPrice
/-! # §13. All outstanding transfer comparisons have a double representation -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry PartnerCharge SharedBits
open Isolated (revise)
open Cover.CycleTree (Represents)
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

namespace Turning

def Different (p : D.SinglePair j) (q : D.SinglePair k) (i : J) :=
  Ordinary p q i ∧ (twice D (row p) ∨ twice D (row q))

def Opposite (p : D.SinglePair j) (q : D.SinglePair k) (i : J) :=
  q.i = i ∧ high p ∧ lowPair q ∧ twice D (row q) ∧
    D.mark q.k + D.mark q.i = D.value p.i p.b

def Both (Z : D.Family) (raw : J → ℕ) (M : J → Menu (A:=A)) (j k i : J) (b : Bool) :=
  Due Z (total Z raw) M j k i b ∧ Due Z (total Z raw) M k j i b

def Remaining (Z : D.Family) (raw : J → ℕ) (M : J → Menu (A:=A)) : Prop :=
  ∀ {j k i b}, Adj Z j k → D.mark j = D.mark k + D.value i b →
    ∀ (p : D.SinglePair j) (q : D.SinglePair k), Z j = .single p → Z k = .single q →
      D.Represented (row p) → D.Represented (row q) →
      (Different p q i ∨ Opposite p q i) → Both Z raw M j k i b

include reg hh
theorem reduce (sel : ∀ j (p : D.SinglePair j), Z j = .single p → Pick Z p (raw j))
    (w : SheetsRich Z raw M) (r : Remaining Z raw M) :
    Outstanding Z (total Z raw) M := by
  intro j k i b h e p q hp hq rp rq a
  have E := edge reg hh h p q e
  rcases a with o|⟨t,hi⟩
  · by_cases ds : twice D (row p) ∨ twice D (row q)
    · exact r h e p q hp hq rp rq (.inl ⟨o,ds⟩)
    push Not at ds
    exact ⟨(versus ..).trans (RSingle.rich_price reg hh h hp hq E w o ds.1 ds.2 rp rq),
      (versus ..).trans (RSingle.rich_price reg hh h.symm hq hp E.flip w o.flip ds.2 ds.1 rq rp)⟩
  by_cases ok : D.height (D.mark p.k) < D.ht i ∨ ¬twice D (row q)
  · exact rich_prices reg hh h e hp hq t hi ok w (sel j p hp) rp rq
  have n := not_or.mp ok
  obtain ⟨lo,v⟩ := below_if_high reg hh h e p q t hi n.1
  exact r h e p q hp hq rp rq (.inr ⟨t,hi,lo,not_not.mp n.2,v⟩)

theorem words [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
    (pre : PrimaryRecords Z raw)
    (sel : ∀ j (p : D.SinglePair j), Z j = .single p → Pick Z p (raw j))
    (w : SheetsRich Z raw M) (extra : FlexibleRows Z M)
    (r : Remaining Z raw M) :
    Words Z (enlarged Z (Isolated.revise Z raw)) := by
  refine w.flow reg hh hg (RSingle.rich_menus reg hh (w.book reg hh) w extra)
    (fun _ => compared ..) (joint_splits reg hh hg pre) ?_ (reduce reg hh sel w r)
  intro j k h C
  obtain ⟨p,hp,un⟩ := single_of_code (Z:=Z) h.facts.1.1
  exact RSingle.ordinary_room reg hh hp un (sel j p hp) h.actual_path (RSingle.ceiling reg hh hp) C

end Turning
end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Turning.words
