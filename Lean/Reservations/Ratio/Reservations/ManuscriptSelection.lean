import Reservations.ManuscriptCreditSupport
import Reservations.ManuscriptGains
import Reservations.ManuscriptEarly
import Reservations.ManuscriptProjection
import Reservations.PaperSlotCounts

/-!
# Interface from descending bridge data to physical diagrams
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A) [Fintype J]

/-- The 33/256 gain before allocating any positive correction counts. -/
theorem selection_base (P : D.Projection) (hh : D.Distinct) (g : D.Regular)
    {j : J} (q : D.SinglePair j) (b : Bool) : 33/256 ≤ (P.descend.scan hh).gain j b := by
  have shape := P.descend.scan_shapes hh g.complete
  rcases lt_or_ge (D.height (D.mark q.k)) (D.ht q.i) with lt|le
  · exact (P.descend.scan hh).high_base hh g shape q lt (P.descend.early hh g q lt) b
  simpa only [zero_div,add_zero] using (P.descend.scan hh).low_gain hh g shape q
    le (e := 0) (.inl (by norm_num)) b

def SelectionData : Prop :=
  ∀ hh : D.Distinct, ∃ (P : D.Projection) (Z : D.Family) (N : J → Totals)
    (v : Reimbursements Z N), CreditSupport v ∧ DonorSupport v ∧
      (P.descend.scan hh).SlotCounts Z N

theorem SelectionData.trials (h : D.SelectionData) (hh : D.Distinct) (g : D.Regular)
    (rest : D.ChildRestriction) :
    ∃ (Ω : Type) (_ : Fintype Ω) (scan : D.SelectiveScan Ω),
      scan.Shapes ∧ ∃ (Z : D.Family) (N : J → Totals),
        Nonempty (SelectiveScan.Panels Z N) ∧ scan.SingleCounts Z N := by
  obtain ⟨P,Z,N,v,cover,support,pair⟩ := h hh
  let b := Transfers.of_credit v g hh rest cover support
  let δ := P.descend
  have shape := δ.scan_shapes hh g.complete
  exact ⟨TrialWords J,inferInstance,δ.scan hh,shape,Z,N,⟨b.panels g hh rest⟩,
    (δ.scan hh).slot_counts hh g shape (fun _ q _ lt => δ.early hh g q lt) pair⟩
end Reservations.Selection.System
