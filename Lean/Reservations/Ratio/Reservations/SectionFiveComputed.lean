import Reservations.UltraJobs.Complete
import Reservations.UltraResume

/-! ## Discharging the finite nonmixed endpoint checks of §5.4 -/
namespace Reservations.Manuscript
open Exterior Exterior.CertKernel
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
set_option exponentiation.threshold 20000

private theorem first {α : Type} {P : α → Prop} {a : α} {l : List α}
    (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact hl x hx

theorem all_mixed_rows : MixedRows := by
  have full : ∀ a ∈ frozen, Ultra.AllRows a.2 := by
    unfold frozen
    refine first Ultra.whole00 ?_
    refine first Ultra.whole01 ?_
    refine first Ultra.whole02 ?_
    refine first Ultra.whole03 ?_
    refine first Ultra.whole04 ?_
    refine first Ultra.whole05 ?_
    refine first Ultra.whole06 ?_
    refine first Ultra.whole07 ?_
    refine first Ultra.whole08 ?_
    refine first Ultra.whole09 ?_
    refine first Ultra.whole10 ?_
    refine first Ultra.whole11 ?_
    refine first Ultra.whole12 ?_
    refine first Ultra.whole13 ?_
    refine first Ultra.whole14 ?_
    refine first Ultra.whole15 ?_
    refine first Ultra.whole16 ?_
    refine first Ultra.whole17 ?_
    refine first Ultra.whole18 ?_
    refine first Ultra.whole19 ?_
    refine first Ultra.whole20 ?_
    simp
  intro a ha s
  obtain ⟨T,ht,hs⟩ := full a ha
  exact MixedSegment.mixed ht hs s (Nat.zero_le _) s.isLt

theorem remaining_mixed_complete : RemainingMixed := RemainingMixed.of_rows all_mixed_rows

theorem nonmixed_endpoints : PanelChart.Endpoints := Ultra.all_checked frozen_floors

end Reservations.Manuscript
#print axioms Reservations.Manuscript.remaining_mixed_complete
#print axioms Reservations.Manuscript.nonmixed_endpoints
