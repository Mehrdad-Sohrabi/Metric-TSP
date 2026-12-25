import Reservations.CloudSupport
import Reservations.SiteCapacity

/-! A supplied Held–Karp array has zero entries on the diagonal.
The two members of a scheduled pair are disjoint, so positivity on
the represented coordinates alone suffices at every trial. -/

namespace Reservations.Manuscript
open TSPGap Finset RecursiveTSP Grid
variable {n : ℕ} {c x : Vec n}

theorem positive_trials_offdiag {D : Bands c x} {hx : x ∈ subtourLP n} (L : D.Schedules hx)
    (positive : ∀ e, ¬ e.IsDiag → 0 < x e) (i : Fin L.m) : 0 < (L.trial i).x := by
  change 0 < pairSum x (L.U i) (L.V i)
  have h : Disjoint (L.U i) (L.V i) := L.UV_disjoint i
  refine sum_pos (fun u hu => sum_pos (fun v hv => positive _ ?_) (L.V_cell i).nonempty)
    (L.U_cell i).nonempty
  exact fun hd => disjoint_left.mp h ((Sym2.mk_isDiag_iff.mp hd) ▸ hu) hv

end Reservations.Manuscript
#print axioms Reservations.Manuscript.positive_trials_offdiag
