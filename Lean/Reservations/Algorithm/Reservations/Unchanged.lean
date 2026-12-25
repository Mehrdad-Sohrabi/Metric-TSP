import Reservations.CapTours
import Reservations.RegionMap

/-! # Unchanged components across grid intervals

A component survives unchanged at price t if its formation price times
μ is strictly below t and its parent price is at least t. Even a cell
formed at zero is treated by this test.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Grid Column
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    (P : Schedules d hx) {T : Labels n} {t : ℝ} {U : Piece n}

def unchanged (d : Bands c x) (hc : IsMetric c) (t : ℝ) :=
  (members c).filter fun U => (mu:ℝ)*birth hc d.u U < t ∧ t ≤ arrival hc d.u U

theorem persistent (hc : IsMetric c) (ht : 0 < t) (hu : U ∈ unchanged d hc t) :
    U ∈ (P.clear t).image compVerts := by
  obtain ⟨hm,hb,ha⟩ := mem_filter.mp hu
  have ha' := ht.trans_le ha
  obtain ⟨nn,le⟩ := bounds hc hm
  have hv : basePrice d.u (start hc U) < basePrice d.u (last c U) := by
    by_contra bad
    simp [arrival,bad] at ha'
  have he : Appears c U t := by
    apply (appears_iff hc (member_info hm).2 ht).mpr
    simp only [birth,arrival,ite_eq_left hv] at hb ha
    exact ⟨hm,((base_bounds (shift_ok d) nn).2.trans_lt hb),
      ha.trans (base_bounds (shift_ok d) (nn.trans le)).1⟩
  obtain ⟨C,hC⟩ := he
  refine mem_image.mpr ⟨C,mem_sdiff.mpr ⟨mem_univ _,?_⟩,hC⟩
  intro bad
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp bad
  obtain ⟨lo,up⟩ := P.active_price hi
  rw [d.succ,Bands.factor] at up
  have hu' : d.Cell (P.site i).level U :=
    (shifted_cell hc d (member_info hm).2).mpr
      ⟨hm,lt_of_mul_lt_mul_left (hb.trans_le up) (by linarith [mu_gt]),lo.le.trans ha⟩
  have dis {Y : Piece n} (hy : Y ∈ (P.site i).children) : Disjoint U Y := by
    apply hu'.separate ((P.site i).mem_children.mp hy).1
    intro eq
    rw [eq,(child_info hc (P.site i) hy).2] at ha
    exact lo.not_ge ha
  have mem (v : Fin n) (h : C = (edgeGraph (low c t)).connectedComponentMk v) :
      v ∈ U := hC ▸ mem_compVerts.mpr h.symm
  rcases mem_insert.mp hj with h|h
  · exact disjoint_left.mp (dis (P.U_mem i)) (mem _ h) (P.U_cell i).nonempty.choose_spec
  · exact disjoint_left.mp (dis (P.V_mem i)) (mem _ (mem_singleton.mp h))
      (P.V_cell i).nonempty.choose_spec

end Reservations.Bands.Schedules
