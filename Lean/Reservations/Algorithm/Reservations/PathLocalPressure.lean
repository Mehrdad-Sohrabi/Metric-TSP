import Reservations.PathCycleRanks

/-!
# Measuring the captured mass inside one block
Only the links connected by the retained edges of the block itself occur
in this expression. They remain connected under every simultaneous cut
selection containing this block.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
open Paths.Search
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J : Finset (Piece n)}

def localCapture (J : Finset (Piece n)) :=
  2*∑ e ∈ q.portion (induced q.F (q.circuit J).pool) J, Incidence.mass x q.U e

def exposedPressure (J : Finset (Piece n)) :=
  q.localCapture J - 2*((q.circuit J).tree.card:ℝ) - (q.circuit J).surplus + q.overcharge J

theorem exposed_le (hx : x ∈ subtourLP n) {H : Labels q.final.card} (hs : (q.circuit J).pool ⊆ H) :
    q.localCapture J ≤ 2*∑ e ∈ q.portion (induced q.F H) J, Incidence.mass x q.U e := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) (by norm_num)
  · refine inter_subset_inter ?_ Subset.rfl
    intro e he
    induction e using Sym2.ind with
    | _ i j =>
      obtain ⟨hf,hr⟩ := mem_filter.mp he
      change (edgeGraph (q.circuit J).pool).Reachable i j at hr
      exact mem_filter.mpr ⟨hf,hr.mono (edgeGraph_mono hs)⟩
  intro e _ _
  induction e using Sym2.ind
  exact pairSum_nonneg hx.1 _ _

theorem exposure (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) :
    (q.circuit J).pressure - 3*q.hardLoss J ≤ q.exposedPressure J := by
  let C := q.circuit J
  have hs : C.pool ⊆ C.pool := Subset.rfl
  have ht := C.portion_sub hs C.in_region
  have h₀ := C.terminal_bonds hx hq hj
  have hi := C.interior_bonds hx hj hs
  have hb : (∑ V ∈ q.terminals J, q.reception C.pool V) ≤
      ∑ V ∈ q.terminals J, q.reception (q.portion (induced q.F C.pool) J) V :=
    sum_le_sum fun V _ => q.reception_subset hx _ _ V fun _ _ he => q.indexed_mono ht he
  rw [exposedPressure,localCapture,← q.reception_block (H := q.portion (induced q.F C.pool) J)
    (q.blocks.sub _ (mem_filter.mp hj).1) inter_subset_right,
    ← sum_inter_add_sum_sdiff _ q.ordinary,← terminals]
  change C.pressure - 3*q.hardLoss J ≤ _
  rw [CycleSet.pressure]
  unfold C at *
  linarith only [h₀,hi,hb]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.exposure
