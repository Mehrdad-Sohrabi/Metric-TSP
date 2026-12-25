import CloudCoverCanonicalWeights
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Each printed rational sum equals the corresponding aggregate of
the physical occurrence system, with the same signs. -/
noncomputable section
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset TSPGap Cover Cover.CycleTree Purchase Paths.Graphic
open scoped Classical
set_option maxHeartbeats 1750000
set_option maxRecDepth 9200

variable {n m : ℕ} {K : Type} [Fintype K] {G : Groups n (Fin m) K}
    {u : Grouped} {c : Vec n} {budget : ℝ}

namespace Record
variable (P : Record G u)

def W (d : Prices n) := G.weight (realCost d) P.R

theorem mark_piece (d : Prices n) (a : P.A.Chord → F) (i : Fin m) :
    (markTerm (input d,u) (P.view a) (P.lowRow i):ℝ) =
      if P.R.mark i = a then realCost d (G.repair i) else 0 := by
  change ((if paired (n,u) (P.lowRow i) == P.view a then
    coin (input d,u) (Scan.number (G.repair i)+1) else 0 : ℚ):ℝ) = _
  simp only [P.mark_form,beq_iff_eq,P.view_inj.eq_iff,coin_eq]
  split <;> simp [realCost]

theorem left_piece (d : Prices n) (a : P.A.Chord → F) (i : Fin m) :
    (leftTerm (input d,u) (P.view a) (P.lowRow i):ℝ) =
      if P.R.left i = a then realCost d (G.left i) - realCost d (G.repair i) else 0 := by
  change ((if form (n,u) (plant n (P.lowRow i)) == P.view a then
    coin (input d,u) (Scan.number (G.left i)+1) -
    coin (input d,u) (Scan.number (G.repair i)+1) else 0 : ℚ):ℝ) = _
  simp only [P.primary_form,beq_iff_eq,P.view_inj.eq_iff,coin_eq]
  split <;> simp [realCost]

theorem right_piece (d : Prices n) (a : P.A.Chord → F) (i : Fin m) :
    (rightTerm (input d,u) (P.view a) (P.lowRow i):ℝ) =
      if P.R.right i = a then realCost d (G.right i) - realCost d (G.repair i) else 0 := by
  change ((if form (n,u) (mate n (P.lowRow i)) == P.view a then
    coin (input d,u) (Scan.number (G.right i)+1) -
    coin (input d,u) (Scan.number (G.repair i)+1) else 0 : ℚ):ℝ) = _
  simp only [P.partner_form,beq_iff_eq,P.view_inj.eq_iff,coin_eq]
  split <;> simp [realCost]

theorem extra_piece (d : Prices n) (a : P.A.Chord → F) (k : K) :
    (extraTerm (input d,u) (P.view a) (P.pos k).val:ℝ) =
      if P.R.extra k = a then realCost d (G.extra k) else 0 := by
  change ((if form (n,u) (loose (n,u) (P.pos k).val) == P.view a then
    coin (input d,u) (u.2.getD (P.pos k).val 0) else 0 : ℚ):ℝ) = _
  simp only [P.extra_form,beq_iff_eq,P.view_inj.eq_iff,P.extra,coin_eq]
  split <;> simp [realCost]

theorem aggregate_eq (d : Prices n) (a : P.A.Chord → F) :
    (aggregate (input d,u) (P.view a):ℝ) = P.W d a := by
  have h : Lists (leftRows u) P.lowRow := P.lefts
  unfold aggregate
  dsimp only
  rw [(h.map (markTerm _ _)).sum_eq,(h.map (leftTerm _ _)).sum_eq,
    (h.map (rightTerm _ _)).sum_eq,((lists_range P.pos).map (extraTerm _ _)).sum_eq]
  simp only [Finset.sum_map_toList,Rat.cast_sub,Rat.cast_sum,P.mark_piece,P.left_piece,
    P.right_piece,P.extra_piece,W,Groups.weight,gather]

end Record
end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.Record.aggregate_eq
