import Reservations.PathChild

/-!
# Charging all positive increments at their high endpoints
For each eligible source at most one block supplies a given neighbor.
The LP mass bound pays for the boosted increments on all direct edges.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual
set_option maxHeartbeats 1800000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {U V : Piece n}

def sources (V : Piece n) := q.contributes.filter fun U =>
  q.loss U ≤ Incidence.paperPolicy.θ ∧
    ∃ J ∈ q.blocks.blocks, Biconnected R.graph J ∧ U ∈ J ∧ V ∈ usable R.graph J U

def heavyInc (V : Piece n) :=
  ∑ _U ∈ q.sources V ∩ q.ordinary, surcharge x V

def directInc (V : Piece n) :=
  ∑ _U ∈ q.sources V \ q.ordinary, surcharge x V

def boosted (x : Vec n) (U V : Piece n) :=
  surcharge x V * (min 1 (pairSum x U V) / floor x V)

def directExtra (V : Piece n) :=
  ∑ U ∈ q.sources V \ q.ordinary, (boosted x U V - surcharge x V)

theorem sources_adj (V : Piece n) : q.sources V ⊆ q.neighbors V := by
  intro U hu
  obtain ⟨hs,_,J,_,_,_,hv⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨(mem_filter.mp hs).1,(mem_usable.mp hv).2.1.symm⟩

theorem sources_bound (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ q.sources V) :
    floor x V ≤ min 1 (pairSum x U V) := by
  obtain ⟨hs,hl,J,hJ,hb,hU,hv⟩ := mem_filter.mp hu
  obtain ⟨_,_,hn,_,he,_⟩ := mem_filter.mp hs
  refine le_min ?_ (q.heavy_in_block hx hq q.blocks hJ hb hU hn he hl hv).le
  exact (sub_le_self _ (Incidence.paperPolicy.nonneg.trans
    (Incidence.paperPolicy.threshold_min _))).trans (sub_le_self _ theta_pos.le)

theorem boost_ge (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ q.sources V) :
    surcharge x V ≤ boosted x U V := by
  have hp := Paths.Search.threshold_pos.trans_le (floor_bound (x := x) V)
  exact le_mul_of_one_le_right (surcharge_nn V) ((one_le_div hp).mpr (q.sources_bound hx hq hu))

theorem all_increments (hx : x ∈ subtourLP n) (hq : q.Full) (hv : V ∈ q.final) :
    q.heavyInc V + q.directInc V + q.directExtra V ≤
    surcharge x V * (cutSum x V / floor x V) := by
  refine le_trans ?_ (q.increment_budget hx hv (q.sources_adj V))
  change _ ≤ ∑ U ∈ q.sources V, boosted x U V
  unfold directExtra directInc heavyInc
  rw [sum_sub_distrib,← sum_inter_add_sum_sdiff (q.sources V) q.ordinary (boosted x · V)]
  have h := sum_le_sum (s := q.sources V ∩ q.ordinary)
    (fun U hu => q.boost_ge hx hq (mem_inter.mp hu).1)
  linarith only [h]

end Reservations.Bands.Region.Schedule
