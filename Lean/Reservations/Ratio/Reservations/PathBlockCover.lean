import Reservations.PathBudget

/-!
# Mark payments for an actual cyclic block
A single covering forest supplies the star assignments and both direct
rank integrals. Only edges in the chosen block enter this comparison.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual
open Paths.Direct Paths.Graphic
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {U V : Piece n} {J : Finset (Piece n)}
  {H S T : Labels q.final.card} {e : Label q.final.card}

def blockEdges (J : Finset (Piece n)) :=
  q.F.filter fun e => ∀ i ∈ e, q.U i ∈ J

def cap (e) := min 1 (Incidence.mass x q.U e)

theorem block_sub (J) : q.blockEdges J ⊆ q.F := filter_subset _ _

theorem cap_nn (hx : x ∈ subtourLP n) (e) : 0 ≤ q.cap e := by
  induction e using Sym2.ind
  exact le_min zero_le_one (pairSum_nonneg hx.1 _ _)

theorem direct_sub (H : Labels q.final.card) (J) : q.directEdges H J ⊆ q.blockEdges J := by
  intro e he
  obtain ⟨hf,_,U,hu,V,hv,_,hs⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨hf,fun i hi => ?_⟩
  have hm : q.U i ∈ Sym2.map q.U e := Sym2.mem_map.mpr ⟨_,hi,rfl⟩
  rw [hs,Sym2.mem_iff] at hm
  exact hm.elim (fun h => h.symm ▸ (mem_filter.mp hu).1)
    (fun h => h.symm ▸ (mem_usable.mp hv).1)

theorem block_cover (hh : H ⊆ q.blockEdges J) (ha : (edgeGraph H).IsAcyclic) :
    ∃ T, Covers T (q.blockEdges J) H q.cap :=
  covering ((q.block_sub J).trans q.F_sub) hh ha _

variable {q}

theorem Orientation.integrated (o : q.Orientation H J)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (ht : Covers T (q.blockEdges J) H q.cap)
    (g : Setting (q.blockEdges J) H S (q.directEdges H J))
    (debt : Vec q.final.card) (hs : ∀ e ∈ S, debt e ≤ q.cap e)
    (hc : ∀ e ∈ S, debt e ≤ Paths.Price.cap)
    (fee : ℝ)
    (hp : ∀ u : ℝ, 0 < u → u ≤ Column.ell → 1.25*count (q.marked J) (q.height J) u ≤
      0.832*rank H (Paths.Graphic.above (q.directEdges H J) o.price u) +
      (second:ℝ)*rank (H ∪ S) (Paths.Graphic.above (q.directEdges H J) o.price u)+fee) :
    1.25*(∑ U ∈ q.marked J, q.height J U)+(∑ e ∈ S, debt e) ≤
      (∑ e ∈ T \ H, q.cap e) + q.directBudget J + (Column.ell:ℝ)*fee := by
  have hi := ht.direct g o.price (q.marked J) (q.height J)
    (show 0 ≤ (Column.ell:ℝ) by norm_num [Column.ell])
    (fun i _ => q.height_range hx hq hj i) (fun e _ => q.height_range hx hq hj (o.fromMark e))
    beta_nn (fun e _ => q.cap_nn hx e) (fun e he => o.bonus_nn hx hq hj he) hs hc
    (fun e he => o.paid hx hq hj he) hp
  exact hi.trans (add_le_add (add_le_add le_rfl (o.total hx hq hj)) le_rfl)

end Reservations.Bands.Region.Schedule
