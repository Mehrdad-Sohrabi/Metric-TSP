import Reservations.PathForced

/-!
# Price search on the actual post-removal graph of a region
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph Paths.Search
set_option maxHeartbeats 1400000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {stop : ℝ} {p : Vec q.final.card}
  {B H : Labels q.final.card}

def prescribedDeficit (B : Labels q.final.card) :=
  ∑ e ∈ B, (1-Incidence.mass x q.U e)

theorem price_search (hx : x ∈ subtourLP n) (hs : 0 ≤ stop)
    (hp : ∀ e ∈ q.F, 0 ≤ p e ∧ p e ≤ stop)
    (hb : B ⊆ H) (hbr : ∀ e ∈ B, (edgeGraph q.F).IsBridge e)
    (hh : H ⊆ q.F) (h0 : ∀ e ∈ H, p e = 0) (ha : (edgeGraph H).IsAcyclic) :
    ∃ g : Prices q.F p stop, ∃ T, SearchTree q.F p T ∧ H ⊆ T ∧
      (∑ e ∈ T \ H, p e) + stop*(2*q.steps.card + (∑ s ∈ q.steps, (s.increase R : ℝ))) ≤
      stop*(2*q.steps.card + q.D/2 - q.prescribedDeficit B) +
      ∑ e ∈ q.F \ H, Incidence.mass x q.U e * g.connection e := by
  obtain ⟨g⟩ := exists_prices q.F_sub hs hp
  obtain ⟨T,hT,hsub⟩ := prescribed_kruskal q.F_sub (fun e h => (hp e h).1) hh h0 ha
  refine ⟨g,T,hT,hsub,?_⟩
  have h := g.cost hx (card_pos.mpr q.final_nonempty) q.U
    (fun i => (R.mem_children.mp (q.final_sub (q.U_mem i))).1.nonempty)
    (fun i j h => R.children_disjoint (q.final_sub (q.U_mem i)) (q.final_sub (q.U_mem j))
      (fun h' => h (q.U_inj h'))) (hb.trans hh) (fun _ h => h0 _ (hb h)) hbr hT
  have hq : (∑ i, Incidence.missing x q.U q.F i) = ∑ V ∈ q.final, q.loss V := by
    simp_rw [q.missing_eq]
    exact q.reindex q.loss
  rw [hq,← q.pieces_card,q.piece_count] at h
  have free : (∑ e ∈ H, Incidence.mass x q.U e * g.connection e) = 0 := by
    refine sum_eq_zero fun e he => ?_
    rw [le_antisymm ((g.bound (hh he)).trans_eq (h0 _ he)) (g.range _).1,mul_zero]
  rw [sum_sdiff_eq_sub hsub,sum_eq_zero h0,sum_sdiff_eq_sub hh,free,D,prescribedDeficit]
  linarith only [h]

end Reservations.Bands.Region.Schedule
