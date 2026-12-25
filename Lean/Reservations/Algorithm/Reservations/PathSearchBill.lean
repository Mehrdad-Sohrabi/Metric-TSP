import Reservations.PathPurchases

/-!
# Regional search bill on selected original labels
The exact cost includes tracking on all selected labels below the
stop, prescribed corrections, the discount on all eligible chords,
and the exact number of selected discounted labels. Component counts
are derived from the pair-removal schedule.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph
open Paths.Search Paths.Polygon.Problem
set_option maxHeartbeats 2400000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H B T : Labels q.final.card}
  {stop : ℝ} {Q : Book q.F q.U} {t : Vec n} {l : Label q.final.card → Label n}

def selectedChords (Q : Book q.F q.U) (H T : Labels q.final.card) (stop : ℝ) :=
  (T \ H).filter (fun e => e ∈ Q.chord ∧ Q.rate H stop e < stop)

theorem purchase_cost (hsub : H ⊆ T) (h : q.Purchases Q H T stop l t) :
    (∑ e ∈ T, q.trackedCost c t R.price Q H stop e (l e)) ≤
    R.price*(T.card + (∑ e ∈ H, Q.available x e) + (∑ e ∈ H, Q.correction x e (l e)) +
      (∑ e ∈ T \ H, Q.rate H stop e) + (q.selectedChords Q H T stop).card*(η*ρ)) := by
  have hp := sum_le_sum h.prescribed
  have hs := sum_le_sum h.searched
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hp
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,
    ← sum_filter,sum_const,nsmul_eq_mul] at hs
  rw [← sum_sdiff hsub, selectedChords]
  have hr : (T.card : ℝ) = (T \ H).card + (H.card : ℝ) := by
    exact_mod_cast (card_sdiff_add_card_eq_card hsub).symm
  rw [hr]
  exact (add_le_add hs hp).trans_eq (by ring)

def attachmentCount :=
  2*(q.steps.card:ℝ)+(∑ s ∈ q.steps, (s.increase R:ℝ))

def bill (Q : Book q.F q.U) (H B T : Labels q.final.card) (stop : ℝ)
    (l : Label q.final.card → Label n) :=
  R.price*(T.card + (∑ e ∈ q.F, Q.available x e) +
    (∑ e ∈ H, Q.correction x e (l e)) + (q.selectedChords Q H T stop).card*(η*ρ) +
    stop*(2*q.steps.card + q.D/2 - q.prescribedDeficit B))

theorem search_bill (hx : x ∈ subtourLP n) (hs : ρ ≤ stop)
    (chords : Labels q.final.card) (t : Vec n) (ht : ∀ b, 0 ≤ t b)
    (hb : B ⊆ H) (hbr : ∀ e ∈ B, (edgeGraph q.F).IsBridge e)
    (hh : H ⊆ q.F) (hz : ∀ e ∈ H, threshold ≤ Incidence.mass x q.U e)
    (ha : (edgeGraph H).IsAcyclic) :
    let Q := q.quotations chords t ht
    ∃ g : Prices q.F (Q.rate H stop) stop, ∃ T l,
      SearchTree q.F (Q.rate H stop) T ∧ H ⊆ T ∧ q.Purchases Q H T stop l t ∧
      (∑ e ∈ T, q.trackedCost c t R.price Q H stop e (l e)) +
      R.price*(stop*q.attachmentCount +
        ∑ e ∈ q.F \ H, Incidence.mass x q.U e * Q.discount g e) ≤
      q.bill Q H B T stop l := by
  let Q := q.quotations chords t ht
  have hs' := rho_nn.trans hs
  obtain ⟨g,T,hT,hsub,hcost⟩ := q.price_search hx hs'
    (fun e he => Q.rate_range H stop hs' he) hb hbr hh
    (fun e he => ite_eq_left he) ha
  obtain ⟨l,hl⟩ := q.purchase chords t ht hx hsub hT.sub hz hs
  refine ⟨g,T,l,hT,hsub,hl,?_⟩
  have hsum := sum_le_sum (s := q.F \ H)
    (fun e he => Q.adjacency_discount g hx (mem_sdiff.mp he).1)
  rw [sum_add_distrib,sum_sdiff_eq_sub (f := Q.available x) hh] at hsum
  apply (add_le_add (q.purchase_cost hsub hl) le_rfl).trans
  rw [← mul_add,bill]
  apply mul_le_mul_of_nonneg_left _ (d.positive R.level).le
  unfold attachmentCount
  dsimp only [Q] at hsum hcost
  linarith only [hsum,hcost]

end Reservations.Bands.Region.Schedule
