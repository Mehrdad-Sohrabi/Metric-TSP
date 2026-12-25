import Reservations.PathRankedOpening
import Reservations.PathLoadDecomposition

/-!
# Claim (path:token), simultaneous pricing and carrier ranks

Propagate the actual choices from higher regions exactly as in the
priced dispatch, retaining the unmarked-link rank and incidence
properties supplied by the opening algorithm.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Route Schedules
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {H : d.Region → Edges n}

namespace PairRun
variable (A : PairRun L H) (F : Reply L)

def Ranked := ∀ R, Region.Step.RankData (L.localPlan R) (L.localPlan R)
  (A.kit R).1 (A.tracked R)

theorem ranked (hc : IsMetric c) (W : Realized L T) :
    ∃ H : d.Region → Edges n, ∃ A : PairRun L H, A.Bound W ∧ A.Complete F ∧ A.Ranked := by
  choose K D hm hr ha using fun R G => L.ranked_opening hc (L.localPlan R) G
  let f := fun R G => Dispatch.mk G (K R G) (F.kit R (G+(K R G).1))
  have hv : ∀ R G, (L.localPlan R).Routed G (f R G).opening (f R G).forest :=
    fun R G => ⟨(hm R G).opened,F.final R _⟩
  obtain ⟨H,ht,ho⟩ := L.propagate f hv (fun _ _ => rfl) univ
  let a : PairRun L H := ⟨fun R => K R (H R),fun R => D R (H R),fun R => hm R (H R)⟩
  refine ⟨H,a,?_,⟨fun R => ht R (mem_univ _),ho⟩,fun R => hr R (H R)⟩
  rw [Bound,← pair_total W,paid,count,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun R _ => ?_
  dsimp only [a]
  rw [add_sub_assoc,← mul_assoc]
  exact ha R (H R)

end PairRun

variable {W : Realized L T} {chords : ∀ R, Labels (L.localPlan R).final.card}
  {P : PriceFamily L (L.quoted chords)} {a : Played P W}

theorem ranked (P : PriceFamily L (L.quoted chords)) (W : Realized L T)
    (hc : IsMetric c) (full : ∀ R, (L.localPlan R).Full) (F : Reply L) :
    ∃ a : Played P W, a.reply = F ∧ a.pairs.Ranked := by
  obtain ⟨H,A,ha,hc,hr⟩ := PairRun.ranked F hc W
  obtain ⟨D,hd⟩ := P.exists_assignment full
  exact ⟨⟨H,A,F,D,hc,ha,hd⟩,rfl,hr⟩

namespace Played.Tracking
open Region.Step

theorem step_bound (h : a.pairs.Ranked) (R : d.Region) :
    ((side a R).card:ℝ) ≤ untracked (a := a) R + remaining (P := P) R -
      (P.search R).stopped.card := by
  have h₁ := (h R).size
  have h₂ : (((a.pairs.kit R).1.card:ℕ):ℝ) ≤ ((L.localPlan R).steps.card:ℝ) +
      ∑ s ∈ (L.localPlan R).steps, (s.increase R:ℝ) := by exact_mod_cast h₁
  have he : ((side a R).card:ℝ) + (a.pairs.tracked R).card = ((a.pairs.kit R).1.card:ℝ) := by
    rw [← Nat.cast_add,← Multiset.card_add,side,tsub_add_cancel_of_le (h R).sub]
  rw [untracked,remaining,attachmentCount]
  linarith only [h₂,he]

theorem ordinary_bound (h : a.pairs.Ranked) (R : d.Region) :
    ((ordinaryHits (L.localPlan R) (side a R):ℕ):ℝ) ≤
      untracked (a := a) R + extra (L := L) R := by
  have h₁ := (h R).ordinary
  rw [untracked,extra,side,sub_add_eq_add_sub,le_sub_iff_add_le]
  exact_mod_cast h₁

theorem rises (t : a.Tracking) (h : a.pairs.Ranked) (R : d.Region) :
    (if 0 < t.load R.P then (1:ℝ) else 0) + (side a R).card ≤
      (hits R (L.localPlan R).final (t.carriers R)).card +
        (((R.children \ (L.localPlan R).final) ∩ t.carriers R).card:ℝ) := by
  have h₁ := (h R).rank (t.carriers R) (fun U hu e he hcross =>
    t.carries (S := R) hu (Multiset.mem_add.mpr (.inl he)) hcross)
  refine le_trans (b := ((hits R R.children (t.carriers R)).card:ℝ) + (side a R).card) ?_ ?_
  · refine add_le_add ?_ le_rfl
    split
    next hp =>
      have h₂ := t.carrier_one R hp
      have h₃ : (t.carriers R).Nonempty := card_pos.mp (by exact_mod_cast h₂)
      exact_mod_cast card_pos.mpr (show (hits R R.children (t.carriers R)).Nonempty by
        obtain ⟨U,hu⟩ := h₃
        exact ⟨_,mem_image_of_mem _ (mem_inter.mpr ⟨(mem_filter.mp hu).1,hu⟩)⟩)
    exact Nat.cast_nonneg _
  exact_mod_cast h₁

end Played.Tracking
end Reservations.Grid.PriceFamily
