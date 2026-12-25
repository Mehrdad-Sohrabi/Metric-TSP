import Reservations.PathCarrierWitness
import Reservations.PathRankedRun

/-!
# Claim (path:token), the exact global count

The only required data are the attachment construction and the
unmarked forest of the chosen edits. All weighted inequalities,
including both local carrier counts, are derived here.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily.Played.Tracking
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Region.Step Paths.Global Paths.Graphic Route Residual
set_option maxHeartbeats 3400000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {chords : ∀ R, Labels (L.localPlan R).final.card}
  {P : PriceFamily L (L.quoted chords)} {a : Played P W} (t : a.Tracking)

def events (R : d.Region) := ((edited a R).card:ℝ) + t.byEnds R
def bypass := weighted t.events

theorem nonblocked_split (R) :
    ((t.nonblocked R).card:ℝ) = ((t.nonblocked R ∩ (L.localPlan R).final).card:ℝ) +
      (((R.children \ (L.localPlan R).final) ∩ t.carriers R).card:ℝ) := by
  have he : t.nonblocked R \ (L.localPlan R).final =
      (R.children \ (L.localPlan R).final) ∩ t.carriers R := by
    ext U
    simp only [nonblocked,mem_inter,mem_sdiff]
    refine ⟨fun h => ⟨⟨(mem_filter.mp h.1.1).1,h.2⟩,h.1.1⟩,fun h => ⟨⟨h.2,?_⟩,h.1.2⟩⟩
    exact fun hu => h.1.2 ((L.localPlan R).ordinary_final
      ((a.dirs R).blocked_info _ hu).1)
  rw [← he,← Nat.cast_add,card_inter_add_card_sdiff]

theorem first (h : a.pairs.Ranked) (z : t.Skeleton R) :
    t.carried R + t.outflow R ≤
      t.incoming R + untracked (a := a) R + remaining (P := P) R + t.events R := by
  have size : ((t.pending R).card:ℝ) ≤
      ((P.search R).stopped.card:ℝ) + (edited a R).card := by exact_mod_cast z.size
  have he : ((t.unmarked R).card:ℝ) = ((side a R).card:ℝ) + (t.pending R).card := by
    rw [← Nat.cast_add,← Multiset.card_add];rfl
  rw [events,← add_assoc]
  refine t.local_first _ _ _ ?_ ?_
  · linarith only [he,step_bound h R,size]
  linarith only [he,t.rises h R,z.rank,t.nonblocked_split R]

theorem second (h : a.pairs.Ranked) (R) :
    t.carried R ≤ t.incoming R + untracked (a := a) R + extra (L := L) R + t.events R := by
  have h₀ : 0 ≤ t.incoming R := Nat.cast_nonneg _
  have h₁ : 0 ≤ untracked (a := a) R := sub_nonneg.mpr (Nat.cast_le.mpr (a.pairs.mark R).count)
  have h₂ : 0 ≤ extra (L := L) R := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h₃ : 0 ≤ t.events R := add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  rcases (a.blocked R).eq_empty_or_nonempty with he|⟨U,hu⟩
  · rw [carried,he,empty_inter,card_empty,Nat.cast_zero]
    exact add_nonneg (add_nonneg (add_nonneg h₀ h₁) h₂) h₃
  have hp : (edited a R).Nonempty := by
    have hv := (L.localPlan R).ordinary_final ((a.dirs R).blocked_info _ hu).1
    exact ⟨_,mem_image_of_mem _ (mem_inter.mpr ⟨hv,hu⟩)⟩
  have hi : (t.load R.P:ℝ) ≤ t.incoming R + (edited a R).card := by
    rw [t.incoming_eq R]
    refine add_le_add le_rfl ?_
    split
    · exact_mod_cast card_pos.mpr hp
    exact Nat.cast_nonneg _
  have hb : t.carried R ≤ (t.load R.P:ℝ) +
      (ordinaryHits (L.localPlan R) (side a R):ℝ) + t.byEnds R := by
    rw [carried,byEnds,← Nat.cast_sum]
    exact_mod_cast t.blocked_bound R
  rw [events]
  linarith only [hb,hi,ordinary_bound h R]

theorem claim (hc : IsMetric c) (h : a.pairs.Ranked)
    (skeleton : ∀ R, Nonempty (t.Skeleton R)) :
    (Column.B:ℝ)*a.plan.bill.blocked ≤
      (Column.B:ℝ)*t.token + (Column.B:ℝ)*(Nsites L-a.pairs.count) +
      Bprime*(P.fixedCount-2*Nsites L) + ((Column.B:ℝ)-Bprime)*L.sideContacts.total +
      (Column.B:ℝ)*t.bypass := by
  have hh := t.tokens hc t.events (fun _ => 0) (fun _ => le_rfl)
    (fun R => by rw [add_zero]; exact t.first h (Classical.choice (skeleton R))) (t.second h)
  simpa only [add_zero,bypass] using hh

end Reservations.Grid.PriceFamily.Played.Tracking
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.claim
