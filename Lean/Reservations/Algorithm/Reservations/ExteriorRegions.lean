import Reservations.LocalEdit
import Reservations.Disjoint
import Reservations.MultiMean

/-!
# Exterior savings for a disjoint family

All credited regions use one tree sample and the same two root attachments.
The active set can depend on this sample. Nonpositive rewards are discarded.
The estimate is additive even though exit events at distinct regions may
be correlated.
-/
noncomputable section
namespace Reservations.Exterior.Trees
open Finset TSPGap Exchange RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec (n+1)} {I : Type} (d : I → Candidate c x)

theorem sample_edits (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (T : Sample n) (i j : RootLabel n) (D : Finset I)
    (sep : ∀ k ∈ D, ∀ l ∈ D, k ≠ l → Disjoint (d k).P (d l).P)
    (active : ∀ k ∈ D, InducesTreeOn (d k).P T.val ∧ (d k).exits T i j = 1) :
    TourAt c (sampleCost c T i j + lpCost c x/2 - ∑ k ∈ D, (d k).reduction T) := by
  let G := sampled T i j
  let P := fun k => (d k).P.image Fin.castSucc
  let U := fun k => (d k).U.image Fin.castSucc
  choose! L A e sub rem free repair edge spans paid using
    fun k hk => (d k).local_edit_core T i j (active k hk).1
  have m : Edits G D P U L A e := by
    refine ⟨sub,fun k _ => image_subset_image (d k).sub,?_,rem,free,repair,edge,spans,?_⟩
    · intro k hk l hl hne
      apply disjoint_left.mpr
      intro z hz hw
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      obtain ⟨b,hb,he⟩ := mem_image.mp hw
      exact disjoint_left.mp (sep k hk l hl hne) ha ((Fin.castSucc_injective n he) ▸ hb)
    · intro k hk
      change Odd ((d k).exits T i j)
      rw [(active k hk).2]
      exact odd_one
  rw [← sampled_cost]
  exact m.tour (by omega) hc hx (sampled_connected T i j) (sampled_loopless T i j)
    (fun k => (d k).reduction T) paid

theorem sample_credits (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (T : Sample n) (i j : RootLabel n) (D : Finset I)
    (sep : ∀ k ∈ D, ∀ l ∈ D, k ≠ l → Disjoint (d k).P (d l).P) :
    TourAt c (sampleCost c T i j + lpCost c x/2 - ∑ k ∈ D, max 0 ((d k).reward T i j)) := by
  let E := D.filter fun k => 0 < (d k).reward T i j
  have good (k) (hk : k ∈ E) :
      InducesTreeOn (d k).P T.val ∧ (d k).exits T i j = 1 := by
    have h := (mem_filter.mp hk).2
    unfold Candidate.reward at h
    split at h
    · assumption
    · exact (lt_irrefl _ h).elim
  have eq : (∑ k ∈ D, max 0 ((d k).reward T i j)) = ∑ k ∈ E, (d k).reduction T := by
    unfold E
    rw [sum_filter]
    refine sum_congr rfl fun k hk => ?_
    split
    · rename_i h
      rw [max_eq_right h.le,Candidate.reward]
      simp [good k (mem_filter.mpr ⟨hk,h⟩)]
    · rename_i h
      exact max_eq_left (le_of_not_gt h)
  rw [eq]
  exact sample_edits d hn hc hx T i j E
    (fun k hk l hl => sep k (mem_filter.mp hk).1 l (mem_filter.mp hl).1) good

variable [Fintype I]

theorem disjoint_tour (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (sep : ∀ k l, k ≠ l → Disjoint (d k).P (d l).P) :
    TourAt c (3/2*lpCost c x - ∑ k, (d k).clippedSaving) := by
  exact multi_clipped d hn hc hx fun T i j _ =>
    sample_credits d hn hc hx T i j univ (fun k _ l _ => sep k l)

theorem disjoint_target (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (sep : ∀ k l, k ≠ l → Disjoint (d k).P (d l).P)
    (h : (Column.margin:ℝ)*lpCost c x ≤ ∑ k, (d k).clippedSaving) :
    DraftTour c x := by
  apply strict_of_uniform hc hx
  refine (disjoint_tour d hn hc hx sep).mono ?_
  unfold uniform
  linarith

end Reservations.Exterior.Trees
