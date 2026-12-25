import Reservations.PathCarrierExcess

/-!
# Claim (path:token), the sources of blocked carrier incidences

Only the unmarked attachments, the forest's unmarked links and the
arrivals from outside can load a child. Summing the arriving labels
over every child recovers the load at the region, exactly once.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily.Played.Tracking
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic Route
set_option maxHeartbeats 3200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {chords : ∀ R, Labels (L.localPlan R).final.card}
  {P : PriceFamily L (L.quoted chords)} {a : Played P W} (t : a.Tracking)

def entering (R : d.Region) := ∑ S ∈ univ.erase R, t.unmarked S
def side (a : Played P W) (R) := (a.pairs.kit R).1 - a.pairs.tracked R
def pending (R) := (a.reply.kit R (a.pairs.earlier R)).1 - t.keep R

theorem sources (R) (U) :
    t.load U = crossings U (t.entering R) + crossings U (side a R) + crossings U (t.pending R) := by
  rw [load,fixed,← add_sum_erase _ t.unmarked (mem_univ R),add_comm,unmarked,
    Route.crossed,Route.crossed,add_assoc]
  rfl

theorem entering_total (R) : (∑ U ∈ R.children, crossings U (t.entering R)) = t.load R.P := by
  have h := t.load_eq R
  have hs (U) : t.load U = crossings U (t.entering R) + crossings U (t.unmarked R) := by
    rw [load,fixed,← add_sum_erase _ t.unmarked (mem_univ R),add_comm,Route.crossed]
    rfl
  have h₁ := edge_flow R (S := R) (E := t.unmarked R) (fun _ he => t.internal he)
  rw [crossing_total R _ (fun _ he => t.internal he),ite_eq_left rfl,zero_add] at h₁
  have h₂ := sum_congr (s₁ := R.children) rfl (fun U _ => hs U)
  rw [sum_add_distrib,h₁,h] at h₂
  exact (Nat.add_right_cancel h₂).symm

theorem blocked_children (R) : a.blocked R ⊆ R.children :=
  fun _ hu => (L.localPlan R).final_sub ((L.localPlan R).ordinary_final
    ((a.dirs R).blocked_info _ hu).1)

theorem blocked_bound (R) :
    (a.blocked R ∩ t.carriers R).card ≤ t.load R.P +
      (∑ U ∈ (L.localPlan R).ordinary, crossings U (side a R)) +
      ∑ U ∈ a.blocked R, crossings U (t.pending R) := by
  let J := a.blocked R ∩ t.carriers R
  have hb : J ⊆ a.blocked R := inter_subset_left
  have ho : J ⊆ (L.localPlan R).ordinary := fun _ hu => ((a.dirs R).blocked_info _ (hb hu)).1
  have h : J.card ≤ ∑ U ∈ J, t.load U := by
    rw [show J.card = ∑ _ ∈ J, (1:ℕ) by simp]
    exact sum_le_sum fun _ hu => (mem_filter.mp (mem_inter.mp hu).2).2
  rw [← t.entering_total R]
  refine h.trans ?_
  simp_rw [t.sources R,sum_add_distrib]
  exact add_le_add (add_le_add
    (sum_le_sum_of_subset_of_nonneg (hb.trans (blocked_children (a := a) R)) (fun _ _ _ => Nat.zero_le _))
    (sum_le_sum_of_subset_of_nonneg ho (fun _ _ _ => Nat.zero_le _)))
    (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => Nat.zero_le _))

end Reservations.Grid.PriceFamily.Played.Tracking
