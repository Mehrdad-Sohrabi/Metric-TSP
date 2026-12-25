import Reservations.JointSpokeContacts
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Weight of all selected incidences at one final child (§11)
The rise of the tent is bounded by the increase of its left
branch truncated at the peak. The latter telescopes over all
removals, including sites not selected for a spoke exchange.
-/
noncomputable section
namespace Reservations.Incidence
set_option maxHeartbeats 1600000

theorem rise_truncated {θ t m : ℝ} (hn : 0 ≤ θ) (hl : θ < 1) (hm : 0 ≤ m) :
    increase θ t m ≤ min θ (t+m) - min θ t := by
  unfold increase
  rcases le_total t θ with h|h
  · rw [tau_small hl h,min_eq_right h]
    refine max_le (by exact sub_nonneg.mpr (le_min h (by linarith))) ?_
    exact sub_le_sub (le_min (peak_limit hn hl) (min_le_left _ _)) le_rfl
  · rw [tau_large hl h,tau_large hl (by linarith),min_eq_left h,min_eq_left (by linarith)]
    refine max_le (by linarith) ?_
    linarith only [mul_nonneg (odds_nonneg hn hl) hm]

end Reservations.Incidence

namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP Column Grid
set_option maxHeartbeats 2300000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
    (q : Schedule R R.children)

theorem total_positive (hx : x ∈ subtourLP n) {V : Piece n} (hv : V ∈ q.final) :
    (∑ s ∈ q.steps, q.rise thresholdQ V s) ≤ thresholdQ := by
  have h : ∀ s ∈ q.steps, q.rise thresholdQ V s ≤
      min thresholdQ (q.time V s.rest) - min thresholdQ (q.time V s.live) := by
    intro s hs
    rw [q.time_step V hs]
    exact Incidence.rise_truncated Incidence.paperPolicy.theta_nn
      Incidence.paperPolicy.theta_lt (R.load_nn hx s V)
  refine (sum_le_sum h).trans ?_
  rw [q.telescope (fun S => min thresholdQ (q.time V S)),q.time_initial hv]
  exact (sub_le_self _ (le_min Incidence.paperPolicy.theta_nn
    (add_nonneg (R.outer_nn hx V) (q.bounds_unpriced hx hv).1))).trans (min_le_left _ _)

end Reservations.Bands.Region.Schedule

namespace Reservations.Assembly.Discount
open TSPGap Finset Classical RecursiveTSP Column Grid Bands.Schedules
open Bands.Region.Schedule (thresholdQ)
set_option maxHeartbeats 3900000
set_option maxRecDepth 7400
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx) (rx : RationalData x)
def attached (j : ℤ) (V : Piece (n+1)) :=
  (atLevel L rx j).filter fun i => V ∈ children L i

theorem common_region {V : Piece (n+1)} {i k : Fin L.m} {j : ℤ}
    (hi : i ∈ attached L rx j V) (hk : k ∈ attached L rx j V) : L.site i = L.site k := by
  have hxy : (L.site i).level = (L.site k).level := (mem_filter.mp (mem_filter.mp hi).1).2.trans
    (mem_filter.mp (mem_filter.mp hk).1).2.symm
  have hv {i : Fin L.m} (h : i ∈ attached L rx j V) : V ∈ (L.site i).children :=
    (L.localPlan (L.site i)).final_sub (mem_filter.mp (members L (mem_filter.mp h).2).1).1
  obtain ⟨cell,sub₁⟩ := (L.site i).mem_children.mp (hv hi)
  have sub₂ := ((L.site k).mem_children.mp (hv hk)).2
  obtain ⟨v,hv⟩ := cell.nonempty
  apply Bands.Region.P_injective
  exact Subset.antisymm
    ((L.site i).upper.mono (L.site k).upper (by rw [hxy]) (sub₁ hv) (sub₂ hv))
    ((L.site k).upper.mono (L.site i).upper (by rw [hxy]) (sub₂ hv) (sub₁ hv))

theorem total_weight (j : ℤ) (V : Piece (n+1)) :
    (∑ i ∈ attached L rx j V, weight L i V) ≤ thresholdQ := by
  rcases (attached L rx j V).eq_empty_or_nonempty with empty | ⟨i,hi⟩
  · rw [empty,sum_empty]
    exact Incidence.paperPolicy.theta_nn
  let q := L.localPlan (L.site i)
  have hf : V ∈ q.final := (mem_filter.mp (members L (mem_filter.mp hi).2).1).1
  have sub : (attached L rx j V).image L.step ⊆ q.steps := by
    intro s hs
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hs
    unfold q
    rw [common_region L rx hi hk]
    exact L.in_plan k
  have inj : Set.InjOn L.step (attached L rx j V) := by
    intro k hk r hr he
    exact L.same_step (common_region L rx hk hr) he
  have ine := sum_le_sum_of_subset_of_nonneg (f := fun s => q.rise thresholdQ V s)
    sub (fun _ _ _ => le_max_left _ _)
  rw [sum_image inj] at ine
  refine le_trans (sum_le_sum ?_) (ine.trans (q.total_positive hx hf))
  intro k hk
  unfold q
  rw [common_region L rx hi hk]
  exact sub_nonneg.mp ((L.localPlan (L.site k)).high_split_nn hx (L.step k) (largerEnd L k) V).2

#print axioms total_weight
end Reservations.Assembly.Discount
