import Reservations.PathExposureWitness
import Reservations.PathTerminalBound

/-! # Bounding the cost of the witness in a principal component -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Exposure
variable {A B C D : Finset (Piece n)} {s t : Step n}

def frontier (R : Region d) (s : Step n) := ∑ B ∈ s.C, R.above s.U B
def frontierCost := ∑ s ∈ q.steps, frontier R s

theorem frontier_nn (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) : 0 ≤ frontier R s := by
  have h := q.selected s hs
  exact sum_nonneg fun _ hb => R.above_nn hx (h.sub h.left)
    (h.sub (s.rest_sub (h.toAvailable.C_sub hb)))

theorem frontier_le (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) : frontier R s ≤ high R s := by
  have h := q.selected s hs
  have h₁ : frontier R s ≤ R.up s.U := sum_le_sum_of_subset_of_nonneg
    (h.toAvailable.C_sub.trans (s.rest_sub.trans h.sub))
    (fun _ hb _ => R.above_nn hx (h.sub h.left) hb)
  have h₂ := q.high_le hx hs (show s.V ∈ s.ends from mem_insert_of_mem (mem_singleton_self _))
  rw [high]
  linarith only [h₁,h₂]

theorem exposure_load (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hu : U ∈ q.final) : R.link s.U U ≤ q.loss U := by
  have h := single_le_sum (f := fun t => R.load t U) (s := q.steps)
    (fun _ _ => R.load_nn hx ..) hs
  rw [q.loss_eq U hu]
  rw [load] at h
  linarith only [h,R.link_nn hx s.V U,R.outer_nn hx U,(q.bounds_unpriced hx hu).1]

theorem first_to_principal (hs : s ∈ q.steps) :
    1 + (s.trial x).z + (cutSum x s.U-2) =
      frontier R s + (∑ B ∈ s.C, R.link s.U B) := by
  have h := (q.selected s hs).toAvailable
  have hc := h.C_sub.trans (s.rest_sub.trans h.sub)
  have he (B) (hb : B ∈ s.C) : R.above s.U B + R.link s.U B = pairSum x s.U B := by
    have hn : s.U ≠ B := fun e => (Step.rest_iff.mp (h.C_sub hb)).2
      (e ▸ (show s.U ∈ s.ends from mem_insert_self _ _))
    rw [above,sub_add_cancel,mass,ite_eq_right hn]
  rw [frontier,← sum_add_distrib,sum_congr rfl he,R.union_mass _ hc]
  simp only [Step.trial,Incidence.Trial.z,Incidence.attempt,Incidence.outsideMass]
  ring

theorem principal_member (hs : s ∈ q.steps) (hu : U ∈ s.C) (hw : q.ExposureAt s U) :
    (∑ B ∈ s.C, R.link s.U B) = R.link s.U U := by
  have eq := Step.cluster_at (q.selected s hs).toAvailable.principal hu
  rw [sum_eq_single_of_mem U hu]
  intro V hv hn
  exact R.link_zero fun he => hn (hw.only V (eq ▸ hv) _ (mem_insert_self _ _) he)

theorem principal_supplement (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hu : U ∈ s.C) (hw : q.ExposureAt s U) :
    q.exposedFee U ≤ frontier R s := by
  have h := q.selected s hs
  have h₁ := q.first_to_principal hs
  rw [q.principal_member hs hu hw] at h₁
  have hz : 0 ≤ (s.trial x).z := Incidence.paperPolicy.nonneg.trans
    ((Incidence.paperPolicy.threshold_min _).trans h.eligible.2.2)
  rw [exposedFee]
  split
  · refine max_le (q.frontier_nn hx hs) ?_
    linarith only [h₁,hz,q.exposure_load hx hs hw.inFinal,R.child_excess hx (h.sub h.left)]
  exact q.frontier_nn hx hs

theorem principal_price (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) :
    (∑ U ∈ q.witnesses s ∩ s.C, q.exposedFee U) ≤ frontier R s := by
  rcases (q.witnesses s ∩ s.C).eq_empty_or_nonempty with he|⟨U,hu⟩
  · rw [he,sum_empty]
    exact q.frontier_nn hx hs
  rw [sum_eq_single_of_mem U hu]
  · obtain ⟨hw,hc⟩ := mem_inter.mp hu
    exact q.principal_supplement hx hs hc (q.witnesses_mem.mp hw)
  intro V hv hn
  obtain ⟨hw,hc⟩ := mem_inter.mp hu
  obtain ⟨hw',hc'⟩ := mem_inter.mp hv
  have hp := (q.selected s hs).toAvailable.principal
  exact (hn (q.witnesses_injective hs hw' hw ((Step.cluster_at hp hc').symm.trans
    (Step.cluster_at hp hc)))).elim

end Reservations.Bands.Region.Schedule
