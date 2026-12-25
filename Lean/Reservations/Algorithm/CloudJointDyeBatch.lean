import CloudJointDyeTrace
import Reservations.CloudJointConnector
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A deterministic split of the regular stayed rows -/
namespace Reservations.Paper.Cable.Coloring
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly.Discount.Cutoff
open Manuscript.Sparse Manuscript.Sparse.Triangle Manuscript.Sparse.Shore
open OldRows
set_option maxHeartbeats 1480000
set_option maxRecDepth 10800

def divide (b : Bool) (x : OldRows.Layout) : OldRows.Layout :=
  (x.1,sites b (entries x),x.2.2)

noncomputable section
open Classical
variable {n : ℕ} {c x' : Vec (n+1)} {d : Bands c x'} {hx : x' ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {code : ℤ ↪ ℕ} {S : Finset (Fin L.m)}
  {B : Batch W} {r : OldRows.Layout} {pay : Fin L.m → ℝ}

theorem reconstruction (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full)
    (ok : Recorded W code B.sites r) :
    ∃ (l : List (Fin L.m)) (a : Fin L.m → Entry), entries r = l.map a ∧
      l.Pairwise (· > ·) ∧ l.toFinset = B.sites ∧
      ∀ i ∈ l.toFinset, EntryAt L T code i (a i) := by
  obtain ⟨p,good,tree⟩ := ok.ready (B:=B) hT 0.025
  rw [show ((0.025:ℚ):ℝ) = 0.025 by norm_num] at good
  let l := (List.finRange B.sites.card).map B.pick
  let t := fun j => entry (placeRows 0.025 r).2.1 (p j)
  let a := Function.extend B.pick t (fun _ => default)
  have eq (j) : a (B.pick j) = t j := B.reverse.injective.extend_apply _ _ _
  refine ⟨l,a,?_,(List.pairwise_lt_finRange _).map _ (fun _ _ h => B.reverse h),?_,?_⟩
  · dsimp only [entries,l]
    rw [good.cells,List.map_map,List.map_map]
    exact List.map_congr_left fun j _ => (eq j).symm
  · ext i
    rw [←B.image,mem_image]
    simp [l]
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  rw [eq]
  exact entry_at hT full good tree j

theorem divided (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full)
    (P : Reservations.Manuscript.Sparse.Prices W pay)
    (ok : Recorded W code S r) (sub : S ⊆ distant L pay univ)
    (reg : ∀ i ∈ S, Regular L i) :
    (∀ b, batch L.m b (entries r) ⊆ S ∧
      PathCuts L T (batch L.m b (entries r)) ∧
      Recorded W code (batch L.m b (entries r)) (divide b r)) ∧
    ∃ b, (∑ i ∈ S, pay i) ≤ 2 * ∑ i ∈ batch L.m b (entries r), pay i := by
  have H := quote_distant P S sub reg full
  obtain ⟨l,a,eq,desc,all,data⟩ := reconstruction (B:=H.batch) hT full ok
  change l.toFinset = S at all
  have rank (i) (hi : i ∈ l) : (a i).1 = i.val := (data i (List.mem_toFinset.mpr hi)).rank
  have marked' := table_marked hc hT full P (show l.toFinset ⊆ distant L pay univ from all ▸ sub) data
  constructor
  · intro b
    have sb : batch L.m b (entries r) ⊆ l.toFinset := by
      rw [eq]
      exact batch_sub rank b
    refine ⟨all ▸ sb,free_paths (a:=a) (code:=code) (fun i hi => data i (sb hi)) ?_,
      ok.count,ok.cost,ok.mass,ok.tree,?_,ok.listed⟩
    · rw [eq]
      exact batch_cuts rank desc marked' b
    intro i
    rw [batch,Finset.mem_filter,and_iff_right (mem_univ i)]
    rfl
  rw [eq,←all]
  exact batch_half rank pay

end
end Reservations.Paper.Cable.Coloring
#print axioms Reservations.Paper.Cable.Coloring.divided
