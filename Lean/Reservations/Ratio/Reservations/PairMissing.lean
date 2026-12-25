import Reservations.PairAllocation

/-!
# Missing mass and high incidences on the residual graph
The parent cut is split between the deleted and residual children.
Above-interval mass on a retained adjacency belongs to its full mass and
is subtracted from the high end's charge.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1200000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {s t : Step n} {A B : Piece n} (q : Schedule R R.children)

def unpriced (A : Piece n) :=
  R.up A - ∑ B ∈ q.final.filter (R.graph.Adj A), R.above A B

def finalHigh := ∑ A ∈ q.final, q.unpriced A

theorem bounds_unpriced (hx : x ∈ subtourLP n) (ha : A ∈ q.final) :
    0 ≤ q.unpriced A ∧ q.unpriced A ≤ R.up A := by
  have nn (B) (hb : B ∈ R.children) := R.above_nn hx (q.final_sub ha) hb
  unfold unpriced
  refine ⟨sub_nonneg.mpr ?_,sub_le_self _ ?_⟩
  · exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans q.final_sub)
      (fun B hb _ => nn B hb)
  · exact sum_nonneg fun B hb => nn B (q.final_sub (mem_filter.mp hb).1)

theorem loss_eq (A : Piece n) (ha : A ∈ q.final) :
    q.loss A = R.outer A + q.unpriced A + ∑ s ∈ q.steps, R.load s A := by
  have hh : (∑ B ∈ q.final.filter (R.graph.Adj A), pairSum x A B) =
      (∑ B ∈ q.final.filter (R.graph.Adj A), R.above A B) +
        ∑ B ∈ q.final, R.link A B := by
    rw [sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun B _ => ?_
    split
    · rename_i h
      rw [above,mass,ite_eq_right h.ne]
      ring
    · rename_i h
      rw [R.link_zero h,zero_add]
  have hs : (∑ s ∈ q.steps, R.load s A) = ∑ s ∈ q.steps, (R.link A s.U + R.link A s.V) := by
    refine sum_congr rfl fun s _ => ?_
    rw [load,R.link_symm s.U A,R.link_symm s.V A]
  rw [loss,hh,R.split (q.final_sub ha),q.decompose (R.link A),unpriced,hs]
  ring

theorem missing_eq_total :
    (∑ A ∈ q.final, q.loss A) =
      cutSum x R.P - q.outside + q.finalHigh + ∑ s ∈ q.steps, q.finalMass s := by
  have he := sum_congr (s₁ := q.final) rfl q.loss_eq
  rw [sum_add_distrib,sum_add_distrib,sum_comm (s := q.final) (t := q.steps)] at he
  have ho := R.all_outer
  rw [q.decompose] at ho
  unfold outside finalHigh finalMass
  linarith only [he,ho]

theorem high_total (hx : x ∈ subtourLP n) :
    q.finalHigh + (∑ s ∈ q.steps, high R s) ≤ R.twice := by
  rw [twice,q.decompose]
  exact add_le_add (sum_le_sum (fun _ ha => (q.bounds_unpriced hx ha).2))
    (sum_le_sum (fun _ hs => (q.high_bounds hx hs).2))

theorem missing_bound (hx : x ∈ subtourLP n) (r : Fin n) (hd : 0 < q.D) :
    q.D ≤ cellCharge x r R.P - q.outside + R.twice +
      ∑ s ∈ q.steps, ((s.trial x).H - q.deficit s +
        2 * (if s.increase R = 0 then 0 else (s.trial x).b)) := by
  have hF := q.high_total hx
  have hn : 0 ≤ ∑ s ∈ q.steps, high R s :=
    sum_nonneg fun _ hs => (q.high_bounds hx hs).1
  have he : (∑ s ∈ q.steps, ((s.trial x).H - q.deficit s +
      2 * (if s.increase R = 0 then 0 else (s.trial x).b))) = ∑ s ∈ q.steps, q.finalMass s := by
    refine sum_congr rfl fun _ _ => ?_
    unfold deficit
    ring
  rw [he,D,q.missing_eq_total]
  unfold D at hd
  rw [q.missing_eq_total] at hd
  rw [max_eq_left (le_of_not_gt fun h => hd.not_ge (max_eq_right h.le).le)]
  unfold cellCharge
  split <;> linarith only [hF,hn]

/-- A removed pair's contribution to the incidence ledger. -/
def account (hx : x ∈ subtourLP n) (credit : Step n → ℝ) (s : Step n) : Incidence.Site :=
  if h : s ∈ q.steps then
    ⟨(s.trial x).b,s.increase R,if s.increase R = 0 then 0 else credit s,
      (s.trial x).H,q.deficit s,q.allocated s,high R s,fun he => ite_eq_left he,
      ((q.selected s h).site_terms hx).1,((q.selected s h).site_terms hx).2.1⟩
  else ⟨0,0,0,2,0,0,0,fun _ => rfl,le_rfl,le_rfl⟩

theorem step_nn (hx : x ∈ subtourLP n) (credit : Step n → ℝ) (hs : s ∈ q.steps) :
    0 ≤ (q.account hx credit s).allocated ∧
    (q.account hx credit s).allocated ≤ (q.account hx credit s).deficit := by
  rw [account,dite_eq_left hs]
  exact q.bounded hx hs

theorem theta (hx : x ∈ subtourLP n) (credit : Step n → ℝ) (hs : s ∈ q.steps) :
    (q.account hx credit s).b ≤ Incidence.paperRates.θ := by
  rw [account,dite_eq_left hs]
  exact (q.selected s hs).eligible.2.1

end Reservations.Bands.Region.Schedule
