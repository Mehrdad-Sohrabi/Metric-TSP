import Reservations.PathCycleSpan

/-! # A cut inequality for the rank of a selected set of residual links -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {T B : Labels q.final.card} {e : Label q.final.card} {i j : Fin q.final.card}

def topExtra (R : Region d) : ℝ := if R.P = univ then 2 else 0
def survivingExcess := ∑ U ∈ q.final, (cutSum x U - 2)

theorem topExtra_nn (R : Region d) : 0 ≤ topExtra R := ite_nonneg (by norm_num) le_rfl

theorem leftover (hx : x ∈ subtourLP n) :
    2 ≤ cutSum x (univ.biUnion q.U) + topExtra R := by
  by_cases hp : R.P = univ
  · rw [topExtra,ite_eq_left hp]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => hx.1 _)
  rw [topExtra,ite_eq_right hp,add_zero]
  obtain ⟨U,hu⟩ := q.final_nonempty
  obtain ⟨i,rfl⟩ := q.U_onto hu
  obtain ⟨a,ha⟩ := (R.mem_children.mp (q.final_sub hu)).1.nonempty
  refine hx.2.2 _ ⟨a,mem_biUnion.mpr ⟨i,mem_univ _,ha⟩⟩ fun he => hp ?_
  apply univ_subset_iff.mp
  intro v hv
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp (he.symm ▸ hv : v ∈ univ.biUnion q.U)
  exact (R.mem_children.mp (q.final_sub (q.U_mem _))).2 hj

theorem link_rank (hx : x ∈ subtourLP n) (hs : H ⊆ q.F) :
    2 * (∑ e ∈ H, Incidence.mass x q.U e) ≤ 2*((q.final.card:ℝ) - numComp H) +
      q.survivingExcess + topExtra R := by
  have hd (i j) (h : i ≠ j) :=
    R.children_disjoint (q.final_sub (q.U_mem i)) (q.final_sub (q.U_mem j))
      (fun h' => h (q.U_inj h'))
  have hn (i) := (R.mem_children.mp (q.final_sub (q.U_mem i))).1.nonempty
  have hz (e : Label q.final.card) : 0 ≤ Incidence.mass x q.U e := by
    induction e using Sym2.ind
    exact pairSum_nonneg hx.1 _ _
  rw [survivingExcess,← q.reindex]
  rcases lt_or_ge 1 (numComp H) with h|h
  · have hh := RecursiveTSP.Price.defective_rank (hs.trans q.F_sub) h
      (Incidence.mass x q.U) (fun i => cutSum x (q.U i)-2) hz
      (Incidence.cut_rank hx q.U hn hd)
    linarith only [hh,topExtra_nn R]
  have hf : H ⊆ insideEdges univ := by rw [insideEdges_univ]; exact hs.trans q.F_sub
  have hu := sum_le_sum_of_subset_of_nonneg hf (f := Incidence.mass x q.U)
    (fun e _ _ => hz e)
  have hc := Incidence.cut_partition x q.U hd univ
  have h' : (numComp H : ℝ) ≤ 1 := by exact_mod_cast h
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [hu,hc,h',q.leftover hx]

theorem cycle_cap (hx : x ∈ subtourLP n) (hq : q.Full) :
    q.cyclePrice + q.innerRefund ≤ 3*q.QC + (∑ U ∈ q.final, q.heavyInc U) +
      q.survivingExcess + topExtra R := by
  linarith only [q.capture_total hx hq,q.link_rank hx q.liftLinks_sub,q.span_rank]

end Reservations.Bands.Region.Schedule
