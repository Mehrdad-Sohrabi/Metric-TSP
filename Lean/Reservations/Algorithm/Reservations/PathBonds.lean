import Reservations.PathCycleQuote

/-! # Mass sums at each vertex of a residual block -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {T B : Labels q.final.card} {e : Label q.final.card} {i j : Fin q.final.card}

def bond (H : Labels q.final.card) (U V : Piece n) :=
  if (q.indexed H).Adj U V then pairSum x U V else 0

def reception (H : Labels q.final.card) (U : Piece n) := ∑ V ∈ q.final, q.bond H U V

theorem bond_nn (hx : x ∈ subtourLP n) (H U V) : 0 ≤ q.bond H U V :=
  ite_nonneg (pairSum_nonneg hx.1 _ _) le_rfl

theorem reception_nn (hx : x ∈ subtourLP n) (H U) : 0 ≤ q.reception H U :=
  sum_nonneg fun _ _ => q.bond_nn hx ..

theorem reception_subset (hx : x ∈ subtourLP n) (H T : Labels q.final.card) (U)
    (hs : ∀ V ∈ q.final, (q.indexed H).Adj U V → (q.indexed T).Adj U V) :
    q.reception H U ≤ q.reception T U := by
  apply sum_le_sum
  intro V hv
  by_cases h : (q.indexed H).Adj U V
  · simp only [bond,ite_eq_left h,ite_eq_left (hs V hv h),le_refl]
  rw [bond,ite_eq_right h]
  exact q.bond_nn hx ..

theorem reception_full (U) : q.reception q.F U = cutSum x U - q.loss U ∨ U ∉ q.final := by
  by_cases h : U ∈ q.final
  · left
    obtain ⟨i,rfl⟩ := q.U_onto h
    rw [loss,sub_sub_cancel,reception,sum_filter]
    apply sum_congr rfl
    intro V hv
    obtain ⟨j,rfl⟩ := q.U_onto hv
    have he : (q.indexed q.F).Adj (q.U i) (q.U j) ↔ R.graph.Adj (q.U i) (q.U j) :=
      ⟨fun h => q.indexed_le Subset.rfl h,fun h => q.adj_of_mem Subset.rfl (q.mem_F.mpr h)⟩
    simp [bond,he]
  exact .inr h

theorem reception_total (hs : H ⊆ q.F) :
    (∑ U ∈ q.final, q.reception H U) = 2 * ∑ e ∈ H, Incidence.mass x q.U e := by
  let f := fun e => if e ∈ H then Incidence.mass x q.U e else 0
  have h : (∑ e ∈ insideEdges univ, f e) = ∑ e ∈ H, Incidence.mass x q.U e := by
    unfold f
    rw [insideEdges_univ,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hs.trans q.F_sub)]
  rw [← h,Incidence.double_mass,← q.reindex (q.reception H)]
  refine sum_congr rfl fun i _ => ?_
  rw [reception,← q.reindex (q.bond H (q.U i))]
  have eq (j) : q.bond H (q.U i) (q.U j) = f s(i,j) := by
    have hm : (q.indexed H).Adj (q.U i) (q.U j) ↔ s(i,j) ∈ H :=
      ⟨fun h => (edgeGraph_adj.mp (q.indexed_adj.mp h)).1,q.adj_of_mem hs⟩
    simp only [bond,f,hm]
    rfl
  have hn : s(i,i) ∉ H := fun he => (q.mem_F.mp (hs he)).ne rfl
  rw [sum_congr rfl fun j _ => eq j,← add_sum_erase _ _ (mem_univ i)]
  simp [f,hn]

theorem reception_block (hj : J ⊆ q.final) (hs : H ⊆ q.blockEdges J) :
    (∑ U ∈ J, q.reception H U) = 2 * ∑ e ∈ H, Incidence.mass x q.U e := by
  rw [← q.reception_total (hs.trans (q.block_sub _))]
  refine sum_subset hj ?_
  intro U _ hn
  apply sum_eq_zero
  intro V _
  exact ite_eq_right (fun h => hn (q.indexed_local hs h).1)

theorem reception_local (hj : J ⊆ q.final) (hs : H ⊆ q.blockEdges J) (U) :
    q.reception H U = ∑ V ∈ J, q.bond H U V := by
  symm
  refine sum_subset hj ?_
  intro V _ hn
  exact ite_eq_right (fun h => hn (q.indexed_local hs h).2)

end Reservations.Bands.Region.Schedule
