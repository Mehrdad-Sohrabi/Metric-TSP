import RecursiveTSP.GridExposure
import RecursiveTSP.Usable

/-!
# The failed pair test at ordinary vertices

After termination, every usable edge at an ordinary vertex gives a
candidate ordered removal. The component left after deleting the
endpoints contains all other surviving neighbors. Equation (22) follows
from failure of that removal, and forces usable degree exactly two.
-/
noncomputable section
namespace RecursiveTSP.Price.Grid.Region.Schedule
open TSPGap Finset Classical Exposure

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} {R : Region d}
  (q : Schedule R R.children) {U V : Shore n} {J : Finset (Shore n)}

/-- The original interval graph may have extra neighbors that were removed.
The charge at U only needs to exclude its current neighbors other than V. -/
theorem other_bound (hx : x ∈ subtourLP n) (hu : U ∈ q.survive)
    {C : Finset (Shore n)} (hc : (q.neighbors U).erase V ⊆ C) :
    (Step.mk q.final U V C).b x ≤ q.loss U := by
  rw [q.loss_eq (q.survive_sub hu)]
  unfold Step.b Step.forbidden
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => hx.1 _)
  intro e he
  obtain ⟨hf,hv⟩ := mem_sdiff.mp he
  obtain ⟨hu',hn⟩ := mem_sdiff.mp hf
  refine mem_sdiff.mpr ⟨hu',?_⟩
  intro h
  obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp h).2
  obtain ⟨A,hA,hba⟩ := mem_biUnion.mp hb
  by_cases he : A = V
  · exact hv (mem_filter.mpr ⟨mem_univ _,a,ha,b,he ▸ hba,rfl⟩)
  exact hn (mem_filter.mpr ⟨mem_univ _,a,ha,b,
    mem_biUnion.mpr ⟨A,hc (mem_erase.mpr ⟨he,hA⟩),hba⟩,rfl⟩)

theorem usable_step (hj : J ⊆ q.survive) (hb : Biconnected R.graph J)
    (hu : U ∈ J) (hn : q.neighbors U ⊆ J) (hv : V ∈ usable R.graph J U) :
    ∃ C, (Step.mk q.final U V C).Available R ∧ (q.neighbors U).erase V ⊆ C := by
  obtain ⟨hvJ,hadj,hc⟩ := mem_usable.mp hv
  obtain ⟨W,hw⟩ := hb.third hu hvJ hadj.ne
  let L := (q.final.erase U).erase V
  let C := component R.graph (q.final.erase U) V W
  have hs : J ⊆ q.final := hj.trans (filter_subset _ _)
  have hl : (J.erase U).erase V ⊆ L := by
    intro A ha
    obtain ⟨hv,ha⟩ := mem_erase.mp ha
    exact mem_erase.mpr ⟨hv,mem_erase.mpr ⟨(mem_erase.mp ha).1,hs (mem_erase.mp ha).2⟩⟩
  have hC : (J.erase U).erase V ⊆ C := fun A ha =>
    mem_component.mpr ⟨hl ha,(hc W hw A ha).mono (remaining_mono _ hl)⟩
  obtain ⟨B,hB,heB,-⟩ := hb.touch hu hvJ hadj.ne hw
  rw [erase_right_comm] at hw
  obtain ⟨A,hA,heA,-⟩ := hb.touch hvJ hu hadj.ne.symm hw
  rw [erase_right_comm] at hA
  refine ⟨C,⟨q.final_sub,hs hu,hs hvJ,hadj,⟨W,hl (by rwa [erase_right_comm]),rfl⟩,
    ⟨B,hC hB,heB⟩,⟨A,hC hA,heA⟩⟩,?_⟩
  intro D hD
  obtain ⟨hd,hD'⟩ := mem_erase.mp hD
  exact hC (mem_erase.mpr ⟨hd,mem_erase.mpr ⟨(q.neighbors_mem hD').2.ne.symm,hn hD'⟩⟩)

/-- Equation (22) and the lower bound on the edge mass. -/
theorem ordinary_estimate (hx : x ∈ subtourLP n)
    (hj : J ⊆ q.survive) (hb : Biconnected R.graph J)
    (hu : U ∈ J) (hn : q.neighbors U ⊆ J)
    (he : cutSum x U - 2 ≤ 0.2) (hl : q.loss U ≤ 0.013)
    (hv : V ∈ usable R.graph J U) :
    1 - pairSum x U V < 0.006 + 1.012 * q.loss U +
      0.003 * ((cutSum x U - 2) + (cutSum x V - 2)) ∧
    0.8 < pairSum x U V := by
  obtain ⟨C,ha,hC⟩ := q.usable_step hj hb hu hn hv
  have hv' := hj (mem_usable.mp hv).1
  have h := q.failed ha rfl (q.other_bound hx (hj hu) hC) hl he (mem_filter.mp hv').2
  change 1 - (∑ e ∈ betweenEdges U V, x e) < _ ∧ 0.8 < (∑ e ∈ betweenEdges U V, x e) at h
  rw [sum_betweenEdges x (Step.disjoint_uv ha)] at h
  exact h

theorem ordinary_degree (hx : x ∈ subtourLP n)
    (hj : J ⊆ q.survive) (hb : Biconnected R.graph J)
    (hu : U ∈ J) (hn : q.neighbors U ⊆ J)
    (he : cutSum x U - 2 ≤ 0.2) (hl : q.loss U ≤ 0.013) :
    (usable R.graph J U).card = 2 := by
  refine le_antisymm (heavy_degree ?_ he) (hb.two hu)
  have hs : usable R.graph J U ⊆ q.neighbors U := by
    intro A ha
    exact mem_filter.mpr ⟨hj (mem_usable.mp ha).1,(mem_usable.mp ha).2.1⟩
  have hm : ∑ V ∈ usable R.graph J U, pairSum x U V ≤
      ∑ V ∈ q.neighbors U, pairSum x U V :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => pairSum_nonneg hx.1 _ _)
  have hh : 0.8 * (usable R.graph J U).card ≤ ∑ V ∈ usable R.graph J U, pairSum x U V := by
    rw [mul_comm,← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun _ hv => (q.ordinary_estimate hx hj hb hu hn he hl hv).2.le
  have hnn := q.loss_nn hx (hj hu)
  change 0 ≤ cutSum x U - ∑ V ∈ q.neighbors U, pairSum x U V at hnn
  linarith only [hh,hm,hnn]

end RecursiveTSP.Price.Grid.Region.Schedule
