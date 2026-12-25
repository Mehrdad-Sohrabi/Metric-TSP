import Reservations.PairBridge

/-!
# Child-by-child mass decomposition
An interval adjacency includes all labels between the two children for
the residual deficit calculation. Allocations use only the labels whose
own prices lie in the interval.
-/
noncomputable section
namespace Reservations.Bands.Region
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1250000

variable {n : ℕ} {c x : Vec n} {d : Bands c x}
  (R : Region d) {A B : Piece n} {S : Finset (Piece n)}

def outer (A : Piece n) := pairSum x A R.Pᶜ
def mass (A B : Piece n) := if A = B then (0:ℝ) else pairSum x A B
-- Keep the weight argument explicit in this diagonal-free sum.
def link (A B : Piece n) := if A = B then (0:ℝ) else
  ∑ e ∈ betweenEdges A B ∩ d.F (R.level+1), x e

def above (A B : Piece n) := mass (x := x) A B - R.link A B
def up (A : Piece n) := ∑ B ∈ R.children, R.above A B
def twice := ∑ A ∈ R.children, R.up A

theorem link_symm (A B : Piece n) : R.link A B = R.link B A := by
  unfold link
  rw [swap_between]
  by_cases h : A = B
  · subst B; rfl
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]

theorem above_symm (A B : Piece n) : R.above A B = R.above B A := by
  unfold above mass
  rw [pairSum_comm,R.link_symm]
  by_cases h : A = B
  · subst B; rfl
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]

theorem link_nn (hx : x ∈ subtourLP n) (A B : Piece n) : 0 ≤ R.link A B := by
  unfold link
  split
  · exact le_rfl
  · exact sum_nonneg fun _ _ => hx.1 _

theorem diagonal (A : Piece n) : R.link A A = 0 := by simp [link]

theorem link_zero (h : ¬ R.graph.Adj A B) : R.link A B = 0 := by
  unfold link
  split
  · rfl
  · rename_i hn
    exact sum_eq_zero fun e he => (h ⟨hn,e,he⟩).elim

theorem link_le (hx : x ∈ subtourLP n) (ha : A ∈ R.children) (hb : B ∈ R.children) :
    R.link A B ≤ mass (x := x) A B := by
  unfold link mass
  split
  · exact le_rfl
  · rename_i hn
    exact (Schedules.mass_sub hx inter_subset_left).trans_eq
      (sum_betweenEdges x (R.children_disjoint ha hb hn))

theorem above_nn (hx : x ∈ subtourLP n) (ha : A ∈ R.children) (hb : B ∈ R.children) :
    0 ≤ R.above A B := sub_nonneg.mpr (R.link_le hx ha hb)

theorem up_nn (hx : x ∈ subtourLP n) (ha : A ∈ R.children) :
    0 ≤ R.up A := sum_nonneg fun _ hb => R.above_nn hx ha hb

theorem outer_nn (hx : x ∈ subtourLP n) (A) : 0 ≤ R.outer A := pairSum_nonneg hx.1 _ _

theorem union_mass (A : Piece n) (hs : S ⊆ R.children) :
    (∑ B ∈ S, pairSum x A B) = pairSum x A (S.biUnion id) := by
  have hd : (S : Set _).PairwiseDisjoint id :=
    fun _ ha _ hb h => R.children_disjoint (hs ha) (hs hb) h
  unfold pairSum
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (sum_biUnion hd).symm

theorem all_outer : (∑ A ∈ R.children, R.outer A) = cutSum x R.P := by
  have he : R.children.biUnion id = R.P := by
    ext v
    rw [mem_biUnion]
    exact ⟨fun ⟨A,ha,h⟩ => (R.mem_children.mp ha).2 h,R.children_cover⟩
  have hh := R.union_mass R.Pᶜ (show R.children ⊆ R.children from Subset.rfl)
  rw [he] at hh
  rw [cutSum_eq_pairSum,pairSum_comm,← hh]
  exact sum_congr rfl fun _ _ => pairSum_comm x _ _

theorem split (ha : A ∈ R.children) :
    cutSum x A = R.outer A + R.up A + ∑ B ∈ R.children, R.link A B := by
  have he : Aᶜ = R.Pᶜ ∪ (R.children.erase A).biUnion id := by
    ext v
    rw [mem_compl,mem_union,mem_compl,mem_biUnion]
    constructor
    · intro h
      by_cases hp : v ∈ R.P
      · obtain ⟨B,hb,hv⟩ := R.children_cover hp
        exact .inr ⟨B,mem_erase.mpr ⟨fun he => h (he ▸ hv),hb⟩,hv⟩
      · exact .inl hp
    · rintro (h|⟨B,hb,hv⟩) hv'
      · exact h ((R.mem_children.mp ha).2 hv')
      obtain ⟨hne,hb⟩ := mem_erase.mp hb
      exact disjoint_left.mp (R.children_disjoint hb ha hne) hv hv'
  have hd : Disjoint R.Pᶜ ((R.children.erase A).biUnion id) := by
    refine disjoint_left.mpr fun v hv hv' => ?_
    obtain ⟨B,hb,h⟩ := mem_biUnion.mp hv'
    exact mem_compl.mp hv ((R.mem_children.mp (mem_erase.mp hb).2).2 h)
  have hm : (∑ B ∈ R.children, mass (x := x) A B) =
      ∑ B ∈ R.children.erase A, pairSum x A B := by
    rw [← add_sum_erase R.children (mass (x := x) A) ha]
    have hh : mass (x := x) A A = 0 := by simp [mass]
    rw [hh,zero_add]
    refine sum_congr rfl fun B hb => ?_
    exact ite_eq_right (mem_erase.mp hb).1.symm
  rw [cutSum_eq_pairSum,he,pairSum_union_right _ _ hd,up]
  simp only [above,sum_sub_distrib,hm,R.union_mass A (erase_subset _ _)]
  unfold outer
  ring

end Reservations.Bands.Region
