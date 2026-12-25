import Reservations.PairIncidence
import Reservations.RegionMap

/-!
# The price of labels crossing two siblings after a merger
Every label whose ends are in two different children is charged at its
actual merge price. A high label contributes twice, once per orientation.
-/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Column
set_option maxHeartbeats 2400000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {i j : Fin n}
  {P Q : D.Region} {A B : Piece n} {e : Label n}

theorem off_label (sep : Disjoint A B) (he : e ∈ betweenEdges A B) : e ∈ edgeFinset n := by
  obtain ⟨i,hi,j,hj,rfl⟩ := (mem_filter.mp he).2
  exact mem_filter.mpr ⟨mem_univ _,mt Sym2.mk_isDiag_iff.mp
    (fun eq => disjoint_left.mp sep (eq ▸ hi) hj)⟩

theorem sibling_merge (hc : IsMetric c) (ha : A ∈ P.children) (hb : B ∈ P.children)
    (ne : A ≠ B) (he : e ∈ betweenEdges A B) :
    basePrice D.u (meetPrice c e) = P.price := by
  have hh := off_label (P.children_disjoint ha hb ne) he
  have dis := P.children_disjoint ha hb ne
  obtain ⟨ca,sa⟩ := P.mem_children.mp ha
  obtain ⟨cb,sb⟩ := P.mem_children.mp hb
  obtain ⟨t,ht,lo,_,eq⟩ := ceiling hc (D.positive P.level)
    ⟨c e,mem_image_of_mem c hh,ca.price dis he⟩
  have off : e ∉ withinCells (D.F P.level) := by
    intro h
    obtain ⟨C,_,hm⟩ := mem_biUnion.mp h
    obtain ⟨i,hi,j,hj,rfl⟩ := (mem_filter.mp he).2
    have h' := (mem_insideEdges.mp hm).2
    have same : D.Cell P.level (compVerts C) := ⟨C,rfl⟩
    exact disjoint_left.mp dis (same.mono ca le_rfl (h' i (Sym2.mem_mk_left i j)) hi
      (h' j (Sym2.mem_mk_right i j))) hj
  have on : e ∈ withinCells (D.F (P.level+1)) := by
    have upper := P.upper
    obtain ⟨C,hC⟩ := upper
    refine mem_biUnion.mpr ⟨C,mem_univ _,mem_insideEdges.mpr ⟨(mem_filter.mp hh).2,?_⟩⟩
    obtain ⟨i,hi,j,hj,rfl⟩ := (mem_filter.mp he).2
    intro k hk
    rw [← hC]
    rcases Sym2.mem_iff.mp hk with rfl|rfl
    · exact sa hi
    · exact sb hj
  apply at_price D
  · exact lo.trans (le_of_not_gt fun lt => off (by
      change e ∈ withinCells (low c (D.s P.level))
      rw [eq]
      exact (merge_iff hh ht).mpr lt))
  · exact lt_of_not_ge fun ge => (mem_filter.mp (meet_mem c hh)).2 (internal_mono c ge on)

def owners (P : D.Region) :=
  (edgeFinset n).filter fun e =>
    basePrice D.u (meetPrice c e) = P.price ∧ ∀ i ∈ e, i ∈ P.P

theorem separated_owners :
    (↑(univ : Finset D.Region) : Set D.Region).PairwiseDisjoint owners := by
  intro P _ Q _ ne
  refine disjoint_left.mpr fun e hp hq => ?_
  obtain ⟨_,eq,ep⟩ := mem_filter.mp hp
  obtain ⟨_,eq',eq₁⟩ := mem_filter.mp hq
  have lev := D.strict_price.injective (show D.s P.level = D.s Q.level from eq.symm.trans eq')
  induction e using Sym2.ind with
  | _ i j => exact disjoint_left.mp (Bands.Region.disjoint lev ne) (ep i (Sym2.mem_mk_left i j)) (eq₁ i (Sym2.mem_mk_left i j))

def links (P : D.Region) (A B : Piece n) :=
  if A = B then (∅ : Finset (Label n)) else betweenEdges A B \ D.F (P.level+1)

theorem link_test (h : e ∈ links P A B) :
    A ≠ B ∧ e ∈ betweenEdges A B ∧ e ∉ D.F (P.level+1) := by
  unfold links at h
  split at h
  · simp at h
  · exact ⟨by assumption,mem_sdiff.mp h⟩

theorem link_sum (ha : A ∈ P.children) (hb : B ∈ P.children) :
    P.above A B = ∑ e ∈ links P A B, x e := by
  unfold Bands.Region.above Bands.Region.mass Bands.Region.link links
  split
  · simp
  · rename_i ne
    rw [← sum_betweenEdges x (P.children_disjoint ha hb ne),
      ← sum_inter_add_sum_sdiff (betweenEdges A B) (D.F (P.level+1)) x]
    ring

theorem unique_neighbor (ha : A ∈ P.children) :
    (↑P.children : Set (Piece n)).PairwiseDisjoint (links P A) := by
  intro B hb C hC ne
  refine disjoint_left.mpr fun e hB hc => ?_
  obtain ⟨nB,mB,_⟩ := link_test hB
  obtain ⟨nC,mC,_⟩ := link_test hc
  obtain ⟨i,hi,j,hj,rfl⟩ := (mem_filter.mp mB).2
  rcases mem_betweenEdges_pair.mp mC with h|h
  · exact disjoint_left.mp (P.children_disjoint hb hC ne) hj h.2
  · exact disjoint_left.mp (P.children_disjoint ha hb nB) h.1 hj

def latePay (D : Bands c x) (e : Label n) :=
  late D.u (meetPrice c e) (c e) * x e

theorem latePay_nn (hc : IsMetric c) (hx : x ∈ subtourLP n) (he : e ∈ edgeFinset n) :
    0 ≤ latePay D e := by
  refine mul_nonneg ?_ (hx.1 e)
  unfold late
  split
  · exact base_nonneg (shift_ok D) (meet_nn hc he)
  · exact le_rfl

theorem incident (hc : IsMetric c) (ha : A ∈ P.children)
    (he : e ∈ P.children.biUnion (links P A)) :
    (e ∈ owners P ∩ cutEdges A) ∧ P.price*x e = latePay D e := by
  obtain ⟨B,hb,he⟩ := mem_biUnion.mp he
  obtain ⟨ne,hb',ho⟩ := link_test he
  have he' := off_label (P.children_disjoint ha hb ne) hb'
  have eq := sibling_merge hc ha hb ne hb'
  have le : (mu:ℝ)*P.price ≤ c e := by
    change (mu:ℝ)*D.s P.level ≤ c e
    rw [← D.upper]
    exact le_of_not_gt fun lt => ho (mem_filter.mpr ⟨he',lt⟩)
  refine ⟨?_,by rw [latePay,late,eq,ite_eq_left le]⟩
  obtain ⟨i,hi,j,hj,rfl⟩ := (mem_filter.mp hb').2
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨he',eq,?_⟩,
    mem_cutEdges_pair.mpr (.inl ⟨hi,disjoint_left.mp (P.children_disjoint ha hb ne).symm hj⟩)⟩
  intro k hk
  rcases Sym2.mem_iff.mp hk with rfl|rfl
  · exact (P.mem_children.mp ha).2 hi
  · exact (P.mem_children.mp hb).2 hj

theorem child_above (hc : IsMetric c) (hx : x ∈ subtourLP n) (ha : A ∈ P.children) :
    P.price * P.up A ≤ ∑ e ∈ owners P ∩ cutEdges A, latePay D e := by
  let S := P.children.biUnion (links P A)
  have sub : S ⊆ owners P ∩ cutEdges A := fun _ he => (incident hc ha he).1
  calc
    _ = P.price * ∑ e ∈ S, x e := by
      unfold S
      rw [sum_biUnion (unique_neighbor ha)]
      exact congrArg _ (sum_congr rfl fun B hb => link_sum ha hb)
    _ = ∑ e ∈ S, latePay D e := by
      rw [mul_sum]
      exact sum_congr rfl fun e he => (incident hc ha he).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun e h _ =>
      latePay_nn hc hx (mem_filter.mp (mem_inter.mp h).1).1

theorem one_child (P : D.Region) (i : Fin n) {b : ℝ} (hb : 0 ≤ b) :
    (∑ A ∈ P.children, if i ∈ A then b else 0) ≤ b := by
  by_cases h : ∃ A ∈ P.children, i ∈ A
  · obtain ⟨A,ha,hi⟩ := h
    rw [sum_eq_single_of_mem A ha,ite_eq_left hi]
    intro B hB ne
    exact ite_eq_right (disjoint_left.mp (P.children_disjoint ha hB ne.symm) hi)
  push Not at h
  exact (sum_eq_zero fun A ha => ite_eq_right (h A ha)).trans_le hb

theorem region_above (hc : IsMetric c) (hx : x ∈ subtourLP n) (P : D.Region) :
    P.price * P.twice ≤ 2 * ∑ e ∈ owners P, latePay D e := by
  rw [Bands.Region.twice,mul_sum]
  refine (sum_le_sum fun A ha => child_above hc hx ha).trans ?_
  simp_rw [← filter_mem_eq_inter,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun e he => ?_
  have h := latePay_nn (D := D) hc hx (mem_filter.mp he).1
  induction e using Sym2.ind with
  | _ i j =>
    rw [two_mul]
    refine le_trans ?_ (add_le_add (one_child P i h) (one_child P j h))
    rw [← sum_add_distrib]
    refine sum_le_sum fun A _ => ?_
    simp only [mem_cutEdges_pair]
    split_ifs <;> first | linarith only [h] | tauto

theorem above_bound (hc : IsMetric c) (hx : x ∈ subtourLP n) (D : Bands c x) :
    Bands.Schedules.aboveMass (d := D) ≤ missingMass c x D.u := by
  unfold Bands.Schedules.aboveMass
  refine (sum_le_sum fun P _ => region_above hc hx P).trans ?_
  rw [← mul_sum,← sum_biUnion separated_owners]
  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
    (fun e he _ => latePay_nn hc hx he)) (by norm_num)
  intro e he
  obtain ⟨P,_,hp⟩ := mem_biUnion.mp he
  exact (mem_filter.mp hp).1

end Reservations.Grid
