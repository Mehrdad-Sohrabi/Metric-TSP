import Reservations.PairCapacity

/-!
# The primary allocations of Section 4
At each end pay from exterior and above-interval incidences first. Spread
any remaining demand proportionately among eligible earlier contacts.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1200000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {s t : Step n} {A B : Piece n} (q : Schedule R R.children)

def need (R : Region d) (s : Step n) :=
  if s.increase R = 0 then (s.trial x).b else 0

def liquid (R : Region d) (s : Step n) (A : Piece n) :=
  R.outer A + R.up A - R.above s.U s.V

def fraction (s : Step n) (A : Piece n) :=
  max 0 (need R s - liquid R s A) / q.prior s A

def part (s t : Step n) (A : Piece n) :=
  if s.live ⊆ t.rest then q.fraction s A * R.load t A else 0

def allocated (t : Step n) := ∑ s ∈ q.steps, (q.part s t s.U + q.part s t s.V)

def finalMass (t : Step n) := ∑ A ∈ q.final, R.load t A

def deficit (t : Step n) := (t.trial x).H +
  2*(if t.increase R = 0 then 0 else (t.trial x).b) - q.finalMass t

theorem high_le (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) (ha : A ∈ s.ends) :
    R.above s.U s.V ≤ R.up A := by
  have h := q.selected s hs
  have hu := h.sub h.left
  have hv := h.sub h.right
  rcases mem_insert.mp ha with rfl|ha
  · exact single_le_sum (fun B hb => R.above_nn hx hu hb) hv
  · rw [mem_singleton.mp ha,R.above_symm]
    exact single_le_sum (fun B hb => R.above_nn hx hv hb) hu

theorem funds (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) (ha : A ∈ s.ends) :
    0 ≤ liquid R s A ∧ need R s ≤ liquid R s A + q.prior s A := by
  have h := q.selected s hs
  have hp : 0 ≤ liquid R s A := by
    unfold liquid
    linarith only [q.high_le hx hs ha,R.outer_nn hx A]
  refine ⟨hp,?_⟩
  unfold need
  split
  · rename_i hz
    unfold liquid above
    rw [mass,ite_eq_right h.adj.ne]
    linarith only [q.cut_at hs ha,h.primary_bound hx hz ha]
  · exact add_nonneg hp (q.prior_nn hx _ _)

theorem fraction_ok (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) (ha : A ∈ s.ends) :
    0 ≤ q.fraction s A ∧ q.fraction s A ≤ 1 ∧
      q.fraction s A * q.prior s A = max 0 (need R s - liquid R s A) := by
  have h := (q.funds hx hs ha).2
  have hh := q.prior_nn hx s A
  have hb : max 0 (need R s - liquid R s A) ≤ q.prior s A :=
    max_le hh (sub_le_iff_le_add'.mpr h)
  unfold fraction
  rcases hh.eq_or_lt with he|he
  · rw [← he] at hb ⊢
    rw [le_antisymm hb (le_max_left _ _)]
    norm_num
  exact ⟨div_nonneg (le_max_left _ _) hh,(div_le_one he).mpr hb,div_mul_cancel₀ _ he.ne'⟩

theorem part_valid (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) (ha : A ∈ s.ends) (t : Step n) :
    0 ≤ q.part s t A ∧ q.part s t A ≤ (if s.live ⊆ t.rest then R.load t A else 0) := by
  obtain ⟨ha,hb,-⟩ := q.fraction_ok hx hs ha
  unfold part
  split
  · exact ⟨mul_nonneg ha (R.load_nn hx _ _),mul_le_of_le_one_left (R.load_nn hx _ _) hb⟩
  · exact ⟨le_rfl,le_rfl⟩

theorem part_sum (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) (ha : A ∈ s.ends) :
    (∑ t ∈ q.steps, q.part s t A) = max 0 (need R s - liquid R s A) := by
  rw [← (q.fraction_ok hx hs ha).2.2,prior,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  unfold part
  split <;> simp

theorem at_most_theta (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) (ha : A ∈ s.ends) :
    (∑ t ∈ q.steps, q.part s t A) ≤ Incidence.paperPolicy.θ := by
  rw [q.part_sum hx hs ha]
  have h : need R s ≤ Incidence.paperPolicy.θ := by
    unfold need
    split
    · exact (q.selected s hs).eligible.2.1
    · exact Incidence.paperPolicy.theta_nn
  exact max_le Incidence.paperPolicy.theta_nn (by linarith only [h,(q.funds hx hs ha).1])

theorem bounded (hx : x ∈ subtourLP n) (ht : t ∈ q.steps) :
    0 ≤ q.allocated t ∧ q.allocated t ≤ q.deficit t := by
  have hu (s : Step n) : s.U ∈ s.ends := mem_insert_self _ _
  have hv (s : Step n) : s.V ∈ s.ends := mem_insert_of_mem (mem_singleton_self _)
  refine ⟨sum_nonneg fun s hs => add_nonneg (q.part_valid hx hs (hu s) t).1
    (q.part_valid hx hs (hv s) t).1,?_⟩
  have h := q.capacity hx ht
  rw [future,q.rest_partition ht (R.load t)] at h
  unfold deficit finalMass
  refine le_trans ?_ (le_sub_iff_add_le'.mpr h)
  refine sum_le_sum fun s hs => ?_
  refine (add_le_add (q.part_valid hx hs (hu s) t).2 (q.part_valid hx hs (hv s) t).2).trans_eq ?_
  split <;> simp

def outside := ∑ s ∈ q.steps, (R.outer s.U + R.outer s.V)
def high (R : Region d) (s : Step n) := R.up s.U + R.up s.V - R.above s.U s.V

theorem high_bounds (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) :
    0 ≤ high R s ∧ high R s ≤ R.up s.U + R.up s.V := by
  have h := q.selected s hs
  unfold high
  exact ⟨sub_nonneg.mpr ((q.high_le hx hs (mem_insert_self _ _ : s.U ∈ s.ends)).trans
    (le_add_of_nonneg_right (R.up_nn hx (h.sub h.right)))),
    sub_le_self _ (R.above_nn hx (h.sub h.left) (h.sub h.right))⟩

theorem allocation_bound (hx : x ∈ subtourLP n) :
    2*(∑ s ∈ q.steps, need R s) ≤ q.outside + R.twice + ∑ t ∈ q.steps, q.allocated t := by
  have h (s) (hs : s ∈ q.steps) :
      2 * need R s ≤ (R.outer s.U + R.outer s.V) + (R.up s.U + R.up s.V) +
      ∑ t ∈ q.steps, (q.part s t s.U + q.part s t s.V) := by
    have hu : s.U ∈ s.ends := mem_insert_self _ _
    have hv : s.V ∈ s.ends := mem_insert_of_mem (mem_singleton_self _)
    rw [sum_add_distrib,q.part_sum hx hs hu,q.part_sum hx hs hv]
    have h₁ := le_max_right 0 (need R s - liquid R s s.U)
    have h₂ := le_max_right 0 (need R s - liquid R s s.V)
    have h' := q.selected s hs
    unfold liquid at *
    linarith only [h₁,h₂,R.above_nn hx (h'.sub h'.left) (h'.sub h'.right)]
  have hh := sum_le_sum h
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_comm (s := q.steps) (t := q.steps)] at hh
  have hnn : 0 ≤ ∑ A ∈ q.final, R.up A := sum_nonneg fun A ha => R.up_nn hx (q.final_sub ha)
  unfold outside twice allocated
  rw [q.decompose R.up]
  linarith only [hh,hnn]

theorem outside_bound (hx : x ∈ subtourLP n) :
    q.outside ≤ ∑ s ∈ q.steps, ((s.trial x).H + 2*(s.trial x).b) := by
  refine sum_le_sum fun s hs => ?_
  have hu : s.U ∈ s.ends := mem_insert_self _ _
  have hv : s.V ∈ s.ends := mem_insert_of_mem (mem_singleton_self _)
  have nn (A) : 0 ≤ ∑ B ∈ s.rest, R.link A B := sum_nonneg fun _ _ => R.link_nn hx _ _
  linarith only [((q.selected s hs).site_terms hx).2.2,q.room hx hs hu,q.room hx hs hv,
    q.prior_nn hx s s.U,q.prior_nn hx s s.V,nn s.U,nn s.V]

end Reservations.Bands.Region.Schedule
