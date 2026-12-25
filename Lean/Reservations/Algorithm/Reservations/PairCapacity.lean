import Reservations.PairTimeline

/-!
# Capacity of incoming and outgoing interval allocations
The only use of optimality here is comparison with the reverse
orientation of the same pair and principal component.
-/
noncomputable section
namespace Reservations.Bands.Region
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1200000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {s t : Step n} {A B : Piece n}

def load (R : Region d) (s : Step n) (A : Piece n) := R.link s.U A + R.link s.V A

theorem load_nn (R : Region d) (hx : x ∈ subtourLP n) (s : Step n) (A : Piece n) :
    0 ≤ R.load s A := add_nonneg (R.link_nn hx _ _) (R.link_nn hx _ _)

namespace Step

theorem Choice.dual (h : s.Choice R) (ha : A ∈ s.ends) :
    pairSum x A (s.C.biUnion id) ≤ cutSum x A - pairSum x s.U s.V - (s.trial x).b := by
  rcases mem_insert.mp ha with rfl | ha
  · simp only [trial,Incidence.attempt,Incidence.outsideMass]; linarith
  rw [mem_singleton.mp ha]
  let t : Step n := ⟨s.live,s.V,s.U,s.C⟩
  have hs : ∃ a ∈ (s.live.erase s.V).erase s.U,
      s.C = Exposure.component R.graph (s.live.erase s.V) s.U a := by
    unfold Exposure.component
    rw [erase_right_comm]
    exact h.comp
  have ht : t.Available R := ⟨h.sub,h.right,h.left,h.adj.symm,hs,h.touchV,h.touchU⟩
  have hh := h.optimal t rfl ht (pair_comm _ _)
  simp only [t,trial,Incidence.Trial.z,Incidence.attempt,Incidence.outsideMass] at hh ⊢
  linarith only [hh]

theorem Choice.primary_bound (h : s.Choice R) (hx : x ∈ subtourLP n) (hz : s.increase R = 0)
    (ha : A ∈ s.ends) :
    (∑ B ∈ s.rest, R.link A B) ≤ cutSum x A - pairSum x s.U s.V - (s.trial x).b := by
  have hc := h.toAvailable.C_sub
  have he : (∑ B ∈ s.C, R.link A B) = ∑ B ∈ s.rest, R.link A B := by
    refine sum_subset hc fun B hb hn => R.link_zero ?_
    exact fun he => hn (h.toAvailable.single hz hb ha he.symm)
  rw [← he]
  refine le_trans ?_ (h.dual ha)
  rw [← R.union_mass A (hc.trans (s.rest_sub.trans h.sub))]
  refine sum_le_sum fun B hb => ?_
  have hne : A ≠ B := fun he => disjoint_left.mp s.disjoint_ends (he ▸ ha) (hc hb)
  have hh := R.link_le hx (h.sub (ends_sub h.toAvailable ha)) (h.sub (s.rest_sub (hc hb)))
  rw [mass,ite_eq_right hne] at hh
  exact hh

theorem Choice.site_terms (h : s.Choice R) (hx : x ∈ subtourLP n) :
    2 ≤ (s.trial x).H ∧ 0 ≤ (s.trial x).b ∧
    cutSum x s.U + cutSum x s.V - 2*pairSum x s.U s.V =
      (s.trial x).H + 2*(s.trial x).b := by
  have h₁ : 0 ≤ (s.trial x).z := Incidence.paperPolicy.nonneg.trans
    ((Incidence.paperPolicy.threshold_min _).trans h.eligible.2.2)
  have hu : 0 ≤ (s.trial x).left := R.child_excess hx (h.sub h.left)
  have hv : 0 ≤ (s.trial x).right := R.child_excess hx (h.sub h.right)
  refine ⟨by unfold Incidence.Trial.H; linarith only [h₁,hu,hv],?_,?_⟩
  · have hp : 0 ≤ s.b x := sum_nonneg (fun e _ => hx.1 _)
    have hu' : betweenEdges s.U (s.C.biUnion id) ⊆ cutEdges s.U := by
      intro e he
      obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
      exact mem_cutEdges_pair.mpr (.inl ⟨hu,disjoint_left.mp h.toAvailable.leftC.symm hv⟩)
    rw [b,sum_sdiff_eq_sub h.toAvailable.forbidden_sub,forbidden,
      sum_sdiff_eq_sub hu',sum_betweenEdges x h.toAvailable.leftC,
      sum_betweenEdges x (disjoint_uv h.toAvailable)] at hp
    change 0 ≤ cutSum x s.U - pairSum x s.U (s.C.biUnion id) - pairSum x s.U s.V at hp
    simp only [trial,Incidence.attempt,Incidence.outsideMass]
    linarith only [hp]
  · simp only [trial,Incidence.attempt,Incidence.Trial.H,Incidence.Trial.z]
    ring

end Step
namespace Schedule
variable (q : Schedule R R.children)

def prior (s : Step n) (A : Piece n) :=
  ∑ t ∈ q.steps, if s.live ⊆ t.rest then R.load t A else 0

theorem prior_nn (hx : x ∈ subtourLP n) (s : Step n) (A : Piece n) : 0 ≤ q.prior s A :=
  sum_nonneg fun _ _ => by split; exact R.load_nn hx _ _; exact le_rfl

theorem cut_at (hs : s ∈ q.steps) (ha : A ∈ s.ends) :
    cutSum x A = R.outer A + R.up A + q.prior s A +
      (∑ B ∈ s.rest, R.link A B) + R.link s.U s.V := by
  have hh := q.live_partition hs (R.link A)
  have h1 : R.link A s.U + R.link A s.V = R.link s.U s.V := by
    rcases mem_insert.mp ha with rfl | h
    · rw [R.diagonal,zero_add]
    · rw [mem_singleton.mp h,R.diagonal,add_zero,R.link_symm]
  have h2 : q.prior s A =
      ∑ t ∈ q.steps, if s.live ⊆ t.rest then R.link A t.U + R.link A t.V else 0 := by
    refine sum_congr rfl fun t _ => ?_
    unfold load
    rw [R.link_symm t.U A,R.link_symm t.V A]
  rw [R.split (q.initial s hs (Step.ends_sub (q.selected s hs).toAvailable ha)),hh,h1,h2]
  ring

theorem room (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) (ha : A ∈ s.ends) :
    pairSum x s.U s.V + R.outer A + q.prior s A + (∑ B ∈ s.rest, R.link A B) ≤
      cutSum x A := by
  have h := q.selected s hs
  have hm : pairSum x s.U s.V ≤ R.link s.U s.V + R.up A := by
    have hu := h.sub h.left
    have hv := h.sub h.right
    have hh : R.above s.U s.V ≤ R.up A := by
      rcases mem_insert.mp ha with rfl|ha
      · exact single_le_sum (fun B hb => R.above_nn hx hu hb) hv
      · rw [mem_singleton.mp ha,R.above_symm]
        exact single_le_sum (fun B hb => R.above_nn hx hv hb) hu
    rw [above,mass,ite_eq_right h.adj.ne] at hh
    linarith only [hh]
  linarith only [hm,q.cut_at hs ha]

theorem primary_room (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) (ha : A ∈ s.ends)
    (hz : s.increase R = 0) :
    (s.trial x).b ≤ R.outer A + R.up A + q.prior s A := by
  have h := q.selected s hs
  have h₁ := R.link_le hx (h.sub h.left) (h.sub h.right)
  rw [mass,ite_eq_right h.adj.ne] at h₁
  linarith only [h₁,q.cut_at hs ha,h.primary_bound hx hz ha]

def future (R : Region d) (s : Step n) := ∑ B ∈ s.rest, R.load s B

theorem capacity (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) :
    future R s ≤ (s.trial x).H +
      2*(if s.increase R = 0 then 0 else (s.trial x).b) := by
  have h := q.selected s hs
  have hu : s.U ∈ s.ends := mem_insert_self _ _
  have hv : s.V ∈ s.ends := mem_insert_of_mem (mem_singleton_self _)
  have he := (h.site_terms hx).2.2
  unfold future load
  rw [sum_add_distrib]
  split
  · rename_i hz
    linarith only [he,h.primary_bound hx hz hu,h.primary_bound hx hz hv]
  · linarith only [he,q.room hx hs hu,q.room hx hs hv,R.outer_nn hx s.U,R.outer_nn hx s.V,
      q.prior_nn hx s s.U,q.prior_nn hx s s.V]

end Schedule
end Reservations.Bands.Region
