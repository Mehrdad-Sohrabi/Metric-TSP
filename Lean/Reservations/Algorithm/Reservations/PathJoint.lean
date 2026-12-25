import Reservations.PathTour

/-!
# Simultaneous pricing of path and pair reservations
The cut argument closes all successor edges before reversing any pair.
When W-to-principal is kept, every U-to-W edge is added to the allowed
set, so its entire mass contributes to the stronger credit.
-/
noncomputable section
namespace Reservations.Paths
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing
set_option maxHeartbeats 1200000

variable {n m : ℕ} {ι : Type} {F G : Edges n} {i j : Fin m} {e : Label n}
  {c x : Vec n}

namespace Pair
variable (P : Incidence.Plan n m) (R : Fin m → Label n)

def allowed (i : Fin m) :=
  if R i = P.a i then P.S i ∪ betweenEdges (P.U i) (P.W i) else P.S i

def repair (c : Vec n) (i : Fin m) := if c (R i) ≤ c (P.alt i) then R i else P.alt i

def rebate (x : Vec n) (i : Fin m) := if R i = P.a i then pairSum x (P.U i) (P.W i) else 0

def credit (c x : Vec n) (i : Fin m) :=
  c (R i) - min (c (R i)) (c (P.alt i)) * (1 - P.rate x i - rebate P R x i)

theorem repair_cost (c : Vec n) (i : Fin m) :
    c (repair P R c i) = min (c (R i)) (c (P.alt i)) := by
  unfold repair
  split
  · rename_i h; exact (min_eq_left h).symm
  · rename_i h; exact (min_eq_right (le_of_not_ge h)).symm

theorem mass (x : Vec n) (i : Fin m) :
    (∑ e ∈ cutEdges (P.U i) \ allowed P R i, x e) =
      1 - P.rate x i - rebate P R x i := by
  unfold allowed rebate Incidence.Plan.rate
  split
  · have h : betweenEdges (P.U i) (P.W i) ⊆ cutEdges (P.U i) \ P.S i := by
      intro e he
      obtain ⟨u,hu,w,hw,rfl⟩ := (mem_filter.mp he).2
      have hn := disjoint_left.mp (P.uv i).symm hw
      refine mem_sdiff.mpr ⟨mem_cutEdges_pair.mpr (.inl ⟨hu,hn⟩),fun h' => ?_⟩
      have he' : s(u,w) ∈ betweenEdges (P.U i) (P.C i) :=
        mem_filter.mpr ⟨mem_univ _,P.allowed i _ h'⟩
      rcases mem_betweenEdges_pair.mp he' with h'|h'
      · exact disjoint_left.mp (P.wc i) hw h'.2
      · exact hn h'.1
    have eq : cutEdges (P.U i) \ (P.S i ∪ betweenEdges (P.U i) (P.W i)) =
        (cutEdges (P.U i) \ P.S i) \ betweenEdges (P.U i) (P.W i) := by
      ext e
      simp only [mem_sdiff,mem_union]
      tauto
    rw [eq,sum_sdiff_eq_sub h,sum_betweenEdges x (P.uv i)]
    ring
  · ring

theorem reserve_hit {A : Piece n} {i : Fin m}
    (prev : Closed A (before P.G P.a P.b i)) (ha : P.a i ∈ cutEdges A)
    (he : e ∈ betweenEdges (P.U i) (P.W i)) : e ∈ cutEdges A := by
  obtain ⟨u,hu,w,hw,rfl⟩ := (mem_filter.mp he).2
  obtain ⟨u',hu',w',hw',h⟩ := P.pair i
  rw [h,mem_cutEdges_pair] at ha
  rw [mem_cutEdges_pair,(P.parts i).1.same_side prev hu hu',
    (P.parts i).2.1.same_side prev hw hw']
  exact ha

theorem close_pairs (c : Vec n) {A : Piece n} {J : Labels n}
    {K : Fin m → Label n} (hs : P.swapped K R)
    (hG : Closed A P.G) (hk : Closed A (copies univ K)) (hJ : Closed A J.val)
    (hmiss : ∀ i ∈ missed univ (allowed P R) J, repair P R c i ∉ cutEdges A) :
    Closed A (copies univ R) := by
  have mk (j : Fin m) := closed_copies.mp hk j (mem_univ _)
  apply closed_copies.mpr
  intro q hq hq'
  let bad := univ.filter fun i => R i ∈ cutEdges A
  obtain ⟨i,hi,hmin⟩ := bad.exists_min_image id ⟨q,mem_filter.mpr ⟨hq,hq'⟩⟩
  have hiA := (mem_filter.mp hi).2
  have earlier (j : Fin m) (hj : j ∈ Iio i) :
      P.a j ∉ cutEdges A ∧ P.b j ∉ cutEdges A := by
    have hn : R j ∉ cutEdges A := fun hv =>
      not_le.mpr (mem_Iio.mp hj) (hmin j (mem_filter.mpr ⟨mem_univ _,hv⟩))
    rcases hs j with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · rw [← ha, ← hb]
      exact ⟨mk j,hn⟩
    · rw [← ha, ← hb]
      exact ⟨hn,mk j⟩
  have prev : Closed A (before P.G P.a P.b i) := by
    unfold before
    exact closed_add.mpr ⟨closed_add.mpr ⟨hG,closed_copies.mpr (fun j hj => (earlier j hj).1)⟩,
      closed_copies.mpr (fun j hj => (earlier j hj).2)⟩
  obtain ⟨hu',hw',hc'⟩ := P.parts i
  have cross : ∀ e ∈ P.S i, e ∈ cutEdges A := by
    intro e he
    apply triangle_test hu' hw' hc' prev (P.pair i) (P.second i) (P.allowed i e he)
    rcases hs i with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · rw [← ha, ← hb]
      exact .inr ⟨hiA,mk i⟩
    · rw [← ha, ← hb]
      exact .inl ⟨hiA,mk i⟩
  have hiMiss : i ∈ missed univ (allowed P R) J := by
    refine mem_filter.mpr ⟨mem_univ _,disjoint_left.mpr ?_⟩
    intro e hj he
    apply hJ e hj
    unfold allowed at he
    split at he
    · rename_i hr
      exact (mem_union.mp he).elim (cross e) (reserve_hit P prev (hr ▸ hiA))
    · exact cross _ he
  apply hmiss i hiMiss
  unfold repair
  split
  · exact hiA
  · exact cross _ (P.cheap i)

end Pair
end Reservations.Paths
