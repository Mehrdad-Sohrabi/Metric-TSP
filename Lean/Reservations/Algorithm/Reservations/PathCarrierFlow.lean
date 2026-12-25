import Reservations.PathCarrierTrace

/-!
# Claim (path:token), conservation of unmarked ends

A label internal to this region contributes two child crossings. A
higher label contributes exactly its crossing of the region, while
a lower or disjoint label contributes none. The equality holds for
multisets, so repeated labels at the same price cause no ambiguity.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily.Played.Tracking
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic Route
set_option maxHeartbeats 3000000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R S : d.Region} {i j : Fin n}
  {e : Label n} {U V : Piece n}

theorem count_single (R : d.Region) (i : Fin n) :
    (∑ U ∈ R.children, if i ∈ U then 1 else 0 : ℕ) = if i ∈ R.P then 1 else 0 := by
  by_cases h : i ∈ R.P
  · obtain ⟨V,hv,hi⟩ := R.children_cover h
    rw [sum_eq_single_of_mem V hv,ite_eq_left hi,ite_eq_left h]
    exact fun U hu hn => ite_eq_right (fun hm => disjoint_left.mp
      (R.children_disjoint hu hv hn) hm hi)
  rw [ite_eq_right h]
  exact sum_eq_zero fun _ hu => ite_eq_right (fun hi => h ((R.mem_children.mp hu).2 hi))

theorem single_cross (h : ¬(i ∈ U ∧ j ∈ U)) :
    crossings U {s(i,j)} = (if i ∈ U then 1 else 0) + if j ∈ U then 1 else 0 := by
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;>
    simp [crossings,Multiset.filter_singleton,mem_cutEdges_pair,hi,hj] at h ⊢

theorem outside_flow (h : ¬(i ∈ R.P ∧ j ∈ R.P)) :
    (∑ U ∈ R.children, crossings U {s(i,j)}) = crossings R.P {s(i,j)} := by
  rw [single_cross h,← count_single R,← count_single R,← sum_add_distrib]
  refine sum_congr rfl fun U hu => single_cross ?_
  exact fun ⟨hi,hj⟩ => h ⟨(R.mem_children.mp hu).2 hi,(R.mem_children.mp hu).2 hj⟩

theorem local_flow (he : Internal R.children e) :
    (∑ U ∈ R.children, crossings U {e}) = crossings R.P {e}+2 := by
  obtain ⟨U,hu,V,hv,hn,he⟩ := he
  obtain ⟨i,hi,j,hj,rfl⟩ := (mem_filter.mp he).2
  have hp := (R.mem_children.mp hu).2 hi
  have hq := (R.mem_children.mp hv).2 hj
  have hz : crossings R.P {s(i,j)} = 0 := by
    simp [crossings,Multiset.filter_singleton,mem_cutEdges_pair,hp,hq]
  have hm (W) (hw : W ∈ R.children) : ¬(i ∈ W ∧ j ∈ W) := by
    rintro ⟨hi',hj'⟩
    by_cases e : W = U
    · subst W
      exact disjoint_left.mp (R.children_disjoint hu hv hn) hj' hj
    exact disjoint_left.mp (R.children_disjoint hw hu e) hi' hi
  refine (sum_congr rfl (fun W hw => single_cross (i := i) (j := j) (hm W hw))).trans ?_
  rw [sum_add_distrib,count_single,count_single,ite_eq_left hp,ite_eq_left hq,hz]

theorem other_flow (hne : S ≠ R) (he : Internal S.children e) :
    (∑ U ∈ R.children, crossings U {e}) = crossings R.P {e} := by
  obtain ⟨U,hu,V,hv,hn,he⟩ := he
  obtain ⟨i,hi,j,hj,rfl⟩ := (mem_filter.mp he).2
  by_cases h : i ∈ R.P ∧ j ∈ R.P
  · have hs : S.level ≤ R.level := by
      by_contra! ht
      have sub := R.upper.mono (S.mem_children.mp hu).1 (by omega) h.1 hi
      exact disjoint_left.mp (S.children_disjoint hu hv hn) (sub h.2) hj
    have hp := (S.mem_children.mp hu).2 hi
    have hq := (S.mem_children.mp hv).2 hj
    have hz : crossings R.P {s(i,j)} = 0 := by
      simp [crossings,Multiset.filter_singleton,mem_cutEdges_pair,h.1,h.2]
    rw [hz]
    refine sum_eq_zero fun W hw => Route.quiet ?_
    intro a ha
    rw [Multiset.mem_singleton.mp ha]
    exact (smaller_flat hw hne.symm hs).no_cross
      (fun u hu => (Sym2.mem_iff.mp hu).elim (fun h => h ▸ hp) (fun h => h ▸ hq))
  exact outside_flow h

theorem edge_flow (R : d.Region) {E : Edges n} (h : ∀ e ∈ E, Internal S.children e) :
    (∑ U ∈ R.children, crossings U E) =
      crossings R.P E + if S = R then 2*E.card else 0 := by
  induction E using Multiset.induction_on with
  | empty => simp [crossings]
  | @cons e E ih =>
    have he := h e (by simp)
    have hh := ih (fun _ h' => h _ (Multiset.mem_cons_of_mem h'))
    change (∑ U ∈ R.children, crossings U ({e}+E)) =
      crossings R.P ({e}+E) + if S = R then 2*({e}+E).card else 0
    simp only [Route.crossed,sum_add_distrib,Multiset.card_add,Multiset.card_singleton,hh]
    by_cases hs : S = R
    · subst S
      rw [local_flow he,ite_eq_left rfl,ite_eq_left rfl]
      omega
    rw [other_flow hs he,ite_eq_right hs,ite_eq_right hs]
    omega

end Reservations.Grid.PriceFamily.Played.Tracking
