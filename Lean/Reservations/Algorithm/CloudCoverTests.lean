import CloudCoverArcs

/-! The wall and full tests are equivalent to one transportation
problem per choice of absent child and demand vertex. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Matrix Classical Cover
set_option maxHeartbeats 2350000
set_option maxRecDepth 8500
variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C]
  {adj : V → V → Prop} {arcs : C → Option (V × Option V)} {x : C → ℝ} {W D : Finset V}

def CoversLocal (adj : V → V → Prop) (arcs : C → Option (V × Option V)) (x : C → ℝ) :=
  ∀ X : Test V, X.Valid adj → X.demand ≤ ∑ c, Test.coeff (arcs c) X * x c

def Feeds (adj : V → V → Prop) (arcs : C → Option (V × Option V)) (x : C → ℝ)
    (w : Option V) (t : V) (z : V → V → ℝ) :=
  Transport (required w.toFinset) (supply arcs x w.toFinset) (linkCap adj arcs x w.toFinset) t z

theorem source_blocked (hx : 0 ≤ x) (hd : D.card ≤ 1) (hit : ¬Disjoint W D) :
    required D ≤ crossing (supply arcs x D) (linkCap adj arcs x D) W := by
  obtain ⟨j,hj,hw⟩ := not_disjoint_iff.mp hit
  refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => linkCap_nn hx hd _ _))
  refine le_trans ?_ (single_le_sum (f:=supply arcs x D) (fun _ _ => supply_nn hx hd _) hj)
  rw [supply,ite_eq_left hw]
  exact le_add_of_nonneg_left (root_nn hx _ _)

theorem adjacent_blocked (hx : 0 ≤ x) (hd : D.card ≤ 1)
    (j : V) (hj : j ∈ W) (i : V) (link : adj j i) (off : i ∉ W ∪ D) :
    required D ≤ crossing (supply arcs x D) (linkCap adj arcs x D) W := by
  have out : i ∈ Wᶜ := mem_compl.mpr fun h => off (mem_union_left _ h)
  have free : i ∉ D := fun h => off (mem_union_right _ h)
  refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg fun _ _ => supply_nn hx hd _))
  refine le_trans ?_ (single_le_sum (f:=fun i => ∑ j ∈ W, linkCap adj arcs x D i j)
    (fun _ _ => sum_nonneg fun _ _ => linkCap_nn hx hd _ _) out)
  refine le_trans ?_ (single_le_sum (f:=linkCap adj arcs x D i) (fun _ _ => linkCap_nn hx hd _ _) hj)
  rw [linkCap,ite_eq_left ⟨link,free⟩]
  exact le_add_of_nonneg_left (links_nn hx _ _ _ _)

theorem cut_bound (hx : 0 ≤ x) (h : CoversLocal adj arcs x) (hd : D.card ≤ 1)
    (hw : W.Nonempty) :
    required D ≤ crossing (supply arcs x D) (linkCap adj arcs x D) W := by
  by_cases dis : Disjoint W D
  swap
  · exact source_blocked hx hd dis
  by_cases near : ∀ j ∈ W, ∀ i, adj j i → i ∈ W ∪ D
  swap
  · push Not at near
    obtain ⟨j,hj,i,link,off⟩ := near
    exact adjacent_blocked hx hd j hj i link off
  have closed : Test.Closed adj ⟨W,W ∪ D⟩ := ⟨hw,subset_union_left,near⟩
  have card : Test.wallSize ⟨W,W ∪ D⟩ = D.card := by
    change (W ∪ D).card - W.card = _
    rw [card_union_of_disjoint dis,Nat.add_sub_cancel_left]
  rw [wall_crossing closed dis,required,←card]
  exact h _ ⟨closed,card.le.trans hd⟩

theorem covers_iff_feeds (hx : 0 ≤ x) : CoversLocal adj arcs x ↔
    ∀ w : Option V, ∀ t : V, ∃ z, Feeds adj arcs x w t z := by
  constructor
  · intro h w t
    have hd : w.toFinset.card ≤ 1 := by cases w <;> simp
    exact transport_of_cuts (required_nn hd) (supply_nn hx hd) (linkCap_nn hx hd)
      (fun W ht => cut_bound hx h hd ⟨t,ht⟩)
  intro feeds X hv
  let D := X.outside \ X.inside
  have card : D.card = X.wallSize := card_sdiff_of_subset hv.1.sub
  have hd : D.card ≤ 1 := card.le.trans hv.2
  have ex : ∃ w : Option V, w.toFinset = D := by
    rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp hd) with zero|one
    · exact ⟨none,by simp [card_eq_zero.mp zero]⟩
    obtain ⟨i,hi⟩ := card_eq_one.mp one
    exact ⟨some i,by simp [hi]⟩
  obtain ⟨w,hw⟩ := ex
  obtain ⟨t,ht⟩ := hv.1.nonempty
  obtain ⟨z,hz⟩ := feeds w t
  unfold Feeds at hz
  rw [hw] at hz
  have hit := transport_cut hz X.inside ht
  have xeq : (⟨X.inside,X.inside ∪ D⟩ : Test V) = X := by
    rw [show X.inside ∪ D = X.outside from union_sdiff_of_subset hv.1.sub]
  have closed : Test.Closed adj ⟨X.inside,X.inside ∪ D⟩ := xeq.symm ▸ hv.1
  have dis : Disjoint X.inside D := disjoint_left.mpr fun _ hi h => (mem_sdiff.mp h).2 hi
  rw [wall_crossing closed dis,xeq,required,card] at hit
  exact hit

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.covers_iff_feeds
