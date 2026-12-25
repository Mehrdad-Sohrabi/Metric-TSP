import Reservations.PathAdvanceBranchPendant

/-!
# Signed deficits with the mass of the owner's own pendant set
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

def branchMass (q : Schedule R R.children) (H T : Labels q.final.card)
    (J : Finset (Piece n)) (U : Piece n) :=
  ∑ W ∈ q.pendantSet H T J U, q.bond q.F U W

variable {f : Label q.final.card}
namespace BranchArrow
variable (a : q.BranchArrow H T J e U X)
include a

theorem absent (D : q.HeavyDirections J H T) : X ∉ D.tests U := by
  intro h
  obtain ⟨h,hc⟩ := mem_inter.mp h
  obtain ⟨g,hg,hu,hx⟩ := D.held_mem.mp h
  rw [← hu,← hx] at hc
  have eq : g = e := Sym2.map.injective q.U_inj (by rw [D.actual g hg,hu,hx,a.labelEq])
  exact (mem_sdiff.mp a.edge).2 (eq ▸ D.tested_edge a.b.keeps hg hc)

theorem one_site (D : q.HeavyDirections J H T) (G : Edges n) (M : Finset (Piece n))
    (hx : x ∈ subtourLP n) (hq : q.Full) (hv : V ∈ J ∩ q.ordinary) :
    testMass x V (D.tests V) + (if V = U then surcharge x X else 0) ≤
      D.testCharge G V + q.loss V + q.extra V - D.bypassShare G M V := by
  have hj := a.b.rel.1
  have hc : (∑ Z ∈ D.tests V, surcharge x Z) +
      (if V = U then surcharge x X else 0) ≤ q.extra V := by
    have hh := q.extra_le hj (mem_inter.mp hv).1 (mem_inter.mp hv).2
    have hs : D.tests V ⊆ usable R.graph J V := inter_subset_left.trans (D.held_sub _)
    by_cases he : V = U
    · subst V
      rw [ite_eq_left rfl,add_comm,← sum_insert (a.absent D)]
      exact (sum_le_sum_of_subset_of_nonneg (insert_subset a.usable_link hs)
        (fun _ _ _ => surcharge_nn _)).trans hh
    rw [ite_eq_right he,add_zero]
    exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => surcharge_nn _)).trans hh
  have h₀ := q.loss_nn hx (q.ordinary_final (mem_inter.mp hv).2)
  have hs : D.testSlot V ≤ 1 := by rw [HeavyDirections.testSlot];split <;> norm_num
  linarith only [hc,D.test_debit G M hx hq hj hv,mul_le_mul_of_nonneg_right hs h₀]


variable (b : q.BranchArrow H T J f U Y)
include b

theorem different (hef : e ≠ f) : X ≠ Y := by
  intro eq
  exact hef (Sym2.map.injective q.U_inj (by rw [a.labelEq,b.labelEq,eq]))

theorem full_pair (hef : e ≠ f) : usable R.graph J U = {X,Y} := by
  refine (eq_of_subset_of_card_le (insert_subset a.usable_link
    (singleton_subset_iff.mpr b.usable_link)) ?_).symm
  rw [q.ordinary_degree (mem_filter.mp a.b.rel.1).1 (mem_inter.mp a.owner).1
    (mem_inter.mp a.owner).2,card_pair (a.different b hef)]

variable (elo : q.branchEligible H T J U X) (ehi : q.branchEligible H T J U Y)
include elo ehi

theorem only_own (hef : e ≠ f) :
    q.neighbors U ⊆ insert X (insert Y (q.pendantSet H T J U)) := by
  intro W hw
  by_contra hn
  simp only [mem_insert,not_or] at hn
  obtain ⟨hu,ho⟩ := mem_inter.mp a.owner
  have hb := (mem_filter.mp a.b.rel.1).1
  have hv := mem_erase.mpr ⟨(q.neighbors_mem hw).2.ne.symm,q.witness_neighbors hb hu ho hw⟩
  have hr := q.block_spanning hb a.b.tree W (mem_erase.mp hv).2 U hu
  obtain ⟨Z,_,ha,hz⟩ := neighbor_of_reachable (q.indexed T) J hv hr
  by_cases h : (q.indexed H).Adj U Z
  · have h₁ := q.basis_core a.b.rel.1 a.b.base h
    rw [a.full_pair b hef,mem_insert,mem_singleton] at h₁
    rcases h₁ with rfl|rfl
    · exact hn.2.2 (a.in_branch elo hw hn.1 (mem_cluster.mpr ⟨hv,hz.symm⟩))
    exact hn.2.2 (b.in_branch ehi hw hn.2.1 (mem_cluster.mpr ⟨hv,hz.symm⟩))
  exact hn.2.2 (a.b.extra_branch a.owner elo.1 ha h hz.symm)

theorem pair_mass (hx : x ∈ subtourLP n) (hef : e ≠ f) :
    2-pairSum x U X-pairSum x U Y ≤ q.loss U + q.branchMass H T J U := by
  have hj := q.blocks.sub J (mem_filter.mp a.b.rel.1).1
  have hi : q.isolates J ⊆ J := (filter_subset _ _).trans (q.terminal_sub J)
  have sub : q.pendantSet H T J U ⊆ q.isolates J := q.pendantSet_sub
  have hf : insert X (insert Y (q.pendantSet H T J U)) ⊆ q.final :=
    (insert_subset (mem_usable.mp a.usable_link).1 (insert_subset
      (mem_usable.mp b.usable_link).1 (sub.trans hi))).trans hj
  have h : (∑ V ∈ insert X (insert Y (q.pendantSet H T J U)), q.bond q.F U V) = q.reception q.F U := by
    refine sum_subset hf fun V hv hn => ?_
    exact ite_eq_right (fun ha => hn (a.only_own b elo ehi hef
      (mem_filter.mpr ⟨hv,q.indexed_le Subset.rfl ha⟩)))
  have hY : Y ∉ q.pendantSet H T J U := fun hi =>
    q.isolate_no_heavy a.b.rel.1 a.b.base (sub hi) b.adj.symm
  have hX : X ∉ insert Y (q.pendantSet H T J U) := fun hx => (mem_insert.mp hx).elim
    (a.different b hef) (fun hi => q.isolate_no_heavy a.b.rel.1 a.b.base (sub hi) a.adj.symm)
  have hu := q.ordinary_final (mem_inter.mp a.owner).2
  have he := (q.reception_full U).resolve_right (not_not.mpr hu)
  rw [sum_insert hX,sum_insert hY] at h
  rw [branchMass]
  linarith only [h,he,q.bond_le hx q.F U X,q.bond_le hx q.F U Y,
    R.child_excess hx (q.final_sub hu)]

theorem joint_faces (hx : x ∈ subtourLP n) (hq : q.Full) (hef : e ≠ f) :
    (face x U X-surcharge x X)+(face x U Y-surcharge x Y) ≤
      q.loss U + max (Column.f:ℝ) (q.branchMass H T J U) := by
  have a₁ := q.raw_deficit hx hq a.b.rel.1 a.owner a.usable_link
  have a₂ := q.raw_deficit hx hq a.b.rel.1 a.owner b.usable_link
  by_cases h₁ : 1 ≤ pairSum x U X
  · rw [face,min_eq_left h₁,sub_self]
    linarith only [a₂,surcharge_nn (x:=x) X,le_max_left (Column.f:ℝ) (q.branchMass H T J U)]
  by_cases h₂ : 1 ≤ pairSum x U Y
  · rw [show face x U Y = 0 by rw [face,min_eq_left h₂,sub_self]]
    linarith only [a₁,surcharge_nn (x:=x) Y,le_max_left (Column.f:ℝ) (q.branchMass H T J U)]
  rw [face,face,min_eq_right (le_of_not_ge h₁),min_eq_right (le_of_not_ge h₂)]
  linarith only [a.pair_mass b elo ehi hx hef,surcharge_nn (x:=x) X,surcharge_nn (x:=x) Y,
    le_max_right (Column.f:ℝ) (q.branchMass H T J U)]

end BranchArrow
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchArrow.joint_faces
