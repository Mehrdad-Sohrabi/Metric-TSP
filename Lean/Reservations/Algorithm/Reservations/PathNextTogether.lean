import Reservations.PathNextDistinct

/-!
# §6.7. Two failures assigned at the same ordinary vertex

A further heavy-side chord would contradict one of the two orientations.
Any mass outside the two usable edges must therefore go directly to
isolates. Keep the signed mass whenever both edges are below the cap.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

variable {f : Label q.final.card}
namespace ArrowMiss
variable (a : q.ArrowMiss H T J e U X) (b : q.ArrowMiss H T J f U Y)
include a b

theorem different (hef : e ≠ f) : X ≠ Y := by
  intro eq
  exact hef (Sym2.map.injective q.U_inj (by rw [a.labelEq,b.labelEq,eq]))

theorem full_pair (hef : e ≠ f) : usable R.graph J U = {X,Y} := by
  refine (eq_of_subset_of_card_le (insert_subset a.usable_link
    (singleton_subset_iff.mpr b.usable_link)) ?_).symm
  rw [(a.b.full a.owner).2.1,card_pair (a.different b hef)]

theorem only_isolates (hef : e ≠ f) :
    q.neighbors U ⊆ insert X (insert Y (q.isolates J)) := by
  intro W hw
  by_contra hn
  simp only [mem_insert,not_or] at hn
  obtain ⟨hu,ho⟩ := mem_inter.mp a.owner
  have hv := mem_erase.mpr ⟨(q.neighbors_mem hw).2.ne.symm,
    q.witness_neighbors (mem_filter.mp a.b.g.rel.1).1 hu ho hw⟩
  obtain ⟨Z,hz,ha,hr⟩ := neighbor_of_reachable (q.indexed H) J hv
    (a.b.heavy_connected a.owner (mem_erase.mp hv).2 hn.2.2).symm
  have h := q.basis_core a.b.g.rel.1 a.b.base ha
  rw [a.full_pair b hef,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact a.outside W hw hn.1 (mem_cluster.mpr ⟨hv,hr.symm⟩)
  exact b.outside W hw hn.2.1 (mem_cluster.mpr ⟨hv,hr.symm⟩)

theorem pair_mass (hx : x ∈ subtourLP n) (hef : e ≠ f) :
    2-pairSum x U X-pairSum x U Y ≤ q.loss U + q.isolateMass J U := by
  have hj := q.blocks.sub J (mem_filter.mp a.b.g.rel.1).1
  have hi : q.isolates J ⊆ J := (filter_subset _ _).trans (q.terminal_sub J)
  have hf : insert X (insert Y (q.isolates J)) ⊆ q.final :=
    (insert_subset (mem_usable.mp a.usable_link).1 (insert_subset
      (mem_usable.mp b.usable_link).1 hi)).trans hj
  have h : (∑ V ∈ insert X (insert Y (q.isolates J)), q.bond q.F U V) = q.reception q.F U := by
    refine sum_subset hf fun V hv hn => ?_
    exact ite_eq_right (fun ha => hn (a.only_isolates b hef
      (mem_filter.mpr ⟨hv,q.indexed_le Subset.rfl ha⟩)))
  have hY : Y ∉ q.isolates J := fun hi =>
    q.isolate_no_heavy a.b.g.rel.1 a.b.base hi b.adj.symm
  have hX : X ∉ insert Y (q.isolates J) := fun hx => (mem_insert.mp hx).elim
    (a.different b hef) (fun hi => q.isolate_no_heavy a.b.g.rel.1 a.b.base hi a.adj.symm)
  have hu := q.ordinary_final (mem_inter.mp a.owner).2
  have he := (q.reception_full U).resolve_right (not_not.mpr hu)
  rw [sum_insert hX,sum_insert hY] at h
  rw [isolateMass]
  linarith only [h,he,q.bond_le hx q.F U X,q.bond_le hx q.F U Y,
    R.child_excess hx (q.final_sub hu)]

theorem joint_faces (hx : x ∈ subtourLP n) (hq : q.Full) (hef : e ≠ f) :
    (face x U X-surcharge x X)+(face x U Y-surcharge x Y) ≤
      q.loss U + max (Column.f:ℝ) (q.isolateMass J U) := by
  have a₁ := q.raw_deficit hx hq a.b.g.rel.1 a.owner a.usable_link
  have a₂ := q.raw_deficit hx hq a.b.g.rel.1 a.owner b.usable_link
  by_cases h₁ : 1 ≤ pairSum x U X
  · rw [face,min_eq_left h₁,sub_self]
    linarith only [a₂,surcharge_nn (x:=x) X,le_max_left (Column.f:ℝ) (q.isolateMass J U)]
  by_cases h₂ : 1 ≤ pairSum x U Y
  · rw [show face x U Y = 0 by rw [face,min_eq_left h₂,sub_self]]
    linarith only [a₁,surcharge_nn (x:=x) Y,le_max_left (Column.f:ℝ) (q.isolateMass J U)]
  rw [face,face,min_eq_right (le_of_not_ge h₁),min_eq_right (le_of_not_ge h₂)]
  linarith only [a.pair_mass b hx hef,surcharge_nn (x:=x) X,surcharge_nn (x:=x) Y,
    le_max_right (Column.f:ℝ) (q.isolateMass J U)]

end ArrowMiss
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.ArrowMiss.joint_faces
