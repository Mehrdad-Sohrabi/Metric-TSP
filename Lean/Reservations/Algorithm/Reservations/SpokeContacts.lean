import Reservations.SpokeMargin

/-!
# Expensive spokes to specified children and the recovered premium

Each assigned weight is compared to the interval mass of its own
child contact. The edge sets used by different children are disjoint.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1350000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {T : Labels n} {i : Fin P.m} {A B V W : Piece n}
    {e : Label n} {t : ℝ}

def contactEdges (P : Schedules d hx) (i : Fin P.m) (A V : Piece n) :=
  betweenEdges A V ∩ d.F ((P.site i).level+1)
def contactCost (P : Schedules d hx) (i : Fin P.m) (A V : Piece n) :=
  least c (P.contactEdges i A V)

theorem end_separate (ha : A ∈ (P.step i).ends) (hv : V ∈ (P.step i).rest) :
    A ≠ V ∧ Disjoint A V := by
  have h : A ≠ V := fun e => disjoint_left.mp (P.step i).disjoint_ends (e ▸ ha) hv
  exact ⟨h,(P.site i).children_disjoint ((P.avail i).sub (Region.Step.ends_sub (P.avail i) ha))
    ((P.avail i).sub ((P.step i).rest_sub hv)) h⟩

theorem contact_billed (ha : A ∈ (P.step i).ends) (hv : V ∈ (P.step i).rest) :
    P.contactEdges i A V ⊆ P.bills (P.topPrice i) i A := by
  intro e he
  obtain ⟨ab,ef⟩ := mem_inter.mp he
  have hl := Region.Step.ends_sub (P.avail i) ha
  have h₀ := ((P.site i).mem_children.mp ((P.avail i).sub hl)).1
  have dAV := (end_separate ha hv).2
  have hp := h₀.price dAV ab
  obtain ⟨a,a₁,v,v₁,rfl⟩ := (mem_filter.mp ab).2
  have cu : s(a,v) ∈ cutEdges A := mem_cutEdges_pair.mpr (.inl ⟨a₁,disjoint_left.mp dAV.symm v₁⟩)
  have tc : s(a,v) ∈ P.touches i := by
    rcases mem_insert.mp ha with rfl|h
    · exact mem_union.mpr (.inl cu)
    · rw [mem_singleton.mp h] at cu
      exact mem_union.mpr (.inr cu)
  have h₁ : A ⊆ P.live i := fun _ hj => mem_biUnion.mpr ⟨A,hl,hj⟩
  have h₂ : V ⊆ P.live i := fun _ hj => mem_biUnion.mpr ⟨V,(P.step i).rest_sub hv,hj⟩
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨ef,P.stage_witness h₁ h₂ hp ef ab tc⟩,
    mem_sdiff.mpr ⟨cu,?_⟩⟩
  intro hm
  have g := (end_separate (A:=P.U i) (mem_insert_self _ _) hv).2
  have k := (end_separate (A:=P.V i) (mem_insert_of_mem (mem_singleton_self _)) hv).2
  rcases mem_betweenEdges_pair.mp hm with h|h
  · exact disjoint_left.mp k h.2 v₁
  · exact disjoint_left.mp g h.1 v₁

theorem contact_mass (ha : A ∈ (P.step i).ends) (hv : V ∈ (P.step i).rest) :
    (∑ e ∈ P.contactEdges i A V, x e) = (P.site i).link A V := by
  rw [Region.link,ite_eq_right (end_separate ha hv).1]
  rfl

theorem contact_apart (ha : A ∈ (P.step i).ends) (hv : V ∈ (P.step i).rest)
    (hw : W ∈ (P.step i).rest) (hne : V ≠ W) :
    Disjoint (P.contactEdges i A V) (P.contactEdges i A W) := by
  have dis := (P.site i).children_disjoint ((P.avail i).sub ((P.step i).rest_sub hv))
    ((P.avail i).sub ((P.step i).rest_sub hw)) hne
  apply disjoint_left.mpr
  intro e he hf
  obtain ⟨a,h₁,v,h₂,rfl⟩ := (mem_filter.mp (mem_inter.mp he).1).2
  rcases mem_betweenEdges_pair.mp (mem_inter.mp hf).1 with h|h
  · exact disjoint_left.mp dis h₂ h.2
  · exact disjoint_left.mp (end_separate ha hv).2 h.1 h₂

def expensive (P : Schedules d hx) (i : Fin P.m) (A : Piece n)
    (S : Finset (Piece n)) (v : Piece n → ℝ) (t : ℝ) :=
  ∑ V ∈ S.filter (fun V => t ≤ P.contactCost i A V), v V

namespace Realized
variable (Q : Realized P T)

theorem spoke_weight (hT : Greedy P.priorityKey T) (pair : P.Ends i A B)
    {S : Finset (Piece n)} (sub : S ⊆ (P.step i).rest)
    (v : Piece n → ℝ) (weight : ∀ V ∈ S, v V ≤ (P.site i).link B V) (t : ℝ) :
    P.expensive i B S v t ≤ Q.ψ t i+0.367+componentFee P i+Q.mateFee t i := by
  let F := S.filter fun V => t ≤ P.contactCost i B V
  let H := F.biUnion (P.contactEdges i B)
  have hh : H ⊆ P.bills (P.topPrice i) i B := by
    intro e he
    obtain ⟨V,hv,hf⟩ := mem_biUnion.mp he
    exact contact_billed pair.mem.2 (sub (mem_filter.mp hv).1) hf
  have hp (e) (he : e ∈ H) : t ≤ c e := by
    obtain ⟨V,hv,hf⟩ := mem_biUnion.mp he
    exact (mem_filter.mp hv).2.trans (least_le hf)
  apply le_trans _ (Q.spoke_high hT pair hh hp)
  unfold H
  rw [sum_biUnion (fun V hV W hW hne => contact_apart pair.mem.2
    (sub (mem_filter.mp hV).1) (sub (mem_filter.mp hW).1) hne)]
  apply sum_le_sum
  intro V hV
  rw [contact_mass pair.mem.2 (sub (mem_filter.mp hV).1)]
  exact weight _ (mem_filter.mp hV).1

end Realized
end Reservations.Bands.Schedules
