import Reservations.SpokeAdvanceClassPurchase

/-! The maximum over both orientations controls the two mass bounds
for every quotient class meeting both members of the pair. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Quotient
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan
set_option maxHeartbeats 2500000
set_option maxRecDepth 9100
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  {W : Realized L T} {G : Grouping L i} {D : Slot L i}
  {C E U V : Piece n} {e : Label n} {t : ℝ}

def capacity (D : Slot L i) (U : Piece n) := 1 + rate D + (cutSum x U - 2)
def outside (D : Slot L i) := 1 - (L.trial i).x - rate D

theorem outside_nn (D : Slot L i) : 0 ≤ outside D := by
  have sub : betweenEdges D.U D.V ⊆ cutEdges D.U \ betweenEdges D.U D.C := by
    intro e he
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
    refine mem_sdiff.mpr ⟨mem_cutEdges_pair.mpr (.inl ⟨hu,disjoint_right.mp D.sep hv⟩),?_⟩
    intro hit
    rcases mem_betweenEdges_pair.mp hit with p|p
    · exact disjoint_left.mp D.right hv p.2
    exact disjoint_left.mp D.sep p.1 hv
  have low := mass_sub hx sub
  have eq : betweenEdges D.U D.V = betweenEdges (L.U i) (L.V i) := by
    rcases D.ends with h|h
    · rw [h.1,h.2]
    rw [h.1,h.2,Bands.Region.swap_between]
  rw [eq,L.mate_mass] at low
  unfold outside rate
  linarith only [low]

theorem ends_eligible (ends : L.Ends i U V) (left : (ports L i U C).Nonempty)
    (right : (ports L i V C).Nonempty) : eligible L i C := by
  rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨left,right⟩
  exact ⟨right,left⟩

theorem capacity_global (D : Slot L i) (hU : U ∈ (L.step i).ends) :
    L.sent t i U ≤ capacity D U + outside D := by
  have b := L.sent_bound t hU
  unfold cap Incidence.Trial.z at b
  unfold capacity outside
  linarith only [b]

theorem ends_sum (D : Slot L i) :
    L.sent t i D.U + L.sent t i D.V = L.sent t i (L.U i) + L.sent t i (L.V i) := by
  rcases D.ends with h|h
  · rw [h.1,h.2]
  rw [h.1,h.2,add_comm]

theorem cap_sum (D : Slot L i) :
    capacity D D.U + capacity D D.V = 2 + 2 * rate D + L.excess i := by
  unfold capacity excess
  rcases D.ends with h|h <;> rw [h.1,h.2] <;> ring

namespace Best
variable (P : Best W G D)
include P

theorem primary_eligible : eligible L i D.C :=
  ends_eligible D.ends ⟨_,P.repair⟩ ⟨_,P.link⟩

theorem capacity_min (hU : U ∈ (L.step i).ends) : 1 ≤ capacity D U := by
  have old := L.cap_min hU
  unfold cap at old
  unfold capacity
  linarith only [old,P.improved]

theorem outside_le : outside D ≤ 1/2 := by
  have le := (L.nonnegative i).2.2.2
  have old := P.improved
  unfold Incidence.Trial.z at old
  unfold outside
  linarith only [old,le]

theorem limited (hc : C ∈ G.pieces) (both : eligible L i C) (hU : U ∈ (L.step i).ends) :
    (∑ e ∈ betweenEdges U C, x e) ≤ capacity D U := by
  have sub : betweenEdges U C ⊆ cutEdges U := by
    intro e he
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
    exact mem_cutEdges_pair.mpr (.inl ⟨hu,disjoint_right.mp (end_rest hU) (G.inside C hc hv)⟩)
  have le := P.maximal C hc both U hU
  rw [value,sum_sdiff_eq_sub sub] at le
  unfold capacity cutSum
  linarith only [le]

theorem sent_cap (hc : C ∈ G.pieces) (both : eligible L i C)
    (hU : U ∈ (L.step i).ends) (inside : L.bills t i U ⊆ betweenEdges U C) :
    L.sent t i U ≤ capacity D U :=
  (mass_sub hx inside).trans (P.limited hc both hU)

end Best
end Reservations.Assembly.Discount.Cutoff.Quotient
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.Best.sent_cap
