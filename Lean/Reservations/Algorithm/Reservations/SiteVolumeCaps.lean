import Reservations.SiteAssignedVolume
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The requested masses are bounded even at a removed root (§8)
At any one member, the ordinary request and the witness are the only
possible outgoing links. The reverse request uses just the ordinary link.
-/
noncomputable section
namespace Reservations.Assembly.SiteRequests.Selection
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Bands.Region.Schedule
set_option maxHeartbeats 2400000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {Z : SiteRequests L} {C : ChildTrees D} (H : Z.Selection)

theorem ordinary_unique (i : Fin L.m) (U : Piece (n+1)) {j : Z.At i}
    (hj : j ∈ H.fromEnd i U) : j.val = none ∨ j.val = some U := by
  have hh := (mem_filter.mp hj).2
  rcases he : j.val with _|v
  · exact Or.inl rfl
  have hv := ((H.valid ⟨i,j⟩).2.2.2.1 v he).1
  exact Or.inr (congrArg some (hv.symm.trans hh))

theorem outgoing_card (i : Fin L.m) (U : Piece (n+1)) : (H.fromEnd i U).card ≤ 2 := by
  have h : ((H.fromEnd i U).image Subtype.val) ⊆ ({none,some U} : Finset _) := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    rw [mem_insert,mem_singleton]
    exact H.ordinary_unique i U hj
  have hh := card_le_card h
  rw [card_image_of_injective _ Subtype.val_injective] at hh
  simpa using hh

theorem outgoing_cap (i : Fin L.m) (U : Piece (n+1)) : H.outgoing i U ≤ 2 := by
  have hh : ((H.fromEnd i U).card:ℝ) ≤ 2 := by exact_mod_cast H.outgoing_card i U
  refine le_trans ?_ hh
  rw [← mul_one ((H.fromEnd i U).card:ℝ),← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun j _ => (H.link_bound ⟨i,j⟩).1

include H in
theorem incoming_cap (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    max 0 (Z.pool i U) ≤ 1 := by
  by_cases hp : 0 < Z.pool i U
  · rw [max_eq_right hp.le]
    exact (H.link_bound ⟨i,⟨some U,hu,hp⟩⟩).1
  rw [max_eq_left (not_lt.mp hp)]
  exact zero_le_one

theorem incoming_paid (E : H.plan.Placed C) (i : Fin L.m) {U : Piece (n+1)}
    (hu : U ∈ (L.step i).ends) :
    max 0 (Z.pool i U) ≤ HeadSite.incomingCredit C (L.site i) U := by
  have h : H.outgoing i U ≤ HeadSite.incomingCredit C (L.site i) U := by
    let pick : Z.At i → ↥(C.tree (L.site i)) := fun j => E.pick ⟨i,j⟩
    let V := fun j : Z.At i => (H.A ⟨i,j⟩).V
    have source (j) (hj : j ∈ H.fromEnd i U) : (H.A ⟨i,j⟩).U = U := (mem_filter.mp hj).2
    apply HeadSite.incoming_le C hx (L.site i) U (H.fromEnd i U) pick V (fun j => Z.mass ⟨i,j⟩)
    · intro a _ b _ hab
      have he : E.edge ⟨i,a⟩ = E.edge ⟨i,b⟩ :=
        congrArg (fun e : ↥(C.tree (L.site i)) => (⟨L.site i,e⟩ : C.Edge)) hab
      exact eq_of_heq (Sigma.mk.inj (E.edge_injective he)).2
    · intro j hj
      let A := C.adj (L.site i) (pick j)
      have he : s(A.U,A.V) = s((H.A ⟨i,j⟩).U,V j) := E.realized ⟨i,j⟩
      rw [source j hj] at he
      exact (Sym2.eq_iff.mp he).imp_right And.symm
    · exact fun j _ => (H.link_bound ⟨i,j⟩).1
    · intro j hj
      rw [← source j hj]
      exact (H.link_bound ⟨i,j⟩).2
  exact (max_le (H.outgoing_nn i U) (H.assigned_le i hu)).trans h

theorem root_cap (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    H.outgoing i U + max 0 (Z.pool i U) ≤ 3 := by
  linarith only [H.outgoing_cap i U,H.incoming_cap i hu]

end Reservations.Assembly.SiteRequests.Selection
