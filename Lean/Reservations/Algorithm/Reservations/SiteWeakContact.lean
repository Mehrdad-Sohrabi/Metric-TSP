import Reservations.SiteFirstDirect
import Reservations.SiteFundedCover

/-!
# Weak secondary sites with a single nonprincipal component (§12)

The missing credit is attached to the actual exposure witness chosen in
the path charge. Since there is at most one such witness off the principal
component, its two incoming links carry the entire weak credit. The larger
link gives a physical outgoing direction of mass at least half the credit.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Grid Laminar
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n}

def WitnessOffer (s : Step n) (p : ℝ) : Prop :=
  (p = 0 ∧ q.sideCredit s = 0) ∨
    ∃ (A : Adjacency d) (portion : Label n → ℝ),
      A.parent = R ∧ A.U ∈ s.ends ∧ A.V ∈ q.allWitnesses.chosen s \ s.C ∧
      A.V ∈ q.final ∧ p = max (R.link s.U A.V) (R.link s.V A.V) ∧
      p = R.link A.U A.V ∧ 0 < p ∧ ExactDirection A p portion

theorem weak_witness (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hw : q.sideCredit s < 1) (h1 : s.increase R = 1) :
    ∃ p, q.WitnessOffer s p ∧ q.sideCredit s/2 ≤ p := by
  obtain ⟨hf,he,_⟩ := q.allWitnesses.credit_weak hs (by omega) hw
  have hsum := q.allWitnesses.supported_sum hs hf
  have hcard := q.allWitnesses.occupied_free_count hs
  have h : q.sideCredit s = ∑ U ∈ q.allWitnesses.chosen s \ s.C, R.load s U := he.trans hsum
  by_cases hz : q.sideCredit s = 0
  · exact ⟨0,.inl ⟨rfl,hz⟩,by rw [hz,zero_div]⟩
  have hn : (q.allWitnesses.chosen s \ s.C).Nonempty := by
    by_contra ha
    rw [not_nonempty_iff_eq_empty.mp ha,sum_empty] at h
    exact hz h
  have hp := card_pos.mpr hn
  obtain ⟨V,hV⟩ := card_eq_one.mp (show (q.allWitnesses.chosen s \ s.C).card = 1 by omega)
  have hv : V ∈ q.allWitnesses.chosen s \ s.C := by rw [hV]; exact mem_singleton_self _
  have hfinal := (q.allWitnesses.valid _ hs V (mem_sdiff.mp hv).1).inFinal
  rw [hV,sum_singleton,load] at h
  let p := max (R.link s.U V) (R.link s.V V)
  have hmin : q.sideCredit s/2 ≤ p := by
    unfold p
    linarith only [h,le_max_left (R.link s.U V) (R.link s.V V),
      le_max_right (R.link s.U V) (R.link s.V V)]
  have hpos : 0 < p := (half_pos (lt_of_le_of_ne (q.sideCredit_bounds hx hs).1 (Ne.symm hz))).trans_le hmin
  have htop : p ≤ 1 := by
    refine max_le ?_ ?_
    · linarith only [h,hw,R.link_nn hx s.V V]
    · linarith only [h,hw,R.link_nn hx s.U V]
  have src : ∃ U ∈ s.ends, p = R.link U V := by
    rcases le_total (R.link s.U V) (R.link s.V V) with h|h
    · exact ⟨s.V,mem_insert_of_mem (mem_singleton_self _),max_eq_right h⟩
    exact ⟨s.U,mem_insert_self _ _,max_eq_left h⟩
  obtain ⟨U,hu,hp⟩ := src
  have hadj : R.graph.Adj U V := by
    by_contra ha
    exact hpos.ne (hp.trans (R.link_zero ha)).symm
  have ht := (q.selected _ hs).toAvailable
  let A : Adjacency d := ⟨R,U,V,ht.sub (Step.ends_sub ht hu),q.final_sub hfinal,hadj⟩
  obtain ⟨a,ha⟩ := exactDirection hx A hpos.le htop hp.le
  exact ⟨p,.inr ⟨A,a,rfl,hu,hv,hfinal,rfl,hp,hpos,ha⟩,hmin⟩

end Reservations.Bands.Region.Schedule
