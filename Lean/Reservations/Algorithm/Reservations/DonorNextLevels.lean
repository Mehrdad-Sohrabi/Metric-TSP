import Reservations.DonorNextEdge

/-! # §13. The relative order of the three lower slots -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)


/-- High is category 5 on represented rows, since the leading terms cancel. -/
def high (p : D.SinglePair j) := D.height (D.mark p.k) = D.ht p.i

def low (p : D.SinglePair j) := D.ht p.i < D.height (D.mark p.k)

theorem cat_zero (rep : D.Represented (row p)) : category p = 0 ↔ low p := by
  unfold category low
  by_cases h : D.ht p.i < D.height (D.mark p.k)
  · simp [h,rep]
  simp only [rep,h,↓reduceIte]
  split_ifs <;> simp

theorem cat_five (rep : D.Represented (row p)) : category p = 5 ↔ high p := by
  unfold category high
  rcases lt_trichotomy (D.ht p.i) (D.height (D.mark p.k)) with lt|eq|gt
  · simp [rep,lt,lt.ne']
  · simp [rep,eq]
  simp only [rep,gt,gt.not_gt,gt.ne,↓reduceIte]
  split_ifs <;> simp

theorem cat_two (h : category p = 2) :
    D.height (D.mark p.k) < D.ht p.i ∧ D.Represented (D.mark p.k) ∧
    D.Represented (D.mark p.i) ∧ D.height (D.mark p.k) = D.height (D.mark p.i) := by
  unfold category at h
  split_ifs at h <;> first | contradiction | exact ⟨by assumption, (by assumption : D.Represented (D.mark p.k) ∧ D.Represented (D.mark p.i)).1, (by assumption : D.Represented (D.mark p.k) ∧ D.Represented (D.mark p.i)).2, by assumption⟩

include reg hh
theorem high_short (h : high p) : D.Below (D.ht p.i) (row p) := by
  have t := D.height_top reg (hh.nz p.k)
  unfold high at h
  rw [h] at t
  intro n hn
  rw [row,map_add]
  rcases hn.eq_or_lt with rfl|lt
  · rw [t.2,(D.top _ _).2,double_zero]
  rw [t.1 n lt,(D.top _ _).1 n lt,zero_add]

theorem low_exact (h : low p) : D.Top (D.height (D.mark p.k)) (row p) :=
  top_add_below (D.height_top reg (hh.nz _)) (value_below_of_lt _ h)

theorem main_order (h : D.height (D.mark p.k) < D.ht p.i) :
    D.Top (D.ht p.i) (row p) := by
  rw [row, add_comm]
  exact top_add_below (D.top _ _) (fun k hk => (D.height_top reg (hh.nz p.k)).1 k (h.trans_le hk))

theorem one_main (h : D.height (D.mark p.k) < D.ht p.i) : ¬twice D (row p) := by
  rintro ⟨u, pair⟩
  obtain ⟨t,c,lt,e⟩ := pair p.b
  have a := D.inj (D.unique_top (D.repr_top _ _ lt e) (main_order reg hh h))
  rw [a,row,add_comm] at e
  exact hh.sep _ _ _ (add_left_cancel e)

namespace Edge
variable (a : Edge p q i b)
include a

theorem p_low (same : p.i = i) (h : low p) : high q := by
  have lowMark := (D.mark_lower p.i)
  have top : D.Top (D.height (D.mark p.k)) (D.mark p.k + D.mark p.i) :=
    top_add_below (D.height_top reg (hh.nz p.k)) (fun l hl => lowMark l (le_trans (le_of_lt h) hl))
  rw [a.lower hh same] at top
  unfold high
  rw [←a.same]
  exact D.unique_top top (D.top _ _)

theorem p_not_high (same : p.i = i) : ¬high p := by
  intro hi
  have lo := high_short reg hh hi
  have r := a.left
  have nq := a.p_exclusive hh same
  have lt : D.ht q.i < D.ht p.i := by
    by_contra! le
    have ne : D.ht p.i ≠ D.ht q.i := fun e => nq ((D.inj e).symm.trans same)
    have t := D.repr_top _ _ (same ▸ lt_of_le_of_ne le ne : D.ht i < D.ht q.i) r
    exact le.not_gt (D.lower_top t lo)
  have t := D.repr_top _ _ (same ▸ lt : D.ht q.i < D.ht i) (r.trans (add_comm _ _))
  exact (lt_irrefl _) ((D.lower_top t lo).trans_eq (congrArg D.ht same))

theorem high_other_lower (h : high p) (ne : q.i ≠ i) :
    D.ht q.i < D.ht p.i ∧ D.ht i < D.ht p.i := by
  have lo := high_short reg hh h
  have nx : D.ht q.i ≠ D.ht i := fun e => ne (D.inj e)
  rcases lt_or_gt_of_ne nx with t|t
  · have u := D.lower_top (D.repr_top _ _ t (a.left.trans (add_comm _ _))) lo
    exact ⟨t.trans u,u⟩
  have u := D.lower_top (D.repr_top _ _ t a.left) lo
  exact ⟨u,t.trans u⟩

theorem not_both (h : high p) : ¬ high q := by
  intro hq
  have same : p.i = q.i := D.inj (h.symm.trans ((congrArg (fun t => D.height (D.mark t)) a.same).trans hq))
  have ne : q.i ≠ i := fun eq => a.p_not_high reg hh (same.trans eq) h
  exact (a.high_other_lower reg hh h ne).1.ne (congrArg D.ht same.symm)

end Edge

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Edge.p_low
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Edge.not_both
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.one_main
