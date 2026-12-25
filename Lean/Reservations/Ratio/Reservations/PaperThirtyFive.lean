import Reservations.PaperPairLoss

/-!
# The count 35 with a represented lower mark in §13

Write the sum of the two witness marks as a slot. If their tops agree,
use the equation of this slot. With distinct tops, the larger one
supplies a fresh equation. The exceptional case in which the upper
mark is unrepresented forces a single representation on the lower mark.
-/
noncomputable section
namespace Reservations.Selection.System.SelectiveScan
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1750000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype Ω] [Fintype J] (M : D.SelectiveScan Ω)

theorem from_upper (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (hi : D.height (D.mark q.k) < D.height (D.mark q.i))
    (hr : D.Represented (D.mark q.k)) :
    M.loss j ≤ 1/16 - 35/(4*16384*(Signed.T:ℝ)) := by
  obtain ⟨t,c,ht,stop⟩ := M.blocker hh g S hr q.c
  have lt := ht.trans_lt hi
  have hn := D.lower_top (D.height_top g (hh.nz q.i)) (D.mark_lower q.i)
  have low : D.Below (D.height (D.mark q.i)) (D.mark q.k) := fun k hk =>
    (D.height_top g (hh.nz q.k)).1 k (by omega)
  exact M.fresh_count hh g q (lt.trans hn) (fun ω => Or.inl (stop ω)) lt.le low
    (fun x => mul_comm _ _) (M.free_cost hh g S t c ht)

theorem equal_marks (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j k : J} {b : Bool} (q : D.SinglePair j)
    (eq : D.height (D.mark q.i) = D.height (D.mark q.k))
    (hr : D.Represented (D.mark q.i))
    (slot : D.mark q.i + D.mark q.k = D.value k b) :
    M.loss j ≤ 1/16 - 35/(4*16384*(Signed.T:ℝ)) := by
  obtain ⟨t,c,ht,stop⟩ := M.blocker hh g S hr q.b
  have hn := D.height_top g (hh.nz q.i)
  have hm : D.Top (D.height (D.mark q.i)) (D.mark q.k) := by
    rw [eq]
    exact D.height_top g (hh.nz q.k)
  have lower : D.Below (D.height (D.mark q.i)) (D.value k b) := by
    intro l hl
    rw [← slot,map_add]
    rcases hl.eq_or_lt with e|e
    · subst l
      rw [hn.2,hm.2,double_zero]
    rw [hn.1 l e,hm.1 l e,add_zero]
  have same (x) : miss (D.mark q.k) x * miss (D.mark q.i) x =
      miss (D.mark q.i) x * miss (D.value k b) x := by
    by_cases h : x (D.mark q.i) = 0
    · simp [← slot,miss,ind,h]
    simp [miss,ind,h]
  exact M.fresh_count hh g q (ht.trans_lt (D.lower_top hn (D.mark_lower q.i)))
    (fun ω => Or.inr (stop ω)) ht lower same (M.zero_slot hh g S t c k b)

theorem unrep_upper (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j k : J} {b : Bool} (q : D.SinglePair j)
    (hi : D.height (D.mark q.k) < D.height (D.mark q.i))
    (hr : D.Represented (D.mark q.i)) (hu : ¬D.Represented (D.mark q.k))
    (slot : D.mark q.i + D.mark q.k = D.value k b) :
    M.loss j ≤ 1/16 - 35/(4*16384*(Signed.T:ℝ)) := by
  have hn := D.height_top g (hh.nz q.i)
  have low : D.Below (D.height (D.mark q.i)) (D.mark q.k) := fun l hl =>
    (D.height_top g (hh.nz q.k)).1 l (by omega)
  have ht : D.Top (D.height (D.mark q.i)) (D.value k b) := slot ▸ D.top_add_belowP hn low
  have tk := D.unique_top (D.top k b) ht
  have nk := tk.trans_lt (D.lower_top hn (D.mark_lower q.i))
  have no (i : J) (c : Bool) : D.mark q.i ≠ D.value k b + D.value i c := by
    intro h
    have e : D.mark q.k = D.value k b + D.mark q.i := by
      rw [← slot,add_comm (D.mark q.i),add_assoc,double_zero,add_zero]
    rw [h,←add_assoc,double_zero,zero_add] at e
    exact hh.sep q.k i c e
  have nd : ¬D.Double q.i := by
    intro dbl
    obtain ⟨p⟩ := D.doubled hh dbl
    have ek := D.inj ((D.unique_top (D.repr_top p.d p.b p.lt p.left) hn).trans tk.symm)
    by_cases e : p.d = b
    · apply no p.k p.b
      exact p.left.trans (by rw [ek,e])
    have e' : (!p.d) = b := by cases b <;> cases h : p.d <;> simp_all
    apply no p.l p.c
    exact p.right.trans (by rw [ek,e'])
  obtain ⟨p,-⟩ := S.singles q.i q.b nd hr
  have pr := p.pair.trans (add_comm _ _)
  have pk := D.inj ((D.unique_top (D.repr_top p.c p.b p.earlier pr) hn).trans tk.symm)
  have pb : p.c ≠ b := fun e => no p.i p.b (pr.trans (by rw [pk,e]))
  have pb' : p.c = !b := by cases b <;> cases h : p.c <;> simp_all
  have eq : D.mark q.k + D.mark p.k = D.value p.i p.b := by
    have he : D.mark q.k = D.value k b + D.mark q.i := by
      rw [← slot,add_comm (D.mark q.i),add_assoc,double_zero,add_zero]
    rw [he,pr,pk,pb',←add_assoc,D.partner,add_comm (D.mark k),add_assoc,double_zero,add_zero]
  have z : D.ZeroRow p.k (D.mark q.k) := by
    refine ⟨D.mark_below _,hh.nz _,?_,hu⟩
    intro i le e
    have ne := hh.inj e
    exact (D.ht_ne (le.trans_lt (p.below.trans q.earlier))) ne
  have cost : samples J / 32 ≤ M.zeroMass p.k p.c (D.mark q.k) := by
    apply M.zero_mass hh g S p.c z
    intro _ i _ he
    exact hh.sep i p.i p.b (he.trans eq)
  have stop : M.EitherStop q p.k p.c := fun ω => Or.inr (Or.inl (S.upper q.i p ω))
  exact M.fresh_count hh g q p.below stop ((congrArg D.ht pk).trans tk).le low
    (fun _ => mul_comm _ _) cost

theorem count35_represented (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j k : J} {b : Bool} (q : D.SinglePair j)
    (hr : D.Represented (D.mark q.i))
    (slot : D.mark q.i + D.mark q.k = D.value k b) :
    M.loss j ≤ 1/16 - 35/(4*16384*(Signed.T:ℝ)) := by
  rcases lt_trichotomy (D.height (D.mark q.i)) (D.height (D.mark q.k)) with h|h|h
  · exact M.count35 hh g S q h hr
  · exact M.equal_marks hh g S q h hr slot
  by_cases hu : D.Represented (D.mark q.k)
  · exact M.from_upper hh g S q h hu
  exact M.unrep_upper hh g S q h hr hu slot

end Reservations.Selection.System.SelectiveScan
