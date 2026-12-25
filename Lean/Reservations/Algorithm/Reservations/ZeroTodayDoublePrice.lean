import Reservations.ZeroTodayDoubleForce
import Reservations.ZeroTodayEndpoint

/-!
# §13. The lower side of a represented double

Choose its representation on the lower side even when it has another
one on the higher side. The higher pivot is outside the singleton plane,
so the two positive tests cost at most a quarter on the zero masks.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical Paths
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i y : J} {d b p : Bool} {x : Mask A} {s : J → Bool}

theorem lower_plane (reg : D.Regular) (hh : D.Distinct)
    (low : D.height (remRow D j M p) < D.height (remRow D j M (!p)))
    (ne : y ≠ i) (side : remRow D j M p = D.value y d + D.value i b) :
    D.ht y < D.height (remRow D j M (!p)) ∧
    D.ht i < D.height (remRow D j M (!p)) := by
  have ht := rem_ge reg hh j M p
  rcases lt_or_gt_of_ne (show D.ht i ≠ D.ht y from fun h => ne (D.inj h.symm)) with a|a
  · have h := (D.unique_top (D.repr_top _ _ a side) ht).trans_lt low
    exact ⟨h,a.trans h⟩
  have h := (D.unique_top (D.repr_top _ _ a (side.trans (add_comm _ _))) ht).trans_lt low
  exact ⟨a.trans h,h⟩

theorem lower_off (reg : D.Regular) (hh : D.Distinct)
    (low : D.height (remRow D j M p) < D.height (remRow D j M (!p)))
    (ne : y ≠ i) (side : remRow D j M p = D.value y d + D.value i b) :
    outside_two (remRow D j M p + D.mark y) (D.value i b) (D.mark i) ∧
    outside_two (remRow D j M p + D.mark y + D.mark M) (D.value i b) (D.mark i) := by
  obtain ⟨hy,hi⟩ := lower_plane reg hh low ne side
  constructor
  · rw [side,add_right_comm,D.mark_partner]
    refine repr_off hh (D.repr_pair (fun e => ne (D.inj e)) _ _) ?_ _
    intro h
    have eq := (D.partner i b).trans h
    rw [add_comm (D.value y _)] at eq
    exact ne (D.slot_unique hh (add_left_cancel eq).symm).1
  rw [add_right_comm,rem_flip]
  exact high_row_off (top_add_below (rem_ge reg hh j M (!p))
    (fun _ h => D.mark_lower y _ (hy.le.trans h))) (value_below_of_lt _ hi)
    (fun _ h => D.mark_lower i _ (hi.le.trans h))

theorem lower_single_off (reg : D.Regular) (hh : D.Distinct)
    (low : D.height (remRow D j M p) < D.height (remRow D j M (!p)))
    (ne : y ≠ i) (side : remRow D j M p = D.value y d + D.value i b) :
    ¬ ∃ s t, D.mark M + D.value y (!d) = D.plane i b s t := by
  obtain ⟨hy,hi⟩ := lower_plane reg hh low ne side
  have t : D.Top (D.height (remRow D j M (!p))) (D.mark M + D.value y (!d)) := by
    rw [←rem_sum D j M p,add_comm (remRow D j M p),add_assoc]
    exact top_add_below (rem_ge reg hh j M (!p)) (D.below_add
      (fun _ h => (rem_ge reg hh j M p).1 _ (low.trans_le h)) (value_below_of_lt _ hy))
  rintro ⟨s,u,h⟩
  rw [h] at t
  apply (lt_irrefl _) (D.lower_top t _)
  intro l e
  rw [plane,map_add,map_smul,map_smul,(D.top i b).1 _ (hi.trans_le e),
      D.mark_lower _ _ (hi.le.trans e),smul_zero,smul_zero,zero_add]

theorem live_uncovered (z : zeroOwner D j) (ev : live Z j k i b x s) :
    uncovered D j k i b x s :=
  ⟨ev.2.1,fun f => ev.2.2.1 (.inr (.inl ⟨no_code z.1,f⟩))⟩

theorem double_charge (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (lt : D.ht i < D.ht M)
    (z : zeroOwner D j)
    (low : D.height (remRow D j M p) < D.height (remRow D j M (!p)))
    (yl : D.ht y < D.ht M) (side : remRow D j M p = D.value y d + D.value i b)
    (unpaid : ∀ x s, live Z j k i b x s → x (D.mark M) = 0 → x (D.mark y) ≠ 0) :
    cost Z j k (i,b) ≤ 5/2 := by
  by_cases ne : y = i
  · subst y
    apply (cost_upper Z k i b z).trans
    refine (two_if_off (M:=M) reg hh (lt.trans (D.lower_top top (D.mark_lower j))) ?_).trans
      (by norm_num)
    intro x s hit m
    obtain ⟨hi,hv,_⟩ := hit.1.2.2.2
    have w : x (D.value i d) = 0 := by
      by_cases db : d = b
      · exact db.symm ▸ hv
      rw [bool_neP db,←D.mark_partner,map_add,hi,hv,zero_add]
    exact hit.2 (.inl ⟨hit.1.1,M,p,top,by change x (remRow D j M p) = 0; rw [side,map_add,w,hv,zero_add],m⟩)
  obtain ⟨h,h'⟩ := lower_off reg hh low ne side
  have marked : D.Below (D.ht M) (D.mark y) := fun _ l => D.mark_lower y _ (yl.le.trans l)
  have hz := twice_off_zero reg (value_below_of_lt b lt)
    (fun _ e => D.mark_lower i _ (lt.le.trans e)) top (D.bound M) (D.mark_lower M)
    (D.below_add (D.translate M top p) marked) h h'
  change 32 * (2 * D.mean (fun x s => ind (live Z j k i b x s))) ≤ _
  rw [←mul_assoc,show (32:ℝ)*2=64 by norm_num]
  apply mass_five reg hh (live Z j k i b) (fun _ _ v => v.2.1)
    (lt.trans (D.lower_top top (D.mark_lower j)))
    (D.below_add (D.mark_below j) (D.value_below M p)) (D.mark_below y) hz
  intro x s ev m
  exact ⟨fun a => (live_uncovered z ev).2 (.inl ⟨ev.2.1.1,M,p,top,a,m⟩),unpaid x s ev m⟩

theorem dual_profile (hh : D.Distinct) (Z : D.Family) (dual : twoSides D M k) :
    ∃ P : D.Doubled k, Z k = .double P ∧ P.i = M := by
  cases eq : Z k with
  | empty n =>
    obtain ⟨l,d,lt,h⟩ := dual true
    exact (n ⟨M,l,true,d,lt,h⟩).elim
  | double P => exact ⟨P,rfl,D.inj (D.unique_top (D.repr_top _ _ P.lt P.left) (dual true).top)⟩
  | single q =>
    obtain ⟨y,a,l,h⟩ := dual (!q.c)
    have bad := (single_rep hh q l h).2.1
    cases e : q.c <;> simp [e] at bad

theorem dual_price (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (top : D.Top (D.ht M) (D.mark j))
    (low : D.height (remRow D j M p) < D.height (remRow D j M (!p)))
    (edge : boundary D k j (i,b)) (dual : twoSides D M k) :
    cost Z j k (i,b) ≤ 5/2 := by
  obtain ⟨P,eq,rfl⟩ := dual_profile hh Z dual
  have lev := D.unique_top (D.height_top reg (hh.nz _)) (dual true).top
  have lo := (shared_below reg hh edge.2.2.2 edge.2.2.1).trans_eq lev
  obtain ⟨y,d,yl,pair⟩ := P.rep_any p
  have side : remRow D j P.i p = D.value y d + D.value i b := by
    rw [rem_edge edge.2.2,remRow,cancel_left pair]
  apply double_charge reg hh top lo edge.2.1 low yl side
  intro x s hit m my
  apply hit.2.2.2
  left
  rw [eq]
  apply double_force P top lo (live_uncovered edge.2.1 hit) m
  by_cases e : p = P.d
  · rw [e] at pair
    have a := (D.slot_unique hh (add_left_cancel (P.left.symm.trans pair))).1
    exact .inl (a.symm ▸ my)
  rw [bool_neP e] at pair
  have a := (D.slot_unique hh (add_left_cancel (P.right.symm.trans pair))).1
  exact .inr (a.symm ▸ my)

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.dual_price
