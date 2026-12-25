import Reservations.ZeroTodayStarPlanes

/-!
# §13. An orientation saving at the two-sided neighbor

The union of the two live orientations obeys the lower-arm bound
5/2. Their intersection requires a nonzero top mark and costs at most
two. The average price is therefore at most 9/4.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i y : J} {d b p : Bool}

def disjointAtZero (D : System I J A) (j k i M : J) (b : Bool) :=
  ∀ x s, uncovered D j k i b x s → uncovered D j k i b x (flip M s) → x (D.mark M) ≠ 0

theorem partner_price (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (z : zeroOwner D j) (top : D.Top (D.ht M) (D.mark j))
    (lt : D.ht i < D.ht M)
    (side : remRow D j M p = D.value i d + D.value i b) :
    cost Z j k (i,b) ≤ 2 := by
  apply (cost_upper Z k i b z).trans
  refine two_if_off (M:=M) reg hh (lt.trans (D.lower_top top (D.mark_lower j))) ?_
  intro x s hit m
  obtain ⟨hi,hv,_⟩ := hit.1.2.2.2
  have w : x (D.value i d) = 0 := by
    by_cases db : d = b
    · exact db.symm ▸ hv
    rw [bool_neP db,←D.mark_partner,map_add,hi,hv,zero_add]
  exact hit.2 (.inl ⟨hit.1.1,M,p,top,by change x (remRow D j M p) = 0; rw [side,map_add,w,hv,zero_add],m⟩)

theorem charged_nonzero (reg : D.Regular) (hh : D.Distinct)
    (low : D.ht i < D.ht j)
    (E : Mask A → (J → Bool) → Prop) (pair : ∀ x s,E x s → D.PairEventAt x s j k i d)
    (off : ∀ x s, E x s → x (D.mark M) ≠ 0) :
    64 * D.mean (fun x s => ind (E x s)) ≤ 2 := by
  let f := fun x : Mask A => miss (D.mark j) x * miss (D.value i d) x * miss (D.mark i) x
  let g := fun x : Mask A => f x - f x * miss (D.mark M) x
  have mean : D.E 0 f = 1/8 :=
    D.disjoint_char reg.complete (D.mark_below j) (D.value_below i d) (D.mark_below i)
      (hh.nz j) (D.slot_ne _ _) (hh.nz i) (hh.sep j i d)
      (fun e => low.ne (congrArg D.ht (hh.inj e).symm)) (hh.sep i i d).symm
      (by rw [D.mark_partner]; exact hh.sep j i _)
  have half : D.E 0 f / 2 ≤ D.E 0 (fun x => f x * miss (D.mark M) x) :=
    D.E_halving_three reg.complete (D.mark_below j) (D.value_below i d) (D.mark_below i)
      (D.mark_below M)
  have dom : D.mean (fun x s => ind (E x s)) ≤
      D.mean (fun x s => g x * ind (s i = d)) := by
    apply D.mean_mono
    intro x s
    by_cases ev : E x s
    · obtain ⟨hi,hv,hs⟩ := (pair x s ev).2.2.2
      rw [ind_oneP ev]
      simp [g,f,miss,ind,(pair x s ev).1,hi,hv,hs,off x s ev]
    have nn : 0 ≤ f x := mul_nonneg (mul_nonneg (miss_bounds _ x).1
      (miss_bounds _ x).1) (miss_bounds _ x).1
    rw [ind_zeroP ev]
    exact mul_nonneg (sub_nonneg.mpr (mul_le_of_le_one_right nn (miss_bounds _ x).2)) (ind_nonneg _)
  rw [D.coin_half] at dom
  unfold g at dom
  rw [D.E_sub] at dom
  linarith only [mean,half,dom]

theorem paired_charge (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (lt : D.ht i < D.ht M)
    (z : zeroOwner D j)
    (low : D.height (remRow D j M p) < D.height (remRow D j M (!p)))
    (yl : D.ht y < D.ht M) (side : remRow D j M p = D.value y d + D.value i b)
    (disj : disjointAtZero D j k i M b)
    (unpaid : ∀ x s, live Z j k i b x s → x (D.mark M) = 0 → x (D.mark y) ≠ 0) :
    cost Z j k (i,b) ≤ 9/4 := by
  by_cases ne : y = i
  · subst y
    exact (partner_price reg hh Z z top lt side).trans (by norm_num)
  obtain ⟨h,h'⟩ := lower_off reg hh low ne side
  have marked : D.Below (D.ht M) (D.mark y) := fun _ l => D.mark_lower y _ (yl.le.trans l)
  have hz := twice_off_zero reg (value_below_of_lt b lt)
    (fun _ e => D.mark_lower i _ (lt.le.trans e)) top (D.bound M) (D.mark_lower M)
    (D.below_add (D.translate M top p) marked) h h'
  let E := live Z j k i b
  let U := fun x s => E x s ∨ E x (flip M s)
  let V := fun x s => E x s ∧ E x (flip M s)
  have lo := lt.trans (D.lower_top top (D.mark_lower j))
  have pair (x s) (w : U x s) : D.PairEventAt x s j k i b := by
    rcases w with e|e
    · exact e.2.1
    have g := e.2.1
    simpa only [PairEventAt,PositiveC,flip,ht_ne lt,↓reduceIte] using g
  have extra (x s) (w : U x s) (m : x (D.mark M) = 0) :
      x (D.mark j + D.value M p) ≠ 0 ∧ x (D.mark y) ≠ 0 := by
    have pay (t) (ev : E x t) :=
      And.intro (show x (D.mark j + D.value M p) ≠ 0 from
        fun r => (live_uncovered z ev).2 (.inl ⟨ev.2.1.1,M,p,top,r,m⟩)) (unpaid x t ev m)
    exact w.elim (pay s) (pay _)
  have uni := mass_five reg hh U pair lo
    (D.below_add (D.mark_below j) (D.value_below M p)) (D.mark_below y) hz extra
  have both := charged_nonzero reg hh lo V (k:=k) (d:=b)
    (fun _ _ ev => ev.1.2.1)
    (fun x s h => disj x s (live_uncovered z h.1) (live_uncovered z h.2))
  let f := fun x s => ind (E x s)
  have eq (x : Mask A) (s : J → Bool) :
      ind (U x s) + ind (V x s) = f x s + f x (flip M s) := by
    by_cases l : E x s <;> by_cases l' : E x (flip M s) <;> simp [ind,U,V,f,l,l']
  have sum := congrArg D.mean (funext fun x => funext fun s => eq x s)
  rw [D.mean_add,D.mean_add,D.mean_flip M f] at sum
  change 32 * (2 * D.mean f) ≤ 9/4
  linarith only [sum,both,uni]

theorem dual_paired (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (top : D.Top (D.ht M) (D.mark j))
    (low : D.height (remRow D j M p) < D.height (remRow D j M (!p)))
    (edge : boundary D k j (i,b)) (dual : twoSides D M k) (disj : disjointAtZero D j k i M b) :
    cost Z j k (i,b) ≤ 9/4 := by
  obtain ⟨P,eq,rfl⟩ := dual_profile hh Z dual
  have lev := D.unique_top (D.height_top reg (hh.nz _)) (dual true).top
  have lo := (shared_below reg hh edge.2.2.2 edge.2.2.1).trans_eq lev
  obtain ⟨y,d,yl,pair⟩ := P.rep_any p
  have side : remRow D j P.i p = D.value y d + D.value i b := by
    rw [rem_edge edge.2.2,remRow,cancel_left pair]
  apply paired_charge reg hh top lo edge.2.1 low yl side disj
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
#print axioms Reservations.Selection.System.Transfer.ZeroData.dual_paired
