import Reservations.ZeroTodayRows
import Reservations.ZeroTodayEProjection

/-!
# §13. The complementary triple row E

Every triple needs a zero upper mark. At a represented neighbor the
singleton forces either a full payment or both upper marks to vanish.
For the additional lower slot of a double representation this argument
uses the seven-point obstruction proved in ZeroTodayEProjection.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M u c i y : J} {p a b d e : Bool}

/-- Three zero bits and one nonzero bit have mass at most 1/16. -/
theorem E_rate (reg : D.Regular) (hh : D.Distinct)
    (comp : complementary D j) : tripleRate D j ≤ 1/2 := by
  obtain ⟨M,u,c,p,a,b,level,lt,side,opp⟩ := comp
  have top : D.Top (D.ht M) (D.mark j) := level ▸ D.height_top reg (hh.nz _)
  have low := D.lower_top (D.repr_top _ _ lt side) (D.translate M top p)
  have um : M ≠ u := fun h => low.ne (congrArg D.ht h.symm)
  have bl : D.Below (D.ht M) (D.mark u) := fun _ h => D.mark_lower u _ (low.le.trans h)
  have ne {w : A} (h : D.Below (D.ht M) w) : D.mark j ≠ w := by
    intro eq
    rw [←eq] at h
    exact (lt_irrefl _) (D.lower_top top h)
  let r := remRow D j M p
  let f := fun x : Mask A => miss (D.mark j) x * miss (D.mark M) x * miss (D.mark u) x
  have mean : D.E 0 f = 1/8 :=
    D.disjoint_char reg.complete (D.mark_below j) (D.mark_below M) (D.mark_below u)
      (hh.nz j) (hh.nz M) (hh.nz u) (ne (D.mark_lower M)) (ne bl)
      (hh.inj.ne um) (ne (D.below_add (D.mark_lower M) bl))
  have half : D.E 0 f / 2 ≤ D.E 0 (fun x => f x * miss r x) :=
    D.E_halving_three reg.complete (D.mark_below j) (D.mark_below M) (D.mark_below u)
      (D.below_add (D.mark_below j) (D.value_below M p))
  have dom : D.mean (fun x s => miss (D.mark j) x * outsideTriple D j x s) ≤
      D.mean (fun x _ => f x - f x * miss r x) := by
    apply D.mean_mono
    intro x s
    by_cases ev : D.TripleEvent x s j ∧ ¬full D j x
    swap
    · have nn : 0 ≤ f x := mul_nonneg (mul_nonneg (miss_bounds _ x).1
        (miss_bounds _ x).1) (miss_bounds _ x).1
      rw [outsideTriple,ind_zeroP ev,mul_zero]
      exact sub_nonneg.mpr (mul_le_of_le_one_right nn (miss_bounds r x).2)
    obtain ⟨q,B,t⟩ := panel_active top ev.2 ev.1
    have up : D.Top (D.ht u) (remRow D j M q) := by
      by_cases eq : q = p
      · rw [eq]; exact D.repr_top _ _ lt side
      rw [bool_neP eq]; exact D.repr_top _ _ lt opp
    have bu := D.inj (D.unique_top (arm_top B) up)
    have m := t.1
    have w := t.2.1
    rw [bu] at w
    have nz : x r ≠ 0 := fun h => ev.2 ⟨ev.1.1,M,p,top,h,m⟩
    simp [outsideTriple,f,miss,ind,ev.1,ev.2,ev.1.1,m,w,nz]
  rw [D.mean_ignore,D.E_sub] at dom
  unfold tripleRate chargeMean
  linarith only [mean,half,dom]

theorem two_if_off (reg : D.Regular) (hh : D.Distinct)
    (low : D.ht i < D.ht j)
    (off : ∀ x s, uncovered D j k i d x s → x (D.mark M) ≠ 0) :
    upperCost D j k i d ≤ 2 := by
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
  have dom : D.mean (fun x s => ind (uncovered D j k i d x s)) ≤
      D.mean (fun x s => g x * ind (s i = d)) := by
    apply D.mean_mono
    intro x s
    by_cases ev : uncovered D j k i d x s
    · obtain ⟨hi,hv,hs⟩ := ev.1.2.2.2
      rw [ind_oneP ev]
      simp [g,f,miss,ind,ev.1.1,hi,hv,hs,off x s ev]
    have nn : 0 ≤ f x := mul_nonneg (mul_nonneg (miss_bounds _ x).1
      (miss_bounds _ x).1) (miss_bounds _ x).1
    rw [ind_zeroP ev]
    exact mul_nonneg (sub_nonneg.mpr (mul_le_of_le_one_right nn (miss_bounds _ x).2)) (ind_nonneg _)
  rw [D.coin_half] at dom
  unfold g at dom
  rw [D.E_sub] at dom
  unfold upperCost
  linarith only [mean,half,dom]

variable [Fintype I] {l : I → V × V}

theorem E_payment (reg : D.Regular) (hh : D.Distinct) (hg : Represents l D.raw univ)
    (comp : complementary D j) (jt : D.Top (D.ht M) (D.mark j))
    (kt : D.Top (D.ht M) (D.mark k)) (edge : siteEdge D k j (i,d))
    (rep : D.Represented (D.mark k)) (x : Mask A) (s : J → Bool)
    (ev : uncovered D j k i d x s) : x (D.mark M) ≠ 0 := by
  intro m
  obtain ⟨N,y,p,e,yl,pair⟩ := rep
  have nm := D.inj (D.unique_top (D.repr_top _ _ yl pair) kt)
  subst N
  obtain ⟨u,c,a,b,lc,side,opp⟩ := comp_at reg hh jt comp p
  have um := D.lower_top (D.repr_top _ _ lc side) (D.translate M jt p)
  have row : remRow D j M p = D.value y e + D.value i d := by
    rw [←cancel_left pair,rem_edge edge,remRow]
  obtain ⟨mi,vi,_⟩ := ev.1.2.2.2
  by_cases same : y = i
  · subst y
    have w : x (D.value i e) = 0 := by
      by_cases eq : e = d
      · exact eq.symm ▸ vi
      rw [bool_neP eq,←D.mark_partner,map_add,mi,vi,zero_add]
    exact ev.2 (.inl ⟨ev.1.1,M,p,jt,by change x (remRow D j M p) = 0; rw [row,map_add,vi,w,zero_add],m⟩)
  have active (hu : x (D.mark u) = 0) : False :=
    ev.2 (.inr (complementary_hit um lc side opp s ev.1.1 m hu))
  by_cases ic : i = c
  · subst i
    rw [oppositeMarks side opp,map_add,mi,add_zero] at m
    exact active m
  rcases lt_or_gt_of_ne (show D.ht i ≠ D.ht y from fun h => same (D.inj h.symm)) with li|ly
  · have yu := D.inj (D.unique_top (D.repr_top _ _ li row) (D.repr_top _ _ lc side))
    subst y
    by_cases eq : e = a
    · rw [eq] at row
      exact ic (D.slot_unique hh (add_left_cancel (row.symm.trans side))).1
    rw [bool_neP eq] at row
    exact E_no_extra hg hh jt kt lc li ic side opp row edge.2
  have iu := D.inj (D.unique_top (D.repr_top _ _ ly (row.trans (add_comm _ _)))
    (D.repr_top _ _ lc side))
  exact active (iu ▸ mi)

theorem E_cost (reg : D.Regular) (hh : D.Distinct) (hg : Represents l D.raw univ)
    (Z : D.Family) (comp : complementary D j)
    (edge : boundary D k j (i,d)) : cost Z j k (i,d) ≤ 2 := by
  obtain ⟨M,jt⟩ := top_exists reg hh edge.2.1
  have lev : D.ht M = level D k :=
    (D.unique_top jt (D.height_top reg (hh.nz j))).trans edge.2.2.1
  have kt : D.Top (D.ht M) (D.mark k) := by rw [lev];exact D.height_top reg (hh.nz k)
  have rep : D.Represented (D.mark k) :=
    Classical.byContradiction fun no => edge.1 ⟨no,fun u => u M lev⟩
  have lo := (shared_below reg hh edge.2.2.2 edge.2.2.1).trans_eq lev.symm
  exact (cost_upper Z k i d edge.2.1).trans (two_if_off reg hh
    (lo.trans (D.lower_top jt (D.mark_lower j))) (E_payment reg hh hg comp jt kt edge.2.2 rep))

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.E_rate
#print axioms Reservations.Selection.System.Transfer.ZeroData.two_if_off
#print axioms Reservations.Selection.System.Transfer.ZeroData.E_cost
