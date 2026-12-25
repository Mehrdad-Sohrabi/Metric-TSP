import Reservations.ZeroTodayPanels

/-!
# §13. Geometry at an internal neighbor of an E or double-high owner

At the common upper height the singleton would produce a represented
neighbor. Above it both neighbor arms must use the opposite slot. Below
it each old representation excludes its original upper slot.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k i M u c f : J} {p a b d e q : Bool}

theorem comp_at (reg : D.Regular) (hh : D.Distinct) (top : D.Top (D.ht M) (D.mark j))
    (comp : complementary D j) (p : Bool) :
    ∃ u c : J, ∃ a b : Bool, D.ht c < D.ht u ∧
      remRow D j M p = D.value u a + D.value c b ∧
      remRow D j M (!p) = D.value u (!a) + D.value c (!b) := by
  obtain ⟨N,u,c,z,a,b,lev,lt,h,h'⟩ := comp
  have eq := D.inj (lev.symm.trans (D.unique_top (D.height_top reg (hh.nz j)) top))
  subst N
  by_cases sz : p = z
  · subst p
    exact ⟨u,c,a,b,lt,h,h'⟩
  rw [bool_neP sz,Bool.not_not]
  exact ⟨u,c,!a,!b,lt,h',by simpa only [Bool.not_not,remRow] using h⟩

theorem rem_edge (edge : siteEdge D j k (i,b)) (M : J) (p : Bool) :
    remRow D k M p = remRow D j M p + D.value i b := by
  unfold remRow
  rw [add_right_comm (D.mark j),cancel_right edge.2]

theorem rem_no_slot (z : zeroOwner D j) (top : D.Top (D.ht M) (D.mark j))
    (p : Bool) (c : J) (b : Bool) : remRow D j M p ≠ D.value c b := by
  intro h
  have low : D.Below (D.ht M) (D.value c b) := h ▸ (show D.Below (D.ht M)
    (remRow D j M p) from D.translate M top p)
  exact z.1 ⟨M,c,p,b,D.lower_top (D.top c b) low,from_row h⟩

theorem no_equal_upper (z : zeroOwner D k) (top : D.Top (D.ht M) (D.mark k))
    (edge : siteEdge D j k (i,b))
    (h : remRow D j M p = D.value i b + D.value c a) : False := by
  apply rem_no_slot z top p c a
  rw [rem_edge edge,h,add_right_comm,double_zero,zero_add]

theorem singleton_above (reg : D.Regular) (hh : D.Distinct)
    (z : zeroOwner D j) (top : D.Top (D.ht M) (D.mark j))
    (kt : D.Top (D.ht M) (D.mark k)) (edge : siteEdge D j k (i,b))
    (above : ∀ p, D.Below (D.ht i) (remRow D j M p)) :
    tripleRate D k ≤ 7/32 := by
  have hi (p : Bool) : D.Top (D.ht i) (remRow D k M p) := by
    rw [rem_edge edge,add_comm]
    exact top_add_below (D.top i b) (above p)
  have bad {p v c d} (lt : D.ht c < D.ht v)
      (h : remRow D k M p = D.value v b + D.value c d) : False := by
    have e := D.inj (D.unique_top (D.repr_top _ _ lt h) (hi p))
    subst v
    exact no_equal_upper z top ((siteEdge_symm D j k (i,b)).mp edge) h
  have nc : ¬complementary D k := by
    intro comp
    obtain ⟨v,c,a,d,lt,h,h'⟩ := comp_at reg hh kt comp true
    by_cases a' : a = b
    · subst a
      exact bad lt h
    rw [bool_neP a',Bool.not_not] at h'
    exact bad lt h'
  have only (p : Bool) : ¬twice D (remRow D k M p) := by
    rintro ⟨v,all⟩
    obtain ⟨c,d,lt,h⟩ := all b
    exact bad lt h
  exact same_single reg hh kt nc
    ((D.unique_top (rem_ge reg hh k M true) (hi true)).trans
      (D.unique_top (hi (!true)) (rem_ge reg hh k M (!true))))
    (only true) (only (!true))

theorem blocked_upper (hh : D.Distinct) (edge : siteEdge D j k (i,b))
    (l : remRow D j M p = D.value u a + D.value c d)
    (h : remRow D k M p = D.value u a + D.value f e) : False := by
  rw [rem_edge edge,l,add_assoc] at h
  exact slot_add_slot_ne hh _ _ _ _ _ _ (add_left_cancel h)

theorem lower_single (hh : D.Distinct) (edge : siteEdge D j k (i,b))
    (lt : D.ht c < D.ht u)
    (l : remRow D j M p = D.value u a + D.value c d)
    (below : D.ht i < D.ht u) :
    D.Top (D.ht u) (remRow D k M p) ∧ ¬twice D (remRow D k M p) := by
  have t : D.Top (D.ht u) (remRow D k M p) := by
    rw [rem_edge edge]
    exact top_add_below (D.repr_top a d lt l) (value_below_of_lt _ below)
  refine ⟨t,?_⟩
  rintro ⟨v,all⟩
  obtain ⟨f,e,lt',h⟩ := all a
  have uv := D.inj (D.unique_top (D.repr_top _ _ lt' h) t)
  subst v
  exact blocked_upper hh edge l h

theorem lower_E (reg : D.Regular) (hh : D.Distinct)
    (kt : D.Top (D.ht M) (D.mark k)) (edge : siteEdge D j k (i,b))
    (lt : D.ht c < D.ht u)
    (h : remRow D j M p = D.value u a + D.value c d)
    (h' : remRow D j M (!p) = D.value u (!a) + D.value c (!d))
    (below : D.ht i < D.ht u) :
    ¬complementary D k ∧ tripleRate D k ≤ 7/32 := by
  have L := lower_single hh edge lt h below
  have R := lower_single hh edge lt h' below
  have nc : ¬complementary D k := by
    intro comp
    obtain ⟨v,f,w,z,lt',t,t'⟩ := comp_at reg hh kt comp p
    have uv := D.inj (D.unique_top (D.repr_top _ _ lt' t) L.1)
    subst v
    have eq := (oppositeMarks h h').symm.trans (oppositeMarks t t')
    have cf := hh.inj (add_left_cancel eq)
    subst f
    by_cases same : w = a
    · rw [same] at t
      exact blocked_upper hh edge h t
    rw [bool_neP same] at t
    have ie : D.value i b = remRow D j M p + remRow D k M p :=
      (cancel_left (rem_edge edge M p)).symm.trans (add_comm _ _)
    by_cases cd : z = d
    · rw [h,t,cd,add_add_add_comm,double_zero,add_zero,D.partner] at ie
      exact hh.sep _ _ _ ie.symm
    rw [bool_neP cd] at t
    rw [t.trans h'.symm] at ie
    exact hh.sep _ _ _ ((rem_sum D j M p).symm.trans ie.symm)
  have eq := (D.unique_top (rem_ge reg hh k M p) L.1).trans
    (D.unique_top R.1 (rem_ge reg hh k M (!p)))
  exact ⟨nc,same_single reg hh kt nc eq L.2 R.2⟩

theorem below_double (reg : D.Regular) (hh : D.Distinct)
    (kt : D.Top (D.ht M) (D.mark k)) (edge : siteEdge D j k (i,b))
    (l : D.height (remRow D j M (!p)) < D.ht u)
    (all : ∀ a, ∃ c d,D.ht c < D.ht u ∧ remRow D j M p = D.value u a + D.value c d)
    (below : D.ht i < D.ht u) :
    tripleRate D k ≤ 7/32 := by
  obtain ⟨c,a,lt,h⟩ := all true
  have L := (lower_single hh edge lt h below).1
  have R : D.Below (D.ht u) (remRow D k M (!p)) := by
    rw [rem_edge edge]
    exact D.below_add (fun _ e => (rem_ge reg hh _ _ _).1 _ (l.trans_le e))
      (value_below_of_lt b below)
  have off : ¬D.Represented (remRow D k M p) := by
    rintro ⟨v,f,d,e,lt',h'⟩
    have uv := D.inj (D.unique_top (D.repr_top _ _ lt' h') L)
    subst v
    obtain ⟨c',a',_,g⟩ := all d
    exact blocked_upper hh edge g h'
  have nc : ¬complementary D k := by
    intro comp
    obtain ⟨v,c,d,e,lt',t,_⟩ := comp_at reg hh kt comp p
    exact off ⟨v,c,d,e,lt',t⟩
  have diff : D.height (remRow D k M (!p)) < D.height (remRow D k M p) :=
    (D.lower_top (rem_ge reg hh k M (!p)) R).trans_eq (D.unique_top L (rem_ge reg hh k M p))
  have cost := side_fits (p:=!p) reg hh kt nc (by simpa only [Bool.not_not] using diff.le)
  linarith only [cost,no_rate off,rate_sum kt p]

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.below_double
#print axioms Reservations.Selection.System.Transfer.ZeroData.lower_E
