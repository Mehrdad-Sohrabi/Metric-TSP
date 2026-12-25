import Reservations.ZeroTodayNeighbor
/-!
# §13. The two arms at a neighbor of E

They have equal top and at most one representation each. Two distinct
boundary contacts using the same arm must be a partner incidence or
the two possible orderings of a single representation. In the latter
case the exceptional dependence cannot occur in both directions.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k i M u c f : J} {p a b d e q : Bool}

theorem E_arms (reg : D.Regular) (hh : D.Distinct)
    (z : zeroOwner D j) (y : zeroOwner D k) (comp : complementary D j)
    (edge : siteEdge D j k (i,b)) (kt : D.Top (D.ht M) (D.mark k)) (p : Bool) :
    ¬twice D (remRow D k M p) ∧
      D.height (remRow D k M p) = D.height (remRow D k M (!p)) := by
  have lev := D.unique_top (D.height_top reg (hh.nz k)) kt
  have top : D.Top (D.ht M) (D.mark j) := by
    rw [←lev]
    change D.Top (level D k) _
    rw [edge.1]
    exact D.height_top reg (hh.nz _)
  obtain ⟨u,c,a,d,lt,h,t⟩ := comp_at reg hh top comp p
  rcases lt_trichotomy (D.ht i) (D.ht u) with l|eq|g
  · have L := lower_single hh edge lt h l
    have R := lower_single hh edge lt t l
    exact ⟨L.2,(D.unique_top (rem_ge reg hh k M p) L.1).trans
      (D.unique_top R.1 (rem_ge reg hh k M (!p)))⟩
  · have iu := D.inj eq
    subst i
    by_cases e : b = a
    · subst b
      exact (no_equal_upper y kt edge h).elim
    rw [bool_neP e] at edge
    exact (no_equal_upper y kt edge t).elim
  have higher {v : Bool} (ht : D.Top (D.ht u) (remRow D j M v)) :
      D.Top (D.ht i) (remRow D k M v) := by
    rw [rem_edge edge,add_comm]
    exact top_add_below (D.top i b) (fun _ e => ht.1 _ (g.trans_le e))
  have L := higher (v:=p) (D.repr_top _ _ lt h)
  have R := higher (v:=!p) (D.repr_top _ _ lt t)
  refine ⟨?_,(D.unique_top (rem_ge reg hh k M p) L).trans
      (D.unique_top R (rem_ge reg hh k M (!p)))⟩
  rintro ⟨w,all⟩
  obtain ⟨f,e,lt',eq⟩ := all b
  have wi := D.inj (D.unique_top (D.repr_top _ _ lt' eq) L)
  subst w
  exact no_equal_upper z top ((siteEdge_symm D j k _).mp edge) eq

theorem pair_order {r : A}
    (ne : u ≠ c) (eq : r = D.value u a + D.value c b) :
    ∃ B : RowPair D r,
      (B.u = u ∧ B.t = c ∧ B.a = a ∧ B.b = b) ∨
      (B.u = c ∧ B.t = u ∧ B.a = b ∧ B.b = a) := by
  rcases lt_or_gt_of_ne (show D.ht u ≠ D.ht c from fun h => ne (D.inj h)) with h|h
  · exact ⟨⟨c,u,b,a,h,eq.trans (add_comm _ _)⟩,.inr ⟨rfl,rfl,rfl,rfl⟩⟩
  exact ⟨⟨u,c,a,b,h,eq⟩,.inl ⟨rfl,rfl,rfl,rfl⟩⟩

theorem order_rev (hh : D.Distinct) {r : A} (one : ¬twice D r)
    (ne : u ≠ c) (ne' : i ≠ f) (diff : D.value u a ≠ D.value i d)
    (eq : r = D.value u a + D.value c b) (eq' : r = D.value i d + D.value f e) :
    u = f ∧ c = i ∧ a = e ∧ b = d := by
  obtain ⟨B,h⟩ := pair_order ne eq
  obtain ⟨C,g⟩ := pair_order ne' eq'
  rw [C.unique_single hh one B] at g
  rcases h with h|h <;> rcases g with g|g
  · exact (diff (by rw [h.1.symm,h.2.2.1.symm,g.1,g.2.2.1])).elim
  · exact ⟨h.1.symm.trans g.1,h.2.1.symm.trans g.2.1,
      h.2.2.1.symm.trans g.2.2.1,h.2.2.2.symm.trans g.2.2.2⟩
  · exact ⟨h.2.1.symm.trans g.2.1,h.1.symm.trans g.1,
      h.2.2.2.symm.trans g.2.2.2,h.2.2.1.symm.trans g.2.2.1⟩
  exact (diff (by rw [h.2.1.symm,h.2.2.2.symm,g.2.1,g.2.2.2])).elim

theorem add_mate (D : System I J A) (i : J) (b : Bool) (s t : F) :
    D.value i (!b) + D.plane i b s t = D.plane i b (1+s) (1+t) := by
  rw [←D.mark_partner,plane,plane,add_smul,add_smul,one_smul,one_smul,add_add_add_comm]

theorem plane_choice (reg : D.Regular) (hh : D.Distinct)
    (ne : u ≠ c) (h : remRow D j M p = D.value u a + D.value c b)
    (same : D.height (remRow D j M p) = D.height (remRow D j M (!p))) :
    (∀ s t : F, D.mark M + D.value u (!a) ≠ D.plane c b s t) ∨
    (∀ s t : F, D.mark M + D.value c (!b) ≠ D.plane u a s t) := by
  by_contra! both
  obtain ⟨⟨s,t,l⟩,⟨v,w,r⟩⟩ := both
  have e : D.plane c b (1+s) (1+t) = D.plane u a (1+v) (1+w) := by
    rw [←add_mate,←add_mate,←l,←r]
    abel
  have zero := D.planes_disjoint hh ne.symm b a e
  rw [←add_mate,←l] at zero
  have g : D.mark M = D.value u (!a) + D.value c (!b) := by
    rw [add_left_comm,add_comm (D.value c (!b))] at zero
    exact add_right_cancel (zero.trans (double_zero _).symm)
  have tail : remRow D j M (!p) = D.mark u + D.mark c := by
    rw [←rem_flip,h,g,add_add_add_comm,D.partner,D.partner]
  have top : D.Top (D.height (remRow D j M p)) (D.mark u + D.mark c) := by
    rw [same,←tail]
    exact rem_ge reg hh j M (!p)
  have below {n : ℕ} (hu : D.ht u ≤ n) (hc : D.ht c ≤ n) (ht : D.Top n (remRow D j M p)) :
      False := by
    have lev := D.unique_top (rem_ge reg hh _ _ _) ht
    rw [lev] at top
    exact (lt_irrefl _) (D.lower_top top (D.below_add
      (fun _ e => D.mark_lower u _ (hu.trans e)) (fun _ e => D.mark_lower c _ (hc.trans e))))
  rcases lt_or_gt_of_ne (show D.ht u ≠ D.ht c from fun e => ne (D.inj e)) with g|g
  · exact below g.le le_rfl (D.repr_top b a g (h.trans (add_comm _ _)))
  exact below le_rfl g.le (D.repr_top a b g h)


/-- Two contacts on the same side cannot both require the exceptional row. -/
theorem no_bad_pair (reg : D.Regular) (hh : D.Distinct)
    (one : ¬twice D (remRow D j M p))
    (same : D.height (remRow D j M p) = D.height (remRow D j M (!p)))
    (ne : u ≠ c) (ne' : i ≠ f) (diff : D.value u a ≠ D.value i d)
    (eq : remRow D j M p = D.value u a + D.value c b)
    (eq' : remRow D j M p = D.value i d + D.value f e)
    (bad : ∃ s t, D.mark M + D.value u (!a) = D.plane c b s t)
    (bad' : ∃ s t, D.mark M + D.value i (!d) = D.plane f e s t) : False := by
  obtain ⟨uf,ci,ae,bd⟩ := order_rev hh one ne ne' diff eq eq'
  subst f i e d
  obtain ⟨s,t,h⟩ := bad
  obtain ⟨v,w,g⟩ := bad'
  exact (plane_choice reg hh ne eq same).elim (fun off => off s t h) (fun off => off v w g)

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.plane_choice
